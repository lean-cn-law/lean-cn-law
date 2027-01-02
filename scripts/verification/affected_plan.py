"""Affected local Lean preflight planning (not a replacement for CI)."""
from __future__ import annotations

from contextlib import closing, ExitStack
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import hashlib
import json
import sqlite3
import subprocess
from tempfile import TemporaryDirectory

from check_term_import_cycles import PersistentHeaderCache, _fingerprint
from lean_module_path import module_name_for_path
from sync_registry import is_semantics_test
from verification.embedded_article_tests import discover_embedded_suite
from verification.run_registered_audits import law_test_audit

ROOTS = {"CnLaw", "CnLawNational", "CnLawNormVerify", "CnLawNorm"}
SCHEMA = 2
# Do not materialize multi-million-module shared invalidations in author
# preflight. Full verification remains available and required.
MAX_FOCUSED_NODES = 100_000
# Each article can produce a source node and an embedded-test node. The
# existing header parser already batches 512 inputs. A 512-path chunk
# holds at most 1024 nodes, with parser batches limited to 512. A large
# article is processed alone.
REFRESH_PATH_BATCH = 512
REFRESH_BYTE_BUDGET = 16 * 1024 * 1024


class ScopeTooBroad(ValueError):
    pass


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=root).decode("utf-8")


def git_paths(root: Path, *args: str):
    """Yield exact NUL-separated Git paths without buffering the repository."""
    command = ["git", *args]
    with subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE) as process:
        pending = b""
        try:
            while block := process.stdout.read(65536):
                fields = (pending + block).split(b"\0")
                pending = fields.pop()
                for field in fields:
                    if field:
                        yield field.decode("utf-8")
            if pending:
                raise ValueError("incomplete NUL-separated Git paths")
            if process.wait():
                raise subprocess.CalledProcessError(process.returncode, command)
        finally:
            # A capped dirty/request set may stop reading before Git exits.
            process.stdout.close()
            if process.poll() is None:
                process.terminate()


def changed_paths(root: Path, base: str, *, into: set[str] | None = None) -> set[str]:
    # Keep deletions visible even for renames. A huge requested/dirty
    # change cannot be a focused preflight; stop before storing it all.
    result = into if into is not None else set()
    if len(result)>MAX_FOCUSED_NODES:
        raise ScopeTooBroad("requested source scope exceeds local preflight cap; use full verification")
    for command in (("diff", "--name-only", "--no-renames", "-z", base, "--"),
                    ("ls-files", "--others", "--exclude-standard", "-z")):
        with closing(git_paths(root, *command)) as source:
            for path in source:
                result.add(path)
                if len(result) > MAX_FOCUSED_NODES:
                    raise ScopeTooBroad("changed source scope exceeds local preflight cap; use full verification")
    return result


def project_module(path: str) -> bool:
    p = PurePosixPath(path)
    return p.suffix == ".lean" and (
        p.parts[0] in ROOTS or (len(p.parts) == 1 and p.stem in ROOTS) or path == "Main.lean")


@dataclass(frozen=True)
class Node:
    name: str
    path: str
    kind: str
    replay: bool = False

    @property
    def production(self) -> bool:
        return self.kind == "production"


@dataclass
class Plan:
    status: str
    reasons: list[str]
    targets: list[str]
    tests: list[Node]
    affected_production: int
    graph_key: str
    graph_reused: bool
    header_hits: int
    updated_paths: int


def registry(root: Path) -> dict[str, bool]:
    index = root / "scripts/verification/audit_cases.json"
    result={}
    for row in json.loads(index.read_text(encoding="utf-8")).get("standalone", ()):
        p=row["file"]
        actual=(root/p).resolve()
        if (not actual.is_relative_to(root/"tests") or actual.suffix!=".lean" or
                not actual.is_file() or p in result):
            raise ValueError("invalid standalone audit registration: "+p)
        result[p]=row.get("replay",False)
    return result


def file_nodes(root: Path, path: str, registered: dict[str, bool]) -> list[tuple[Node, str | None]]:
    actual = root / path
    if not actual.is_file() or actual.suffix != ".lean":
        return []
    nodes = []
    if project_module(path):
        module = module_name_for_path(PurePosixPath(path))
        test = is_semantics_test(actual, root)
        audit = law_test_audit(actual, root) if test else None
        if test and audit is None:
            with actual.open(encoding="utf-8") as source:
                if source.readline().rstrip("\r\n") != "-- @audit-support":
                    raise ValueError(f"Missing audit registration: {path}")
        nodes.append((Node(module, path, "test" if test else "production",
                           bool(audit and audit.replay)), None))
        if path.startswith("CnLaw/Semantics/"):
            embedded = discover_embedded_suite(root, actual)
            if embedded is not None:
                nodes.append((Node("embedded:" + path, path, "embedded"), embedded))
    elif path in registered or path.startswith(("tests/semantics/", "tests/judgments/", "scripts/judgments/")):
        nodes.append((Node("test:" + path, path, "test", registered.get(path, False)), None))
    return nodes


class ImportGraph:
    """Indexed reverse edges from exact source headers, scoped to one snapshot."""
    def __init__(self, db: sqlite3.Connection):
        self.db = db
        db.executescript("""
            CREATE TABLE IF NOT EXISTS affected_nodes (
                name TEXT PRIMARY KEY, path TEXT NOT NULL, kind TEXT NOT NULL, replay INTEGER NOT NULL,
                content TEXT NOT NULL);
            CREATE INDEX IF NOT EXISTS affected_nodes_path ON affected_nodes(path);
            CREATE TABLE IF NOT EXISTS affected_edges (
                provider TEXT NOT NULL, consumer TEXT NOT NULL, PRIMARY KEY(provider,consumer));
            CREATE INDEX IF NOT EXISTS affected_edges_consumer ON affected_edges(consumer);
            CREATE TABLE IF NOT EXISTS affected_snapshot (
                id INTEGER PRIMARY KEY CHECK(id=1), revision TEXT NOT NULL, environment TEXT NOT NULL,
                schema INTEGER NOT NULL);
        """)

    def snapshot(self):
        return self.db.execute("SELECT revision,environment,schema FROM affected_snapshot WHERE id=1").fetchone()

    def save(self, revision, environment):
        self.db.execute("INSERT OR REPLACE INTO affected_snapshot VALUES (1,?,?,?)",
                        (revision, environment, SCHEMA))

    def remove_path(self, path):
        # Incoming edges from consumers of a removed provider must remain:
        # a missing import is an unresolved dependency, never silently dropped.
        names = self.db.execute("SELECT name FROM affected_nodes WHERE path=?", (path,)).fetchall()
        self.db.executemany("DELETE FROM affected_edges WHERE consumer=?", names)
        self.db.execute("DELETE FROM affected_nodes WHERE path=?", (path,))

    def replace(self, node: Node, dependencies: set[str], content: str):
        self.db.execute("DELETE FROM affected_edges WHERE consumer=?", (node.name,))
        self.db.execute("INSERT OR REPLACE INTO affected_nodes VALUES (?,?,?,?,?)",
                        (node.name,node.path,node.kind,int(node.replay),content))
        self.db.executemany("INSERT OR IGNORE INTO affected_edges VALUES (?,?)",
            ((dep,node.name) for dep in dependencies if dep.split(".")[0] in ROOTS or dep == "Main"))

    def refresh(self, root, selected, registered, header_cache, environment, *, reset=False):
        # Disk-backed TEMP table provides bounded deduplication, exact
        # deterministic order and the final snapshot stamp check. Do not
        # commit between chunks: a dirty or failed scan must roll back all
        # nodes, edges, headers and snapshot metadata together.
        if reset:
            self.db.execute("DELETE FROM affected_edges")
            self.db.execute("DELETE FROM affected_nodes")
            self.db.execute("DELETE FROM affected_snapshot")
        self.db.execute("DROP TABLE IF EXISTS temp.affected_scan_paths")
        self.db.execute("""CREATE TEMP TABLE affected_scan_paths (
            path TEXT PRIMARY KEY, fingerprint TEXT) WITHOUT ROWID""")
        self.db.executemany("INSERT OR IGNORE INTO affected_scan_paths(path) VALUES (?)",
            ((path,) for path in selected if path.endswith(".lean") and (root/path).is_file()))
        selected_count = self.db.execute("SELECT count(*) FROM affected_scan_paths").fetchone()[0]
        hits = 0
        last = ""
        while batch := self.db.execute(
                "SELECT path FROM affected_scan_paths WHERE path>? ORDER BY path LIMIT ?",
                (last,REFRESH_PATH_BATCH)).fetchall():
            last = batch[-1][0]
            # Capture stamps before discovering any embedded source in the
            # chunk. Retain them on disk, not as a repository-wide dict.
            chunk, size = [], 0
            for (path,) in batch:
                stamp = _fingerprint(root/path)
                if stamp is None:
                    raise ValueError("Lean source vanished during dependency scan")
                if chunk and size + stamp[2] > REFRESH_BYTE_BUDGET:
                    hits += self.refresh_chunk(root, chunk, registered, header_cache, environment, reset)
                    chunk, size = [], 0
                chunk.append((path, stamp))
                size += stamp[2]
            if chunk:
                hits += self.refresh_chunk(root, chunk, registered, header_cache, environment, reset)
        return hits, selected_count

    def refresh_chunk(self, root, selected, registered, header_cache, environment, reset):
        rows = []
        for path, stamp in selected:
            if _fingerprint(root/path) != stamp:
                raise ValueError("Lean source changed before dependency scan")
            if not reset:
                self.remove_path(path)
            rows.extend(file_nodes(root, path, registered))
        names, buffers = [], {}
        for node, embedded in rows:
            name = node.path if embedded is None else node.name
            names.append(name)
            if embedded is not None:
                buffers[name] = embedded
        imports, contents, hits = header_cache.read_content(
            root, names, buffers, environment, verify_environment=False)
        for (node,_), deps, content in zip(rows,imports,contents,strict=True):
            self.replace(node,deps,content)
        for path, stamp in selected:
            if _fingerprint(root/path) != stamp:
                raise ValueError("Lean source changed during dependency scan")
            self.db.execute("UPDATE affected_scan_paths SET fingerprint=? WHERE path=?",
                            (json.dumps(stamp),path))
        return hits

    def verify_refresh(self, root, header_cache, environment):
        # Verify *after* planning, not just after each parser call: even a
        # file whose path remains dirty must not change its contents later.
        if header_cache.environment_key(root) != environment:
            raise ValueError("Lean toolchain changed during dependency scan")
        cursor = self.db.execute("SELECT path,fingerprint FROM affected_scan_paths ORDER BY path")
        for path, stamp in cursor:
            if stamp is None or json.dumps(_fingerprint(root/path)) != stamp:
                raise ValueError("Lean source changed during affected graph planning")
        self.db.execute("DROP TABLE affected_scan_paths")

    @staticmethod
    def batches(values, size=500):
        for i in range(0,len(values),size):
            yield values[i:i+size]

    def around(self, names, reverse=True):
        col, other = ("provider","consumer") if reverse else ("consumer","provider")
        for batch in self.batches(list(names)):
            marks = ",".join("?" for _ in batch)
            yield from (r[0] for r in self.db.execute(
                f"SELECT {other} FROM affected_edges WHERE {col} IN ({marks})",batch))

    def closure(self, seeds, reverse=True, limit=MAX_FOCUSED_NODES):
        seen = set(seeds)
        if len(seen)>limit:
            raise ScopeTooBroad("affected scope exceeds local preflight cap; use full verification")
        frontier = list(seen)
        while frontier:
            nxt=set()
            for name in self.around(frontier,reverse):
                if name in seen:
                    continue
                nxt.add(name)
                if len(seen)+len(nxt)>limit:
                    raise ScopeTooBroad("affected scope exceeds local preflight cap; use full verification")
            seen.update(nxt)
            frontier = list(nxt)
        return seen

    def nodes(self, names):
        for batch in self.batches(list(names)):
            marks = ",".join("?" for _ in batch)
            for row in self.db.execute(
                    f"SELECT name,path,kind,replay FROM affected_nodes WHERE name IN ({marks})",batch):
                yield Node(row[0],row[1],row[2],bool(row[3]))

    def plan(self, requested: set[str]):
        reasons, seeds = [], set()
        for path in sorted(requested):
            names = [r[0] for r in self.db.execute("SELECT name FROM affected_nodes WHERE path=?", (path,))]
            if not names:
                reasons.append("unclassified or removed input: " + path)
            seeds.update(names)
        affected = self.closure(seeds)
        rows = list(self.nodes(affected))
        if len(rows)!=len(affected):reasons.append("unresolved affected module")
        production = {n.name for n in rows if n.production}
        tests = [n for n in rows if not n.production]
        # Every maximal affected production consumer plus real direct test
        # providers. Verify complete forward coverage before returning.
        nonmaximal=set(self.around(production,False)) & production
        targets=production-nonmaximal
        targets.update(self.around([n.name for n in tests],False))
        covered=self.closure(targets,False)
        if not production<=covered:reasons.append("maximal target coverage incomplete")
        if len(list(self.nodes(covered)))!=len(covered):reasons.append("unresolved project import")
        return sorted(targets),sorted(tests,key=lambda n:(n.path,n.kind)),len(production),reasons


def plan_affected(root: Path, requested: set[str], cache: Path | None,
                  *, base: str | None = None) -> Plan:
    """Read one exact graph snapshot. Dirty layers never persist as clean.

    A clean snapshot can advance on Lean-only changes by Git diff; dirty
    layers apply in a transaction and roll back. Non-Lean or deletion/rename
    input always requires the complete preflight instead of a scope guess.
    """
    root=root.resolve()
    revision=git(root,"rev-parse","HEAD").strip()
    try:
        dirty=changed_paths(root,revision)
        if len(requested)>MAX_FOCUSED_NODES:
            raise ScopeTooBroad("requested source scope exceeds local preflight cap; use full verification")
        requested=set(requested)
        if base is not None:
            changed_paths(root,base,into=requested)
    except ScopeTooBroad as error:
        return Plan("full-required",[str(error)],[],[],0,"",False,0,0)
    dirty_stamps={path: _fingerprint(root/path) for path in dirty}
    reasons=[path for path in sorted(requested)
             if not path.endswith(".lean") or not (root/path).is_file()]
    if reasons:return Plan("full-required",reasons,[],[],0,"",False,0,0)
    # No-cache mode still uses a temporary disk database, rather than
    # keeping a potentially multi-million-module graph in Python/SQLite RAM.
    with ExitStack() as stack:
        if cache is None:
            cache=Path(stack.enter_context(TemporaryDirectory(prefix="cnlaw-affected-")))/"graph.sqlite"
        db=stack.enter_context(closing(sqlite3.connect(str(cache))))
        stack.enter_context(db)
        db.execute("PRAGMA temp_store=FILE")
        db.execute("PRAGMA cache_size=-8192")
        graph=ImportGraph(db)
        headers=PersistentHeaderCache(db)
        environment=headers.environment_key(root)
        registered=registry(root)
        # Registry and affected-planner implementation are graph schema inputs.
        def graph_environment_key():
            return hashlib.sha256((environment+":"+
                hashlib.sha256((root/"scripts/verification/audit_cases.json").read_bytes()).hexdigest()+":"+
                hashlib.sha256(Path(__file__).read_bytes()).hexdigest()).encode()).hexdigest()
        graph_environment=graph_environment_key()
        # Lock before reading the snapshot; two planners must not advance
        # a stale revision's graph from different base states.
        db.execute("BEGIN IMMEDIATE")
        old=graph.snapshot()
        reuse=False
        delta=set()
        if old and old[1:]==(graph_environment,SCHEMA):
            try:
                delta=changed_paths(root,old[0])
                if all(p.endswith(".lean") and (root/p).is_file() for p in delta):
                    reuse=True
            except (subprocess.CalledProcessError, ScopeTooBroad):
                pass
        selected=iter(delta) if reuse else git_paths(root,"ls-files","-z","-co","--exclude-standard")
        # One writer; no proof cache and no build commands. Dirty graph is
        # never persisted as a clean snapshot, even when the plan succeeds.
        with closing(selected) if not reuse else ExitStack():
            hits,updated=graph.refresh(root,selected,registered,headers,environment,reset=not reuse)
        try:
            targets, tests, count, extra=graph.plan(requested)
        except ScopeTooBroad as error:
            targets,tests,count,extra=[],[],0,[str(error)]
        graph.verify_refresh(root,headers,environment)
        if (graph_environment_key()!=graph_environment or
                git(root,"rev-parse","HEAD").strip()!=revision or changed_paths(root,revision)!=dirty or
                any(_fingerprint(root/path)!=stamp for path,stamp in dirty_stamps.items())):
            raise ValueError("worktree changed during affected graph planning")
        if not dirty:
            graph.save(revision,graph_environment)
            db.commit()
        else:
            db.rollback()
        key=hashlib.sha256((revision+":"+graph_environment).encode()).hexdigest()
        # Dirty overlays do not claim an immutable receipt identity.
        return Plan("full-required" if extra else "focused-advisory",extra,targets,tests,count,
                    key if not dirty else "dirty-local",reuse,hits,updated)
