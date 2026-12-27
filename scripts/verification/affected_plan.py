"""Affected local Lean preflight planning (not a replacement for CI)."""
from __future__ import annotations

from contextlib import closing
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import hashlib
import json
import sqlite3
import subprocess

from check_term_import_cycles import PersistentHeaderCache
from lean_module_path import module_name_for_path
from sync_registry import is_semantics_test
from verification.embedded_article_tests import discover_embedded_suite
from verification.run_registered_audits import law_test_audit

ROOTS = {"CnLaw", "CnLawNational", "CnLawNormVerify", "CnLawNorm"}
SCHEMA = 1
# Do not materialize multi-million-module shared invalidations in author
# preflight. Full verification remains available and required.
MAX_FOCUSED_NODES = 100_000


class ScopeTooBroad(ValueError):
    pass


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=root).decode("utf-8")


def paths(root: Path, *args: str) -> set[str]:
    return set(git(root, *args).split("\0")) - {""}


def changed_paths(root: Path, base: str) -> set[str]:
    # Keep deletions visible even for renames, unlike the quick check's
    # intentional filter for extant input files.
    return paths(root, "diff", "--name-only", "--no-renames", "-z", base, "--") | paths(
        root, "ls-files", "--others", "--exclude-standard", "-z")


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
        if test and audit is None and actual.read_text(encoding="utf-8").splitlines()[:1] != ["-- @audit-support"]:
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
        if reset:
            self.db.execute("DELETE FROM affected_edges")
            self.db.execute("DELETE FROM affected_nodes")
            self.db.execute("DELETE FROM affected_snapshot")
        else:
            for path in selected:
                self.remove_path(path)
        rows = [row for path in sorted(selected) for row in file_nodes(root,path,registered)]
        names, buffers = [], {}
        for node, embedded in rows:
            name = node.path if embedded is None else node.name
            names.append(name)
            if embedded is not None:
                buffers[name] = embedded
        imports, contents, hits = header_cache.read_content(root,names,buffers,environment)
        for (node,_), deps, content in zip(rows,imports,contents,strict=True):
            self.replace(node,deps,content)
        return hits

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
    dirty=changed_paths(root,revision)
    if base is not None:
        requested=requested|changed_paths(root,base)
    reasons=[path for path in sorted(requested)
             if not path.endswith(".lean") or not (root/path).is_file()]
    if reasons:return Plan("full-required",reasons,[],[],0,"",False,0,0)
    with closing(sqlite3.connect(str(cache) if cache else ":memory:")) as db, db:
        graph=ImportGraph(db)
        headers=PersistentHeaderCache(db)
        environment=headers.environment_key(root)
        registered=registry(root)
        # Registry and affected-planner implementation are graph schema inputs.
        graph_environment=hashlib.sha256((environment+":"+
            hashlib.sha256((root/"scripts/verification/audit_cases.json").read_bytes()).hexdigest()+":"+
            hashlib.sha256(Path(__file__).read_bytes()).hexdigest()).encode()).hexdigest()
        old=graph.snapshot()
        reuse=False
        delta=set()
        if old and old[1:]==(graph_environment,SCHEMA):
            try:
                delta=changed_paths(root,old[0])
                if all(p.endswith(".lean") and (root/p).is_file() for p in delta):
                    reuse=True
            except subprocess.CalledProcessError:
                pass
        selected=delta if reuse else paths(root,"ls-files","-z","-co","--exclude-standard")
        selected={p for p in selected if p.endswith(".lean") and (root/p).is_file()}
        # One writer; no proof cache and no build commands. Dirty graph is
        # never persisted as a clean snapshot, even when the plan succeeds.
        db.execute("BEGIN IMMEDIATE")
        hits=graph.refresh(root,selected,registered,headers,environment,reset=not reuse)
        try:
            targets, tests, count, extra=graph.plan(requested)
        except ScopeTooBroad as error:
            targets,tests,count,extra=[],[],0,[str(error)]
        if git(root,"rev-parse","HEAD").strip()!=revision or changed_paths(root,revision)!=dirty:
            raise ValueError("worktree changed during affected graph planning")
        if not dirty:
            graph.save(revision,graph_environment)
            db.commit()
        else:
            db.rollback()
        key=hashlib.sha256((revision+":"+graph_environment).encode()).hexdigest()
        # Dirty overlays do not claim an immutable receipt identity.
        return Plan("full-required" if extra else "focused-advisory",extra,targets,tests,count,
                    key if not dirty else "dirty-local",reuse,hits,len(selected))
