"""Pure proposal verifier for actual Lake closure receipts; not a production hook.

Caller MUST obtain receipt through the same verified Lake workspace and preserve
the existing protected CI context. This module never authorizes a native build
on its own and cannot turn a mock receipt into actual provenance.
"""
from pathlib import Path
import hashlib, json, os, re, stat, subprocess
from verification.package_artifact_cache import locked_packages, verified_package
from lean_module_path import source_path_for_module, module_name_for_path

CONFIG = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
ADAPTERS = tuple("scripts/verification/static_header/" + n for n in (
    "compiler.py", "job.py", "controls.py", "native_controls.py",
    "resident_broker.py", "resident_relay.c", "source_seal.py", "shared_qualification.py"))
CONTROL_ROOTS = (
    "CnLawTools.HeaderCache.Detect", "CnLawTools.HeaderCache.LakeNative",
    "CnLawTools.HeaderCache.ResidentFrontend",
    "CnLaw.Kernel.Syntax.Source.EditionRegistry"
)
HEX = re.compile(r"[0-9a-f]{40}\Z")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def git(root, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(root), *args])

def canonical_regular(path):
    require(path.is_absolute() and path.resolve(strict=True)==path and
            stat.S_ISREG(os.lstat(path).st_mode), f"noncanonical source: {path}")
    require("\n" not in str(path) and "\r" not in str(path), "invalid source path")

def statkey(st):
    return (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns, st.st_mode)

def content_receipt(path, blob):
    canonical_regular(path)
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as file:
        before=statkey(os.fstat(file.fileno()))
        raw=file.read()
        after=statkey(os.fstat(file.fileno()))
    require(before==after==statkey(os.lstat(path)) and path.resolve(strict=True)==path,
            f"source replaced during authentication: {path}")
    require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==blob,
            f"source differs from committed Git blob: {path}")
    return {"gitBlob":blob,"sha256":hashlib.sha256(raw).hexdigest(),"identity":before}

def root_snapshot(root, candidate):
    """Retain complete original checkout cleanliness and Git HEAD authority.
    This scans repository metadata, but not every unaffected source byte."""
    require(root.resolve(strict=True)==root and HEX.fullmatch(candidate), "invalid candidate/root")
    require(git(root,"rev-parse","HEAD").decode().strip()==candidate, "candidate HEAD mismatch")
    protected=("*.lean",*CONFIG,"scripts/verification/static_header")
    require(subprocess.run(["git","--no-optional-locks","-C",str(root),"diff","--quiet","HEAD","--",*protected]).returncode==0,
            "tracked source/config/adapter dirty")
    require(not git(root,"ls-files","--others","--exclude-standard","-z","--","*.lean"), "untracked Lean source")
    # The full original direct-byte scan could notice hidden file changes
    # despite a malicious stat-cache flag. Do not allow those flags here.
    names=git(root,"ls-files","-v","-z","--",*protected).split(b"\0")
    require(all(row.startswith(b"H ") for row in names if row),"index assume-unchanged/skip-worktree or unresolved entry")
    tree={}
    for row in git(root,"ls-tree","-rz","--full-tree",candidate).split(b"\0"):
        if not row: continue
        meta,name=row.split(b"\t",1); mode,kind,oid=meta.split()
        rel=os.fsdecode(name)
        if rel.endswith(".lean") or rel in CONFIG or rel.startswith("scripts/verification/static_header/"):
            require(mode in (b"100644",b"100755") and kind==b"blob","nonregular tracked protected input")
            tree[rel]=oid.decode("ascii")
    # Preserve old full canonical source inventory check. O(repository
    # metadata) is deliberate until a separately reviewed stronger checkout
    # mechanism exists; expensive content reads below are O(actual closure).
    indexed={os.fsdecode(row[2:]) for row in names if row}
    require(indexed==set(tree),"protected index and exact candidate tree differ")
    for rel in tree:
        canonical_regular(root/rel)
    return tree

def verify_plan(root, candidate, requested, actual):
    """Authenticate an *already obtained* Lake graph. Never accept untrusted
    caller-produced JSON as a substitute for the verified native receipt.
    Requested includes ordinary fallback targets. Control roots cover the
    documented detector/resident/Lake/registry binaries' actual imports.
    """
    require(set(actual)=={"candidate","roots","modules"} and actual["candidate"]==candidate,"invalid Lake closure receipt")
    require(len(requested)==len(set(requested)) and requested,"invalid law roster")
    roots={module_name_for_path(Path(path)): path for path in requested}
    require(not set(roots)&set(CONTROL_ROOTS),"law/control target collision")
    expected=set(roots)|set(CONTROL_ROOTS)
    require(set(actual["roots"])==expected,"incomplete or unexpected Lake root closure")
    tree=root_snapshot(root,candidate)
    packages=locked_packages(root)
    module_rows={}
    for row in actual["modules"]:
        require(set(row)=={"name","packageRoot","source","olean"},"invalid Lake module row")
        name=row["name"]; require(name not in module_rows,"duplicated/ambiguous Lake module")
        module_rows[name]=row
    for name,closure in actual["roots"].items():
        require(isinstance(closure,list) and len(closure)==len(set(closure)) and name not in closure,
                "invalid transImports roster")
        require({name,*closure}<=module_rows.keys(),"missing Lake importer source")
    required=set(expected)
    for values in actual["roots"].values():required.update(values)
    require(set(module_rows)==required,"unrelated or omitted module receipt")
    seals={}; verified={}; source_names={}
    for name,row in module_rows.items():
        pkg=Path(row["packageRoot"]); src=Path(row["source"]); olean=Path(row["olean"])
        rel=source_path_for_module(name)
        require(pkg.resolve(strict=True)==pkg and pkg.is_dir(),"noncanonical package root")
        require(src==pkg/rel,"unsupported or mismatched Lake module source layout")
        require(olean==pkg/".lake/build/lib/lean"/rel.with_suffix(".olean"),
                "unsupported or mismatched Lake module artifact layout")
        if pkg==root:
            blob=tree.get(rel.as_posix())
        else:
            # Existing verified pinned package contract. Unsupported external
            # layout, source or lock fails closed; no guessed module owner.
            require(pkg.parent==root/".lake/packages" and pkg.name in packages,
                    "unknown external dependency")
            if pkg.name not in verified:
                v=verified_package(root,pkg.name,packages[pkg.name])
                require(v is not None,"unverified locked package")
                verified[pkg.name]=v
            actual_pkg, blobs=verified[pkg.name]
            require(actual_pkg==pkg,"package identity mismatch")
            blob=blobs.get(rel.with_suffix("").as_posix())
        require(blob is not None, f"uncommitted source for actual Lake module {name}")
        require(str(src) not in source_names,"two Lake modules claim one source")
        source_names[str(src)]=name
        seals[str(src)]=content_receipt(src,blob)
    for rel in (*CONFIG,*ADAPTERS):
        require(rel in tree,"missing common config or adapter source")
        seals[str(root/rel)]=content_receipt(root/rel,tree[rel])
    for name,relative in roots.items():
        require(Path(module_rows[name]["source"])==root/relative,"wrong requested root source")
    return {"candidate":candidate,"requested":dict(sorted(roots.items())),
            "closures":{k:sorted(v) for k,v in sorted(actual["roots"].items())},
            "modules":module_rows,"sources":seals,"protectedTree":tree}

def check_native_setup(plan, name, descriptor):
    """Same non-module native eligibility as compiler.resolve_context.
    Confirm actual importArts covers exact Lake transitive roster before
    existing RegionLedger performs its own independent region seals.
    Nonempty dynlibs are outside this narrow experiment; use old full path.
    """
    require(name in plan["requested"],"unreviewed actual module")
    require(set(descriptor)=={"importArts","dynlibs"} and descriptor["dynlibs"]==[],
            "unsupported native import descriptor")
    arts=descriptor["importArts"]
    require(isinstance(arts,dict) and set(arts)==set(plan["closures"][name]),
            "actual setup imports differ from verified Lake source closure")
    for module, groups in arts.items():
        expected=Path(plan["modules"][module]["olean"])
        require(isinstance(groups,list) and len(groups) in (1,2) and
                isinstance(groups[0],list) and groups[0] and groups[0][0]==str(expected),
                "actual setup module/artifact path differs from Lake closure")
        allowed={str(expected),str(expected)+".private",str(expected)+".server",
                 str(expected.with_suffix(".ir")),str(expected.with_suffix(".ir.sig"))}
        require(all(isinstance(group,list) and set(group)<=allowed for group in groups),
                "unknown actual import sidecar")
        # The existing RegionLedger, not this check, hashes each binary,
        # checks all ancestors/canonical identities during every invocation,
        # and authenticates unchanged contents at job finish.
    return True

def recheck(root, candidate, requested, actual, initial):
    return verify_plan(root,candidate,requested,actual)==initial

def verify_shared_scope(root, shared, actual):
    require(set(shared)=={"candidate","requested","sources"},"invalid shared job seal")
    require(isinstance(shared["sources"],dict),"invalid full job source roster")
    plan=verify_plan(root,shared["candidate"],shared["requested"],actual)
    for path,seal in plan["sources"].items():
        if Path(path).is_relative_to(root/".lake/packages"):
            continue  # independently verified locked source in verify_plan
        require(shared["sources"].get(path)==seal["sha256"],
                f"actual scope not authenticated by whole-job source seal: {path}")
    return plan
