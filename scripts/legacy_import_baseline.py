"""Resolve protected baseline evidence for deprecated-import transitions.
Normal audit callers remain strict; fetch occurs only during explicit CI setup.
"""
from __future__ import annotations
from pathlib import Path
import argparse, json, os, re, subprocess

OFFICIAL_REPO = "lean-cn-law/lean-cn-law"
OFFICIAL_URLS = {
    "https://github.com/lean-cn-law/lean-cn-law",
    "https://github.com/lean-cn-law/lean-cn-law.git",
    "git@github.com:lean-cn-law/lean-cn-law.git",
    "ssh://git@github.com/lean-cn-law/lean-cn-law.git",
}
ENV = "CNLAW_TRUSTED_IMPORT_BASELINE"
PIN = "CNLAW_CI_TRUSTED_BASE_SHA"
MAIN = "refs/remotes/origin/main"


def git(root, *args):
    try:
        result = subprocess.run(["git", "-C", str(root), *args],
                                capture_output=True, text=True, encoding="utf-8", check=False)
    except (OSError, UnicodeError):
        return None
    return result.stdout.strip() if result.returncode == 0 else None


def sha(value):
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{40}", value) is not None


def dispatch_branch(env):
    ref = env.get("GITHUB_REF", "")
    return (ref.startswith("refs/heads/") and ref != "refs/heads/main"
            and not ref.startswith("refs/heads/bot/"))


def official_ci_root(root: Path, env) -> bool:
    """The original Actions checkout, not a seed or arbitrary temporary repo."""
    workspace = env.get("GITHUB_WORKSPACE")
    if not workspace or env.get("GITHUB_REPOSITORY") != OFFICIAL_REPO:
        return False
    try:
        return Path(workspace).resolve(strict=True) == root.resolve(strict=True)
    except (OSError, ValueError, TypeError):
        return False


def trusted_context(root: Path, candidate: str | None = None, *, expected_base=None, manual=False):
    """Revalidate the locally available official merge base. Never fetch here."""
    root = root.resolve()
    head = git(root, "rev-parse", "HEAD")
    candidate = candidate or head
    if not sha(candidate) or candidate != head:
        return None
    if git(root, "rev-parse", candidate + "^{commit}") != candidate:
        return None
    remotes = ("upstream", "origin") if expected_base is None else ("origin",)
    for remote in remotes:
        if git(root, "config", "--get", f"remote.{remote}.url") not in OFFICIAL_URLS:
            continue
        ref = f"refs/remotes/{remote}/main"
        base = git(root, "merge-base", "--all", ref, candidate)
        if not sha(base) or base == candidate:
            continue
        if expected_base is not None:
            tip = git(root, "rev-parse", ref)
            if base != expected_base or not sha(tip):
                continue
            # A manual branch may lag protected main. An incomplete graph
            # cannot establish that a discovered common ancestor is unique
            # and maximal. Only a complete graph can certify a non-tip base.
            if tip != base and (not manual or
                    git(root, "rev-parse", "--is-shallow-repository") != "false"):
                continue
        return {"gitRoot": root.as_posix(), "candidate": candidate,
                "base": base, "trustedRef": ref}
    return None


def prepare_ci(root: Path, env):
    """Only GitHub official PR metadata or actual protected main supplies a CI pin.
    This is the sole network-capable path; ordinary audit resolution never fetches.
    Manual shallow history may certify the official tip if it is an ancestor;
    a divergent non-tip baseline requires complete history.
    """
    if (env.get("GITHUB_ACTIONS") != "true" or
            not official_ci_root(root, env) or
            git(root, "config", "--get", "remote.origin.url") not in OFFICIAL_URLS):
        return None
    candidate = env.get("GITHUB_SHA")
    if not sha(candidate) or git(root, "rev-parse", "HEAD") != candidate:
        return None
    event = env.get("GITHUB_EVENT_NAME")
    if event == "pull_request":
        base = env.get("CNLAW_EVENT_BASE_SHA")
        if (env.get("CNLAW_EVENT_BASE_REPO") != OFFICIAL_REPO or
                env.get("CNLAW_EVENT_BASE_REF") != "main" or not sha(base) or
                base == candidate or git(root, "rev-parse", "HEAD^1") != base):
            return None
        if git(root, "fetch", "--quiet", "--no-tags", "--depth=1", "origin",
               f"+{base}:{MAIN}") is None:
            return None
    elif event == "workflow_dispatch" and dispatch_branch(env):
        # No arbitrary base SHA input is accepted for a manual draft.
        if git(root, "fetch", "--quiet", "--no-tags", "--depth=2", "origin",
               f"+refs/heads/main:{MAIN}") is None:
            return None
        base = git(root, "rev-parse", MAIN)
        if not sha(base) or base == candidate:
            return None
        # Bounded history expansion is only a way of proving precisely this
        # official tip is an ancestor. Never choose a guessed shallow merge base.
        for depth in (0, 64, 256):
            if git(root, "merge-base", "--is-ancestor", base, candidate) is not None:
                break
            if depth and git(root, "rev-parse", "--is-shallow-repository") == "true":
                if git(root, "fetch", "--quiet", "--no-tags", f"--deepen={depth}",
                       "origin", candidate) is None:
                    return None
        if git(root, "merge-base", "--is-ancestor", base, candidate) is None:
            # Main can advance while a manual CI job is queued. Do not use
            # HEAD^1 or choose an arbitrary older common ancestor. Complete
            # the actual official graph first; reject unavailable history.
            shallow = git(root, "rev-parse", "--is-shallow-repository")
            if shallow == "true":
                if git(root, "fetch", "--quiet", "--no-tags", "--unshallow",
                       "origin", f"+refs/heads/main:{MAIN}", candidate) is None:
                    return None
            if git(root, "rev-parse", "--is-shallow-repository") != "false":
                return None
            tip = git(root, "rev-parse", MAIN)
            if not sha(tip):
                return None
            base = git(root, "merge-base", "--all", MAIN, candidate)
            if not sha(base) or base == candidate:
                return None
        return trusted_context(root, candidate, expected_base=base, manual=True)
    else:
        return None
    return trusted_context(root, candidate, expected_base=base)


def context_for_run(root, env=None):
    """CI requires its previously established protected pin. Local opt-in uses
    the checked-out official ref, never a caller-selected commit."""
    env = os.environ if env is None else env
    if env.get("GITHUB_ACTIONS") == "true":
        event = env.get("GITHUB_EVENT_NAME")
        pin = env.get(PIN)
        if (not official_ci_root(root, env) or not sha(pin)
                or not (event == "pull_request" or
                        (event == "workflow_dispatch" and dispatch_branch(env)))):
            return None
        return trusted_context(root, env.get("GITHUB_SHA"), expected_base=pin,
                               manual=event == "workflow_dispatch")
    return trusted_context(root)


def verify_context(context, env=None):
    if not isinstance(context, dict) or set(context) != {"gitRoot", "candidate", "base", "trustedRef"}:
        return None
    try:
        expected = context_for_run(Path(context["gitRoot"]), env)
    except (OSError, TypeError, ValueError):
        return None
    return context if expected == context else None


def decode_context(raw):
    if not raw:
        return None
    try:
        return verify_context(json.loads(raw))
    except (ValueError, TypeError):
        return None


def set_context(env, root):
    """Replace, not inherit, a possibly stale environment value."""
    env.pop(ENV, None)
    if context := context_for_run(root, env):
        env[ENV] = json.dumps(context, ensure_ascii=False)
    return env


def lean_argument(context):
    if context is None:
        return ""
    fields = ", ".join(f"{k} := {json.dumps(v, ensure_ascii=False)}" for k, v in context.items())
    return f" (legacyImportBaseline := some {{ {fields} }})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare-ci", action="store_true", required=True)
    parser.parse_args()
    context = prepare_ci(Path.cwd(), os.environ)
    # A missing pin never becomes a different base or a successful exemption.
    # Remaining checks still run strictly.
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as out:
        out.write(f"{PIN}={context['base'] if context else ''}\n")
    if context:
        print(f"Verified protected import transition base {context['base']} for {context['candidate']}")
    else:
        print("No verified protected import transition base; deprecated-import audit stays strict.")


if __name__ == "__main__":
    main()
