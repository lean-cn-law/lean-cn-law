"""Read a test-only Lean block stored at the end of an article source."""

from pathlib import Path
import sys

SEMANTICS_TEST_ROOT = "CnLaw/Semantics"
START = "/- CNLAW-EMBEDDED-TESTS"
END = "CNLAW-END-TESTS -/"


def _has_command(body: str) -> bool:
    """Reject whitespace and comments, including nested Lean block comments."""
    i, depth = 0, 0
    while i < len(body):
        if body.startswith("/-", i):
            depth += 1
            i += 2
        elif depth:
            if body.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif body.startswith("--", i):
            end = body.find("\n", i)
            i = len(body) if end < 0 else end + 1
        elif body[i].isspace():
            i += 1
        else:
            return True
    return False


def extract_embedded_tests(source: str) -> str:
    """Return the sole EOF block, retaining the article's original line numbers."""
    lines = source.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.rstrip("\r\n") == START]
    ends = [i for i, line in enumerate(lines) if line.rstrip("\r\n") == END]
    if len(starts) != 1 or len(ends) != 1:
        raise ValueError("expected exactly one embedded test block")
    first, last = starts[0], ends[0]
    if last <= first + 1 or any(line.strip() for line in lines[last + 1:]):
        raise ValueError("embedded tests must be nonempty and at the end of the file")
    body = "".join(lines[first + 1:last])
    if not _has_command(body):
        raise ValueError("embedded test block is empty")
    return "\n" * (first + 1) + body


def read_embedded_article_tests(path: Path) -> str:
    try:
        return extract_embedded_tests(path.read_text(encoding="utf-8"))
    except ValueError as error:
        raise ValueError(f"{path}: {error}") from error


def has_embedded_test_marker(source: str) -> bool:
    """A partial marker also requires validation; it must not be silently skipped."""
    lines = source.splitlines()
    return START in lines or END in lines


def discover_embedded_articles(root: Path) -> list[Path]:
    """Discover every marked semantic source, validating the exact EOF block."""
    paths = []
    for path in sorted((root / SEMANTICS_TEST_ROOT).rglob("*.lean")):
        source = path.read_text(encoding="utf-8")
        if has_embedded_test_marker(source):
            read_embedded_article_tests(path)
            paths.append(path)
    return paths


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--verify":
        root = Path(__file__).resolve().parents[2]
        sys.path.insert(0, str(root / "scripts"))
        from verification.verify import run_embedded_article
        article = Path(sys.argv[2]).resolve()
        try:
            relative = article.relative_to(root / SEMANTICS_TEST_ROOT)
        except ValueError as error:
            raise SystemExit("expected an article under " + SEMANTICS_TEST_ROOT) from error
        run_embedded_article(relative.as_posix())
    elif len(sys.argv) == 2:
        sys.stdout.buffer.write(read_embedded_article_tests(Path(sys.argv[1])).encode("utf-8"))
    else:
        raise SystemExit("usage: embedded_article_tests.py [--verify] ARTICLE.lean")
