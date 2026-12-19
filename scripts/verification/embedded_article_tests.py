"""Read a test-only Lean block stored at the end of an article source."""

from pathlib import Path
import sys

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


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: embedded_article_tests.py ARTICLE.lean")
    sys.stdout.buffer.write(read_embedded_article_tests(Path(sys.argv[1])).encode("utf-8"))
