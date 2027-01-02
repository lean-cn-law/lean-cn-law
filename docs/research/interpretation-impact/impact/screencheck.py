"""Replay the screen on the archived projection. This does not open a workbench."""

import csv
import itertools
import json
import statistics
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from reference import grid, ref, sha  # noqa: E402 - use the isolated copy under -I


def bits(*values):
    return "".join(str(int(x)) for x in values)


def read_table():
    lines = (ROOT / "screen.tsv").read_text("utf8").splitlines()
    table = {k: (tag, candidate) for k, tag, candidate in (s.split("\t") for s in lines)}
    assert len(lines) == len(table) == 16
    for flags in itertools.product((0, 1), repeat=4):
        trusted, delta, path, source = flags
        key = bits(*flags)
        lane, permit = table[key]
        if not trusted:
            expected = "hold"
        elif delta:
            expected = "value_changed"
        elif path:
            expected = "path_changed"
        elif source:
            expected = "source_only"
        else:
            expected = "same_recheck_permission"
        assert lane == expected and permit == str(int(key == "1000"))
    return table


def rows():
    """Only adjacent rows with the same observations were compressed."""
    with (ROOT / "inputs/receiver.tsv").open(encoding="utf8", newline="") as stream:
        index = 1
        for item in csv.DictReader(stream, delimiter="\t"):
            end = int(item["last"][1:])
            assert item["first"] == f"R{index:04}" and item["last"] == f"R{end:04}"
            assert index <= end <= 1296
            while index <= end:
                yield f"R{index:04}", item
                index += 1
        assert index == 1297


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    table = read_table()
    evidence = json.loads((ROOT / "inputs/receipt.json").read_bytes())
    assert evidence["grid_sha256"] == sha(ROOT / "inputs/grid.json")
    assert evidence["revision"] == "e334693ca13d9ed0361838d14ee5b96f65f8778e"
    common = evidence["observed_on_all_rows"]
    assert all(
        common[k] is True
        for k in ("desk", "old_refused", "source_changed", "source_queued", "verified_queued")
    )
    assert common["missing_queued"] is common["old_opinion_eligible"] is False
    counts = Counter()
    changed = []
    for r, (key, item) in zip(grid(), rows(), strict=True):
        assert r["id"] == key
        old, new = ref(r, False), ref(r, True)
        assert [item["old"], item["new"]] == [bits(old), bits(new)], key
        path = item["reason0"] != item["reason1"]
        assert path == (r["years"] < 14), key
        lane, candidate = table[bits(True, old != new, path, common["source_changed"])]
        assert lane == item["category"] and candidate == "0", key
        counts[lane] += 1
        if old != new:
            changed.append(key)
    assert changed == json.loads((ROOT / "age-summary.json").read_bytes())["changes"]
    assert counts == {"value_changed": 8, "path_changed": 640, "source_only": 648}
    assert table["0001"] == table["0000"] == ("hold", "0")

    # Paired differences, not the difference of the two medians.
    pairs = evidence["paired_ns"]
    assert len(pairs) == 12 and all(b - a == diff and min(a, b) > 0 for a, b, diff in pairs)
    assert evidence["first_in_pair"] == ["base", "ranked"] * 6
    medians = [statistics.median(c) for c in zip(*pairs)]
    assert medians == [416025603, 425480591, 6679189]
    assert sum(delta > 0 for _, _, delta in pairs) == 10
    print("screen PASS", dict(counts), "paired delta (ns)", medians[2])


if __name__ == "__main__":
    check()
