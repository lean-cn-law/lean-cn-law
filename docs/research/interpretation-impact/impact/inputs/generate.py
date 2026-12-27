"""Prespecified reconstruction, no expected labels. Standard library only."""

import itertools as it
import json
from pathlib import Path

C = [
    "intentionalHomicide",
    "intentionalInjury",
    "rape",
    "robbery",
    "drugTrafficking",
    "arson",
    "explosion",
    "dangerousSubstances",
    "other",
]
H = ["death", "serious00", "serious01", "serious10", "serious11", "other"]


def grid():
    for i, (y, c, h, e, a) in enumerate(
        it.product(range(11, 17), C, H, [False, True], [False, True]), 1
    ):
        yield dict(id=f"R{i:04}", years=y, conduct=c, harm=h, egregious=e, approved=a)


def encode():
    return (json.dumps(list(grid()), ensure_ascii=False, indent=2) + "\n").encode()


if __name__ == "__main__":
    if not (Path(__file__).resolve().parents[1] / "modules.json").is_file():
        raise SystemExit("Use impact/replay.py to run inside the temporary workspace.")
    test = Path(__file__).with_name("grid.json")
    if test.exists():
        assert test.read_bytes() == encode()
    else:
        test.write_bytes(encode())
    print(len(list(grid())))
