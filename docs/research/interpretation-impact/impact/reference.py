"""Policy in an independent form, mapping facts to the minimum eligible age."""

import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


C14 = frozenset(
    "intentionalHomicide rape robbery drugTrafficking arson explosion dangerousSubstances".split()
)
C12 = frozenset(["intentionalHomicide", "intentionalInjury"])
SERIOUS = frozenset(["death", "serious00", "serious01", "serious10", "serious11"])
H12 = frozenset(["death", "serious11"])


def minimum(r, amended, same_class=True):
    c, h = r["conduct"], r["harm"]
    if amended and c in C12 and h in H12 and r["approved"] and r["egregious"]:
        return 12
    if not amended and not same_class and c == "dangerousSubstances":
        return 16
    if c in C14 or (c == "intentionalInjury" and h in SERIOUS):
        return 14
    return 16


def ref(r, amended, same_class=True):
    return r["years"] < minimum(r, amended, same_class)


def grid():
    assert (
        sha(ROOT / "inputs/grid.json")
        == "dcceca6c019baf48082347c92a4a26dc4ef7bbe12bbed76a8f2ec581d924467d"
    )
    rs = json.loads((ROOT / "inputs/grid.json").read_text(encoding="utf8"))
    slots = {
        tuple(r[k] for k in ("years", "conduct", "harm", "egregious", "approved")) for r in rs
    }
    domain = set(
        itertools.product(
            range(11, 17),
            C14 | {"intentionalInjury", "other"},
            SERIOUS | {"other"},
            [False, True],
            [False, True],
        )
    )
    assert len(rs) == len(domain) == 1296 and slots == domain
    for i, r in enumerate(rs, 1):
        assert r["id"] == f"R{i:04}" and type(r["years"]) is int
        assert type(r["egregious"]) is bool and type(r["approved"]) is bool
    return rs
