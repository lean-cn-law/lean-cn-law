"""Independent finite controls for role swaps, event merging and shared witnesses."""
from itertools import product


def status(row):
    completions = product(*[(0, 1) if bit is None else (bit,) for bit in row])
    return frozenset(not ((a or b or c) and x) for a, b, c, x in completions)


rows = list(product((0, 1, None), repeat=4))
swaps = [(r, (r[1], r[0], r[2], r[3])) for r in rows]
assert len(rows) == 81 and all(status(a) == status(b) for a, b in swaps)
assert sum(a != b for a, b in swaps) == 54

events = list(product((0, 1), repeat=4))
bad = [(u, v) for u, v in product(events, repeat=2)
       if status(u) == status(v) == {True}
       and status(tuple(a or b for a, b in zip(u, v, strict=True))) == {False}]
assert len(events)**2 == 256 and len(bad) == 14
assert ((1, 0, 0, 0), (0, 0, 0, 1)) in bad

# Three criteria. Each supports one or both of the same two hypothetical products.
masks = list(product((1, 2, 3), repeat=3))
joint = [row for row in masks if row[0] & row[1] & row[2]]
assert len(joint) == 15 and len(masks) - len(joint) == 12
assert (1, 3, 1) in joint and (1, 3, 2) not in joint
