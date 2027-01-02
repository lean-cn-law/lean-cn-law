"""Independent finite oracle for the two outputs in Cards63. No case files."""
from itertools import product


def require(ok, note):
    if not ok:
        raise ValueError(note)


def evaluate(i):
    *risks, near, shown_near, defect, shown, step, prominent, once, active, via = [
        bool(i & (1 << j)) for j in range(14)]
    d0 = not via or active
    d1 = d0 and (not shown_near or near) and (not shown or defect)
    process = step and prominent and once
    confirmations = (active, process and active, process and via)
    values = []
    for short, confirm in product((False, True), confirmations):
        gate = any(risks) or (near and shown_near) or (defect and (short or shown))
        values.append(2 * int(gate) + int(gate and not confirm))
    return 2 * d0 + d1, tuple(values)


def compare(data=None):
    rows = [evaluate(i) for i in range(1 << 14)]
    if data is not None:
        require(len(data) == len(rows), "wrong row count")
        for i, ((status, values), packed) in enumerate(zip(rows, data)):
            # Discard two 8-bit auxiliary reports and the domain flags below them.
            lean = tuple((packed >> (18 + 2 * j)) & 3 for j in reversed(range(6)))
            require((packed & 3, lean) == (status, values), ("Lean/Python", i))
    require(rows[5760][1] == (0, 0, 0, 2, 3, 3), "without a single-purchase step")
    require(rows[7808][1] == (0, 0, 0, 2, 2, 3), "with a single-purchase step")
    for restricted, mask in enumerate((2, 1)):
        for wide, menu in enumerate(((0, 1, 3, 4), tuple(range(6)))):
            table = {i: tuple(v[j] for j in menu) for i, (s, v) in enumerate(rows) if s & mask}
            require(len(table) == (6912 if restricted else 12288), "domain")
            # A differing pair with exactly bit j changed forces retention of j.
            bits = sum(1 << j for j in range(14) if any(
                table.get(i ^ (1 << j), v) != v for i, v in table.items()))
            projected = {}
            for i, v in table.items():
                require(projected.setdefault(i & bits, v) == v, ("not sufficient", i))
            require(bits.bit_count() == 13 + wide - restricted, "coordinate minimum")
            # Every mask denotes one global, nonempty subfamily of the original functions.
            tests = [5760, 7808] if wide else [5760]
            accepted = []
            profiles = set(table.values())
            rejected_by_one = {v: set() for v in profiles}
            for keep in range(1, 1 << len(menu)):
                def loses(v):
                    return set(v) != {x for j, x in enumerate(v) if (keep >> j) & 1}
                bad = {v for v in profiles if loses(v)}
                for v in bad:
                    rejected_by_one[v].add(keep)
                require(bool(bad) == any(table[i] in bad for i in tests), ("suite", keep))
                if not bad:
                    accepted.append(keep)
            require(min(k.bit_count() for k in accepted) == 3, "minimum generators")
            failed = (1 << len(menu)) - 1 - len(accepted)
            require(failed > 0 and (max(map(len, rejected_by_one.values())) == failed) == (not wide),
                    "single-test lower bound")
            print("D", restricted, "readings", len(menu), "facts", len(table), "fields",
                  bits.bit_count(), "sufficient subfamilies", len(accepted), "tests", tests)


if __name__ == "__main__":
    compare()
