# Civil Code existing-theorem coverage backfill

[中文](../../../topics/civil-commercial/civil-code-coverage-backfill.md) · [Mapping shard](../../mapping/civil-commercial/civil-code-coverage-backfill.md) · [Coverage registration](../../../../data/semantic_coverage/civil-code-coverage-backfill.json)

This backfill registers 54 already-modeled articles of the PRC Civil Code (`cn_03_001`, adopted 2020-05-28) from existing semantic modules on main into the coverage ledger for the first time, without modifying any Lean model.

## Scope

- Covers 30 existing modules, including contract qualification, prescription suspension, construction price priority, sale inspection and quality remedies, pledge and lien, guarantee and mortgage, lease and work contracts, wills, personality rights and tort, and commencement.
- Article list: 153, 172, 194, 200–204, 278, 285, 465, 490, 502, 509, 533, 538–543, 560, 561, 565–567, 574, 580, 582, 620–623, 752, 793, 795, 799, 801, 806, 807, 899, 900, 903, 912, 922, 937, 960, 1135, 1138, 1140, 1154, 1199, 1200, 1260.
- Not included: any new or modified Lean model, source-edition changes or substantive review of articles.

## Coverage effect

- Registered articles: 158 → 212 (16.83% of 1260).
- Unregistered articles: 1102 → 1048.

## Review and validation

- The substantive mapping of theorems to articles and whether existing models omit exceptions or judicial interpretations still require independent legal and engineering review.
- `python scripts/semantic_coverage.py --law-id cn_03_001 --json`: matches the registration.
- `python scripts/verify_all.py --stage topic --base origin/main`, `--stage checks --base origin/main`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: no added or modified Semantics modules.
