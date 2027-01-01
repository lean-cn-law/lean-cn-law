## Civil Code Existing-Theorem Coverage Backfill (54 Articles)

This PR registers public theorem witnesses already present in 30 semantic modules on main but not yet registered in the coverage ledger for 54 articles of the PRC Civil Code (`cn_03_001`, adopted 2020-05-28) into the new shard [`data/semantic_coverage/civil-code-coverage-backfill.json`](../../../../data/semantic_coverage/civil-code-coverage-backfill.json). No Lean model is added or modified.

| Item | Description |
| --- | --- |
| Articles | 153, 172, 194, 200–204, 278, 285, 465, 490, 502, 509, 533, 538–543, 560, 561, 565–567, 574, 580, 582, 620–623, 752, 793, 795, 799, 801, 806, 807, 899, 900, 903, 912, 922, 937, 960, 1135, 1138, 1140, 1154, 1199, 1200, 1260 (54 articles) |
| Existing modules | 30 modules, mainly in `Contracts`, `GeneralProvisions`, `Succession`, `Tort` |
| Registration | Only `law_id`, `article`, existing `module` and public `theorem` witness per article; theorem statements and proofs unchanged |
| Coverage effect | Registered Civil Code articles rise from 158/1260 (12.54%) to 212/1260 (16.83%); unregistered articles fall from 1102 to 1048 |

**Review scope.** Registration uses entries identified by `semantic_coverage.py --discover-unregistered`; the substantive mapping of each theorem to its article still requires independent legal and engineering review. This PR only registers coverage and does not treat existing proofs as legal confirmation.

**Validation.** `python scripts/semantic_coverage.py --law-id cn_03_001 --json` (158 before, 212 after); `python scripts/verify_all.py --stage topic --base origin/main`; `python scripts/verify_all.py --stage checks --base origin/main`; `python scripts/check_semantics_conformance.py --base origin/main` (no added or modified Semantics modules).
