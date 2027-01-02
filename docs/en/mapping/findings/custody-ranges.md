## When does adding fixed-term imprisonment lower the custody ceiling?

Module and namespace `CnLaw.Findings.NationalAudit.CustodyRanges`. A [criminal law review](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-8036683713) distinguishes changes to sentencing ranges from choices within them. The [proofs](../../../../CnLaw/Findings/NationalAudit/CustodyRanges.lean) allow nonempty lists of any length, comparing a detention group alone with the same group plus ordinary fixed-term imprisonment in a single judgment.

### Is nine months still available?

Take two offences carrying six months of criminal detention each. All offences precede the pronouncement of judgment. Hold the initial terms fixed, use whole months and compare each row with the first.

| Additional terms | Range for the principal penalty | Can the court select nine months? |
| --- | --- | --- |
| None | Detention, 6 to 12 | Yes |
| One fixed term of 6 | Imprisonment, 6 | No, the ceiling drops by six |
| One fixed term of 10 | Imprisonment, 10 | No, a longer term of ten remains available |
| Two fixed terms of 6 each | Imprisonment, 6 to 12 | Yes |
| One fixed term of 12 | Imprisonment, 12 | No, the old ceiling remains attainable |

The test asks whether any former choice exceeds **every** new one. Nine months meets this test in the second row. In the fourth row one can choose eleven first and ten later even though both ranges are identical.

### Which inputs lower the ceiling?

[Criminal Law Articles 42, 45, 69 and 99](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_890f1333b6284c3cbb225c3cd2647c4b.html), revised in 2023 and effective 1 March 2024, supply the inclusive endpoints and combination rules. Individual detention terms span 1 to 6 months and ordinary fixed terms 6 to 180. The detention ceiling is the lesser of the sum and 12. The cap for fixed terms is 240 months for totals below 420 and 300 from 420 onwards.

- The old floor is at most six and the new one at least six. The ceiling falls exactly when there is one additional fixed term shorter than both the detention sum and twelve months. Detention terms can differ.
- At least two fixed terms guarantee a new ceiling of at least twelve months. The maximum loss of six requires, and follows from, a detention sum of at least twelve months and one fixed term of six.
- These are sentence lengths. [SPC Q&A, batch 38, question 1](https://www.court.gov.cn/zixun/xiangqing/504661.html) separately addresses credit for prior detention. Time actually served, comparative severity, omitted offences, public surveillance, supplementary penalties and commutation are outside this calculation. Legal classification remains open.

### Two comparisons and a proposed change

Strong ordering requires the first upper bound to be at most the second lower bound. Weak ordering requires both endpoints to be nondecreasing. For nonempty closed ranges the latter means each old choice has a new one at least as high and each new choice has an old one at most as high. At identical relative positions, the second value cannot fall. Use a positive denominator and compare without rounding.

The [earlier proposal](../../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean) takes the longer of two selected terms. The reviewer uses this as the floor, with the ceiling at the smaller of the sum and the applicable cap. At a cap of 240, replacing the pair 6 and 6 with 9 and 6 moves the range from 6–12 to 9–15. Choices of eleven and ten coexist with rising endpoints. This counterfactual assumes valid group choices, comparable units and a supplied cap. Day conversion and the choice of aggregate for the cap remain open. The proposal is excluded from current rules.

### Proof index

| Check | Proofs |
| --- | --- |
| Inverted choices, strong ordering, weak ordering and a fixed relative position | `reversal_iff`, `endpoints_iff`, `fixed_position` |
| Invalid lists and agreement with [group validity](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBridgesAndSpecialStatutes.lean) and [principal plans](../../../../CnLaw/Semantics/Criminal/Sentencing/PenaltyCombination.lean) | `compare_iff`, `unsupported_iff`, `fixed_choices`, `execution_plans` |
| Nonempty ranges, multiple terms, exact condition for a falling ceiling, weak ordering and maximum loss | `bounds`, `multiple_terms`, `ceiling_falls_iff`, `weak_failure_iff`, `maximum_drop` |
| A pair without shortening, a former choice above all new choices, and totals of 419 and 420 | `not_every_choice_shortens`, `lost_choice_iff`, `examples`, `chosen_months` |
| Counterfactual status, permitted choices, nondecreasing inputs and overlapping ranges | `draft_not_current`, `draft_limits`, `draft_endpoints`, `draft_overlap` |

[Proof links](../../../../data/defect_findings/custody_ranges.json) retain the identifier `eeb82cd763e3`.
