# Police combating mechanism, team cooperation and filing investigation: Anti-Telecom Fraud Law Art. 27

[中文](../../../topics/criminal/anti-telecom-fraud-police-duties.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PoliceDuties.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-police-duties.md)

Article 27 of the Anti-Telecom and Online Fraud Law provides: 公安机关应当建立完善打击治理电信网络诈骗工作机制，加强专门队伍和专业技术建设，各警种、各地公安机关应当密切配合，依法有效惩处电信网络诈骗活动。公安机关接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “specialized teams and technical construction”, “police types and local organs” and “filing and investigation under the Criminal Procedure Law”.

## Boundaries proved by the model

- **Article 27 para. 1**: public security organ ∧ mechanism ∧ team/technical construction ∧ cooperation ∧ punishing according to law.
- **Article 27 para. 2**: receives report or discovers fraud ∧ files and investigates under Criminal Procedure Law.

## Examples and boundaries

- Five-way and two-way conjunctions: any element negated → negated; an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Specialized team and technical construction”**: standards.
2. **“Cooperation across police types and local organs”**: mechanism.
3. **“Filing and investigation”**: interaction with Criminal Procedure Law.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 27 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PoliceDuties.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
