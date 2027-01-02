# Publicity, education and prevention duties of units and individuals: Anti-Telecom Fraud Law Art. 8

[中文](../../../topics/criminal/anti-telecom-fraud-public-education.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/PublicEducation.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-public-education.md)

Article 8 of the Anti-Telecom and Online Fraud Law provides: 各级人民政府和有关部门应当加强反电信网络诈骗宣传，普及相关法律和知识，提高公众对各类电信网络诈骗方式的防骗意识和识骗能力。教育行政、市场监管、民政等有关部门和村民委员会、居民委员会，应当结合电信网络诈骗受害群体的分布等特征，加强对老年人、青少年等群体的宣传教育，增强反电信网络诈骗宣传教育的针对性、精准性，开展反电信网络诈骗宣传教育进学校、进企业、进社区、进农村、进家庭等活动。各单位应当加强内部防范电信网络诈骗工作，对工作人员开展防范电信网络诈骗教育；个人应当加强电信网络诈骗防范意识。单位、个人应当协助、配合有关部门依照本法规定开展反电信网络诈骗工作。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the specific assessment of publicity, education and prevention concepts.

## Boundaries proved by the model

- **Article 8 para. 1**: government publicity and popularization.
- **Article 8 para. 2**: targeted education by specified entities.
- **Article 8 para. 3 sentence 1**: internal prevention and staff education.
- **Article 8 para. 3 sentence 2**: individual prevention awareness.
- **Article 8 para. 3 sentence 3**: assistance and cooperation by units and individuals.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Victim distribution characteristics”**: assessment.
2. **“Targeted and precise publicity”**: standards.
3. **“Internal prevention”**: requirements.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 8 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PublicEducation.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
