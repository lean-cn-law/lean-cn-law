# Evidence collection assistance, fraud clue transfer and feedback mechanism: Anti-Telecom Fraud Law Art. 26

[中文](../../../topics/criminal/anti-telecom-fraud-clue-transfer.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/ClueTransfer.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-clue-transfer.md)

Article 26 of the Anti-Telecom and Online Fraud Law provides: 公安机关办理电信网络诈骗案件依法调取证据的，互联网服务提供者应当及时提供技术支持和协助。互联网服务提供者依照本法规定对有关涉诈信息、活动进行监测时，发现涉诈违法犯罪线索、风险信息的，应当依照国家有关规定，根据涉诈风险类型、程度情况移送公安、金融、电信、网信等部门。有关部门应当建立完善反馈机制，将相关情况及时告知移送单位。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “evidence collection according to law”, “fraud clues or risk information” and “risk type and degree”.

## Boundaries proved by the model

- **Article 26 para. 1**: public security collects evidence according to law ∧ internet provider timely provides technical support and assistance.
- **Article 26 para. 2 sentence 1**: monitors fraud information/activities ∧ discovers clues/risk info ∧ transfers by risk type and degree.
- **Article 26 para. 2 sentence 2**: relevant departments ∧ establish feedback mechanism ∧ timely inform transferring unit.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Risk type and degree”**: classification standards.
2. **“Technical support and assistance”**: scope.
3. **“Timely inform”**: time limit.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 26 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
