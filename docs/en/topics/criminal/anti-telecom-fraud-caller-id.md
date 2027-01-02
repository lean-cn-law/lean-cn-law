# Caller ID transmission, line rental and international gateway rules: Anti-Telecom Fraud Law Art. 13

[中文](../../../topics/criminal/anti-telecom-fraud-caller-id.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/CallerId.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-caller-id.md)

Article 13 of the Anti-Telecom and Online Fraud Law provides: 电信业务经营者应当规范真实主叫号码传送和电信线路出租，对改号电话进行封堵拦截和溯源核查。电信业务经营者应当严格规范国际通信业务出入口局主叫号码传送，真实、准确向用户提示来电号码所属国家或者地区，对网内和网间虚假主叫、不规范主叫进行识别、拦截。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of “real caller ID transmission”, “line rental”, “modified-number calls”, “international gateway offices” and “false or irregular caller IDs”.

## Boundaries proved by the model

- **Article 13 para. 1**: telecom operator ∧ standardizes caller ID and line rental ∧ blocks/traces modified-number calls.
- **Article 13 para. 2**: telecom operator ∧ standardizes international gateway caller ID ∧ indicates country/region truthfully ∧ identifies and blocks false/irregular caller IDs.

## Examples and boundaries

- Three-way and four-way conjunctions: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Modified-number calls”**: assessment.
2. **“International gateway offices”**: scope.
3. **“Irregular caller IDs”**: standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
