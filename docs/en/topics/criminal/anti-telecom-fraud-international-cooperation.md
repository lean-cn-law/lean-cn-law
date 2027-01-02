# International law enforcement and judicial cooperation: Anti-Telecom Fraud Law Art. 37

[中文](../../../topics/criminal/anti-telecom-fraud-international-cooperation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternationalCooperation.lean) · [Mapping](../../mapping/criminal/anti-telecom-fraud-international-cooperation.md)

Article 37 of the Anti-Telecom and Online Fraud Law provides: 国务院公安部门等会同外交部门加强国际执法司法合作，与有关国家、地区、国际组织建立有效合作机制，通过开展国际警务合作等方式，提升在信息交流、调查取证、侦查抓捕、追赃挽损等方面的合作水平，有效打击遏制跨境电信网络诈骗活动。

## Sources and scope

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）.
- Distinct from the existing `AntiTelecomFraud` modules; no duplication.
- Not covered: the assessment of international law enforcement/judicial cooperation, cooperation mechanisms and international police cooperation.

## Boundaries proved by the model

- **Article 37**: five-way conjunction (departmental coordination, international cooperation, mechanism building, cooperation level enhancement, cross-border combat).

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“International law enforcement and judicial cooperation”**: scope and forms.
2. **“Effective cooperation mechanisms”**: standards.
3. **“Cross-border telecom network fraud”**: assessment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 37 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
