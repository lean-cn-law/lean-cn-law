# 申报纳税、执照交验与不可抗力停泊：船舶吨税法第7条

[English](../../en/topics/economic/tonnage-tax-declaration-formalities.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/TonnageTax/DeclarationAndLicenseFormalities.lean) · [映射分片](../../mapping/economic/tonnage-tax-declaration-formalities.md)

《船舶吨税法》第7条规定：应税船舶在进入港口办理入境手续时，应当向海关申报纳税领取吨税执照，或者交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶在离开港口办理出境手续时，应当交验吨税执照（或者申请核验吨税执照电子信息）。应税船舶负责人申领吨税执照时，应当向海关提供下列文件：（一）船舶国籍证书或者海事部门签发的船舶国籍证书收存证明；（二）船舶吨位证明。应税船舶因不可抗力在未设立海关地点停泊的，船舶负责人应当立即向附近海关报告，并在不可抗力原因消除后，依照本法规定向海关申报纳税。

## 法源与范围

- 《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）。
- 与既有 `TonnageTax` 模块不重复。
- 未纳入：出入境手续、申领文件类型、不可抗力及报告申报的具体认定。

## 模型核到的边界

- **第7条第1款**：入境手续申报纳税并领证或交验核验 ∧ 出境手续交验执照或核验电子信息。
- **第7条第2款**：申领执照提供国籍证书或收存证明 ∧ 船舶吨位证明。
- **第7条第3款**：不可抗力在未设海关地点停泊 ∧ 立即报告附近海关 ∧ 不可抗力消除后依法申报纳税。

## 算例与边界

- 三款分别建模，均为合取要件。

## 待法学复核的问题

1. **“申请核验吨税执照电子信息”**：电子核验效力。
2. **“不可抗力”**：不可抗力范围与报告时限。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/TonnageTax/DeclarationAndLicenseFormalities.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
