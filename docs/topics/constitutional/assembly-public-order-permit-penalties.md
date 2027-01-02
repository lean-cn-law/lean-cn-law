# 违反治安管理与未申请、未按许可进行的处罚：集会游行示威法第28条

[English](../../en/topics/constitutional/assembly-public-order-permit-penalties.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean) · [映射分片](../../mapping/constitutional/assembly-public-order-permit-penalties.md)

《集会游行示威法》第28条规定违反治安管理行为的处罚，以及未申请、申请未获许可或者未按许可内容进行且不听制止时，公安机关可以对其负责人和直接责任人员处警告或者十五日以下拘留。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：违反治安管理行为、两种情形、责任人员及处罚的具体认定；“十五日以下”以精确整数天数表达；“可以处以”为裁量性规范。

## 模型核到的边界

- **第28条第1款**：举行集会、游行、示威 ∧ 违反治安管理行为 ∧ 依法处罚。
- **第28条第2款**：举行活动 ∧ （未申请或申请未获许可 ∨ 未按许可内容进行且不听制止）∧ 拘留 ≤ 15 日 ∧ 处警告或者拘留。

## 算例与边界

- 拘留第15日成立、第16日否定；任一情形成立即可满足情形要件。
- 情形要件：未申请/申请未获许可与未按许可内容进行且不听制止任一成立即成立，两项均否定即否定，两项均未成立且部分未定时未定；结合举行活动、十五日上限及处罚要件，任一共同要件否定时整体否定。

## 待法学复核的问题

1. **“不听制止”**：制止主体与证据。
2. **“负责人和直接责任人员”**：认定范围。
3. **警告或拘留的裁量**：裁量基准。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
