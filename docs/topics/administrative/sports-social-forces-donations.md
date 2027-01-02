# 社会力量发展体育事业与捐赠赞助：体育法第78条

[English](../../en/topics/administrative/sports-social-forces-donations.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/SocialForcesDonations.lean) · [映射分片](../../mapping/administrative/sports-social-forces-donations.md)

《体育法》第78条规定：国家鼓励社会力量发展体育事业，鼓励对体育事业的捐赠和赞助，保障参与主体的合法权益。通过捐赠财产等方式支持体育事业发展的，依法享受税收优惠等政策。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：社会力量、捐赠赞助、权益保障与税收优惠的具体认定。

## 模型核到的边界

- **第78条**：鼓励社会力量发展体育事业 ∧ 鼓励捐赠和赞助 ∧ 保障参与主体合法权益 ∧ 通过捐赠等方式支持者依法享受税收优惠等政策。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“社会力量”**：主体范围。
2. **“税收优惠等政策”**：优惠类型与申请程序。

## 范围与验证

- 模型证明的是第78条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialForcesDonations.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
