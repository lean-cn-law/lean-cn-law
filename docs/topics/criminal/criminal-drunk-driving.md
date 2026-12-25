# 危险驾驶：刑法第133条之一的四项情形与所有人、管理人责任

[English](../../en/topics/criminal/criminal-drunk-driving.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DrunkDrivingCrime.lean) · [映射分片](../../mapping/criminal/criminal-drunk-driving.md)

刑法第133条之一（危险驾驶罪）：在道路上驾驶机动车，有下列情形之一的，处拘役，并处罚金：（一）追逐竞驶，情节恶劣的；（二）醉酒驾驶机动车的；（三）从事校车业务或者旅客运输，严重超过额定乘员载客，或者严重超过规定时速行驶的；（四）违反危险化学品安全管理规定运输危险化学品，危及公共安全的。机动车所有人、管理人对前款第三项、第四项行为负有直接责任的，依照前款的规定处罚。有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百三十三条之一。
- 与同章其他条文（第116–126、129–132条）分属不同条文，不重复。
- 未纳入：本条法定刑仅为拘役并处罚金，无有期徒刑档（故无月数模型）；拘役期限、罚金数额，第三款择一重，与交通肇事罪（第133条）等罪的竞合，“道路”“机动车”“醉酒”等要件的认定，自首立功与宣告刑裁量。

## 模型核到的边界

- **第133条之一第1款（构成要件，四项情形择一）**：在道路上驾驶机动车 ∧（追逐竞驶情节恶劣 ∨ 醉酒驾驶 ∨ 校车或旅客运输严重超载或严重超速 ∨ 违规运输危险化学品危及公共安全）→ 成立。
- **第133条之一第2款（所有人、管理人责任）**：机动车所有人、管理人 ∧ 对前款第三项、第四项行为负有直接责任 → 依照前款的规定处罚。

## 算例与边界

- 在道路上驾驶机动车 + 醉酒驾驶 → 构成要件成立；在道路上驾驶机动车 + 四项均不成立 → 否定；未在道路上驾驶机动车而醉酒 → 否定；一项情形未定而其余否定 → 未定。
- 所有人、管理人 + 对第三项或第四项负有直接责任 → 第2款成立；对第一项、第二项的行为不适用第2款。
- 第2款主体要件否定 → 第2款否定。

## 待法学复核的问题

1. **“道路”“机动车”**：道路的范围（是否包括校园、小区、停车场等）；机动车的范围（电动自行车等）。
2. **四项情形**：“追逐竞驶，情节恶劣”的标准；“醉酒”的认定（血液酒精含量标准）；“严重超过额定乘员载客”“严重超过规定时速”的幅度；“危险化学品”“危及公共安全”的认定。
3. **第2款与第三款**：所有人、管理人“直接责任”的认定；第三款与交通肇事罪等罪竞合时的择一重规则。

## 范围与验证

- 模型证明的是第133条之一所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DrunkDrivingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DrunkDrivingCrime.lean --check-downstream`：生成 24 个候选（22 有效、2 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第133条之一.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-drunk-driving.json`](../../../data/semantic_coverage/criminal-drunk-driving.json)。
