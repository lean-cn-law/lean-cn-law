# 违规舞弊责任与赛事赌博查处：体育法第112条

[English](../../en/topics/administrative/sports-misconduct-and-gambling-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/MisconductAndGamblingLiability.lean) · [映射分片](../../mapping/administrative/sports-misconduct-and-gambling-liability.md)

《体育法》第112条规定：运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。利用体育赛事从事赌博活动的，由公安机关依法查处。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：违规舞弊、情节严重、违法所得及公安机关查处的具体认定。

## 模型核到的边界

- **第112条第1款**：违反本法规定 ∧ 违规舞弊 ∧ 体育组织依规处理 ∧ 情节严重社会影响恶劣纳入限制禁止名单。
- **第112条第1款（违法所得）**：有违法所得的，没收违法所得，并处一万元以上十万元以下罚款（1000000–10000000 分，含两端）。
- **第112条第2款**：利用体育赛事从事赌博活动 ∧ 由公安机关依法查处。

## 算例与边界

- 主模型四要件合取与两款合取；罚款按分区间端点检验。

## 待法学复核的问题

1. **“情节严重、社会影响恶劣”**：认定标准。
2. **“禁止参加竞技体育活动名单”**：期限与程序。

## 范围与验证

- 模型证明的是第112条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
