# 公平竞争、体育道德与禁止赌博：体育法第51条

[English](../../en/topics/administrative/sports-fair-competition-anti-gambling.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/FairCompetitionAndAntiGambling.lean) · [映射分片](../../mapping/administrative/sports-fair-competition-anti-gambling.md)

《体育法》第51条规定：体育赛事实行公平竞争的原则。体育赛事活动组织者和运动员、教练员、裁判员应当遵守体育道德和体育赛事规则，不得弄虚作假、营私舞弊。严禁任何组织和个人利用体育赛事从事赌博活动。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：公平竞争、体育道德、弄虚作假和赌博的具体认定。

## 模型核到的边界

- **第51条**：公平竞争原则 ∧ 遵守体育道德和赛事规则 ∧ 不弄虚作假、营私舞弊 ∧ 严禁利用体育赛事从事赌博活动。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“营私舞弊”**：与贿赂、操纵比赛的关系。
2. **“赌博活动”**：网络投注与赛事竞猜的边界。

## 范围与验证

- 模型证明的是第51条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.FairCompetitionAndAntiGambling.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
