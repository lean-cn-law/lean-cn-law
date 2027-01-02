# 《刑法》第 14–15 条（故意、过失与假想防卫学说分歧）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/IntentAndNegligence.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.IntentAndNegligence`
- **主法源**：《中华人民共和国刑法》（`cn_08_001`，2024-03-01 施行）第 14 条、第 15 条
- **避撞说明**：不重复覆盖在审 PR #4742（第 13 条但书）与在审 PR #4741（第 16 条不可抗力/意外事件）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 14 条 | `art14IntentionalCrime`、`art14ClassifyIntent`、`art14_intent_iff_and_kinds` | 就同一危害结果识别故意主观要件并细分直接故意与间接故意（放任不附加情绪冷漠要求）；先判总故意修复 `(U,F,F)` 返回 `some .notIntent`，`(T,U,T)` 保持故意成立而类型待定（`none`） |
| 第 15 条第 1–2 款 | `art15NegligenceConduct`、`art15NegligenceCriminalLiability`、`art15_negligence_and_statutory_gate_iff` | 疏忽大意与过于自信两类过失（要求相应可归责结果发生）；确定缺乏适用的过失处罚法律依据时排除该过失归责路径的刑事责任（待查 `P=.undetermined` 保持待查；不自动排除其他罪名或推出民事行政责任） |
| 假想防卫分歧 | `putativeDefenseIntentNegationLiability`、`putativeDefenseStrictCulpabilityLiability`、`putative_defense_disagree_and_unavoidable_converge` | 针对对正当化事实前提发生错误认识的同一既遂结果犯设定（假定事实若为真足以正当化、其余成立条件满足），以 `DisagreeOn` 见证在 `(A=T, H=T, P=F)` 上两模型归责正负分离；`A=F` 或 `(T,F,F)` 均不支持该罪正归责；`(T,T,T)` 两端同为 `true` 但责任性质分别为过失与故意 |

## 二、规范边界声明

- 本模块仅刻画《刑法》第 14–15 条文义结构与假想防卫两种代表性立场的条件化逻辑后果差异，不作单方立法断言；德国 `StGB §17` 对可避免禁止错误仅规定可酌情减轻，不自动免刑。
- 布尔值 `false` 仅表征“在该模型设定下不支持按该罪归责”，不等于“整案无罪”。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
