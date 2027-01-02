# 刑事责任的转致规定：集会游行示威法第29条

[English](../../en/topics/constitutional/assembly-criminal-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean) · [映射分片](../../mapping/constitutional/assembly-criminal-liability.md)

《集会游行示威法》第29条分五款将集会、游行、示威中的犯罪行为、携带武器管制刀具或爆炸物、未申请或偏离许可又拒不服从解散命令严重破坏社会秩序、包围冲击国家机关、占领公共场所拦截车辆或聚众堵塞交通严重破坏秩序等行为，转致依照刑法追究刑事责任。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分五款建模，彼此不重复。
- 未纳入：各项犯罪行为与刑事责任的具体认定；具体罪名与刑罚依刑法另行认定。

## 模型核到的边界

- **第29条第1款**：举行活动有犯罪行为 ∧ 依照刑法追究刑事责任。
- **第29条第2款**：携带武器、管制刀具或者爆炸物 ∧ 依照刑法追究刑事责任。
- **第29条第3款**：未申请或偏离许可 ∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 追究刑事责任。
- **第29条第4款**：包围、冲击国家机关 ∧ 致使公务或国事活动不能正常进行 ∧ 追究刑事责任。
- **第29条第5款**：占领公共场所、拦截车辆行人或者聚众堵塞交通 ∧ 严重破坏公共或交通秩序 ∧ 追究刑事责任。

## 算例与边界

- 各款合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“严重破坏社会秩序”**：与刑法聚众扰乱社会秩序等罪名的衔接。
2. **“负责人和直接责任人员”**：范围认定。
3. **携带管制刀具**：管制刀具认定标准。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CriminalLiabilityReferral.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
