# 各级人民政府对行使权利的保障：集会游行示威法第3条

[English](../../en/topics/constitutional/assembly-rights-safeguards.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean) · [映射分片](../../mapping/constitutional/assembly-rights-safeguards.md)

《集会游行示威法》第3条规定公民行使集会、游行、示威的权利，各级人民政府应当依照本法规定予以保障。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 与既有 `Assembly` 模块不重复。
- 未纳入：公民行使权利与政府依法保障的具体履行及认定。

## 模型核到的边界

- **第3条**：公民行使集会、游行、示威权利 ∧ 各级人民政府依照本法规定予以保障。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“依照本法规定予以保障”**：保障措施与责任。
2. **“各级人民政府”**：层级与部门职责。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsSafeguards.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
