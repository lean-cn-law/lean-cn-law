# 守法遵章与国际原则、章程制定与合法性：红十字会法第4条

[English](../../en/topics/social/red-cross-compliance-charter.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean) · [映射分片](../../mapping/social/red-cross-compliance-charter.md)

《红十字会法》第4条规定中国红十字会遵守宪法法律、遵循国际红十字和红新月运动原则、依照日内瓦公约和章程独立自主开展工作，以及章程的依法制定修改与不得与宪法法律相抵触。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 分款建模，彼此不重复。
- 未纳入：守法、国际原则、公约与章程、独立自主及章程抵触的具体认定。

## 模型核到的边界

- **第4条第1款**：遵守宪法法律 ∧ 遵循国际原则 ∧ 依照日内瓦公约及其附加议定书和章程 ∧ 独立自主开展工作。
- **第4条第2款**：全国会员代表大会依法制定或者修改章程 ∧ 章程不与宪法法律相抵触。

## 算例与边界

- 第1款四要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。
- 第2款章程抵触时否定。

## 待法学复核的问题

1. **“独立自主地开展工作”**：与政府监督管理的关系。
2. **“章程不得与宪法和法律相抵触”**：抵触的审查机制。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/ComplianceAndCharter.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
