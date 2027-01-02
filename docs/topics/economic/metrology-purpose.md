# 立法目的：计量法第1条

[English](../../en/topics/economic/metrology-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Metrology/MetrologyPurpose.lean) · [映射分片](../../mapping/economic/metrology-purpose.md)

《计量法》第1条规定：为了加强计量监督管理，保障国家计量单位制的统一和量值的准确可靠，有利于生产、贸易和科学技术的发展，适应社会主义现代化建设的需要，维护国家、人民的利益，制定本法。

## 法源与范围

- 《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）。
- 与既有 `Metrology` 模块不重复。
- 未纳入：五项目的的具体认定。

## 模型核到的边界

- **第1条**：加强计量监督管理 ∧ 保障国家计量单位制统一和量值准确可靠 ∧ 有利于生产贸易科技发展 ∧ 适应现代化需要 ∧ 维护国家和人民利益。

## 算例与边界

- 五项全部成立时，结果成立。任一项被否定，结果就是否定。只有在没有否定项且至少一项待核时，结果才是待核。
- 例如，第一项被否定、第二项待核、其余三项成立，结果仍是否定。把第一项改为成立，结果才变为待核。

## 待法学复核的问题

1. **“量值准确可靠”**：准确度与溯源标准。
2. **“有利于”**：目的解释在执法中的运用。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Metrology.MetrologyPurpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/MetrologyPurpose.lean --check-downstream`：生成 17 个候选（17 有效、0 无效），拦截 17/17，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
