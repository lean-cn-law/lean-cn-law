# 军队与国防科技工业系统计量工作监督管理办法：计量法第32条

[English](../../en/topics/economic/metrology-military-measures.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Metrology/MilitaryAndDefenseMetrologyMeasures.lean) · [映射分片](../../mapping/economic/metrology-military-measures.md)

《计量法》第32条规定：中国人民解放军和国防科技工业系统计量工作的监督管理办法，由国务院、中央军事委员会依据本法另行制定。

## 法源与范围

- 《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）。
- 与既有 `Metrology` 模块不重复。
- 未纳入：军队与国防科技工业系统计量工作及制定办法的具体认定。

## 模型核到的边界

- **第32条**：中国人民解放军和国防科技工业系统计量工作 ∧ 监督管理办法由国务院、中央军委依据本法另行制定。

## 算例与边界

- 两要件合取：全部必要条件成立 → 成立；只要一项明确否定 → 否定；无任一要件被否定而有未定 → 未定。

## 待法学复核的问题

1. **“另行制定”**：办法内容与生效衔接。
2. **“国防科技工业系统”**：适用范围。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Metrology/MilitaryAndDefenseMetrologyMeasures.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
