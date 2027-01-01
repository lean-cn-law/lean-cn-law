# 涉及国家安全或重大利益的保密申请：专利法第4条

[English](../../en/topics/civil-commercial/patent-secrecy.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentSecrecy.lean) · [映射分片](../../mapping/civil-commercial/patent-secrecy.md)

《专利法》第4条规定申请专利的发明创造涉及国家安全或者重大利益需要保密的，按照国家有关规定办理。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：国家安全、重大利益、需要保密及“国家有关规定”的具体认定。

## 模型核到的边界

- **第4条**：涉及国家安全或者重大利益需要保密成立时，须按照国家有关规定办理。

## 算例与边界

- 情形不成立时视为未触发而成立；情形成立且依规办理时成立；情形成立而未依规办理时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“国家安全或者重大利益”**：与保守国家秘密法、国防专利条例的衔接。
2. **“按照国家有关规定办理”**：是否包括保密审查、保密专利程序及解密。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentSecrecy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentSecrecy.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
