# 传染病防治失职罪：刑法第409条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-infectious-disease-supervision-negligence.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseSupervisionNegligenceCrime.lean) · [映射分片](../../mapping/criminal/criminal-infectious-disease-supervision-negligence.md)

《刑法》第409条规定：从事传染病防治的政府卫生行政部门的工作人员严重不负责任，导致传染病传播或者流行，情节严重的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“从事传染病防治的政府卫生行政部门的工作人员”“严重不负责任”“传染病传播或者流行”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第409条（构成要件）**：从事传染病防治的政府卫生行政部门的工作人员严重不负责任 ∧ （导致传染病传播 ∨ 导致传染病流行） ∧ 情节严重 → 构成要件成立。
- **第409条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 合取 + 择一：工作人员严重不负责任 ∧ （传播 ∨ 流行） ∧ 情节严重 → 成立；工作人员严重不负责任与情节严重均成立时，传播与流行至少一项成立即成立；传播未定且流行成立 → 成立，传播未定且流行否定 → 未定；传播与流行均否定，或工作人员严重不负责任、情节严重任一否定 → 否定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“从事传染病防治的政府卫生行政部门的工作人员”**：范围（含疾控机构等）。
2. **“严重不负责任”**：认定标准。
3. **“传染病传播或者流行”**：认定标准与因果关系。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第409条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseSupervisionNegligenceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseSupervisionNegligenceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
