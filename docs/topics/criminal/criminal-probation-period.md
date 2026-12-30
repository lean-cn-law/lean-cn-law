# 缓刑考验期限：刑法第73条的闭区间核验

[English](../../en/topics/criminal/criminal-probation-period.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean) · [映射分片](../../mapping/criminal/criminal-probation-period.md)

《刑法》第73条规定：拘役的缓刑考验期限为原判刑期以上一年以下，但是不能少于二个月。有期徒刑的缓刑考验期限为原判刑期以上五年以下，但是不能少于一年。缓刑考验期限，从判决确定之日起计算。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十三条；辅助法源为第九十九条（以上、以下、以内包括本数）。
- 与既有总则模块不重复。
- 未纳入：“原判刑期”与考验期的宣告、第三款起算日、第72条缓刑适用条件、缓刑撤销、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第73条第一款（拘役缓刑考验期）**：原判拘役刑期 ≤ 缓刑考验期 ≤ 12 个月，且缓刑考验期 ≥ 2 个月（即 [max(原判刑期, 2), 12]）。
- **第73条第二款（有期徒刑缓刑考验期）**：原判有期徒刑刑期 ≤ 缓刑考验期 ≤ 60 个月，且缓刑考验期 ≥ 12 个月（即 [max(原判刑期, 12), 60]）。

## 算例与边界

- 拘役：原判 3 个月时，考验期 2 个月否定（低于原判）、3 与 12 个月成立、13 个月否定；原判 1 个月时，1 个月否定（低于 2 个月下限）、2 个月成立。
- 有期徒刑：原判 24 个月时，11 个月否定、12 个月否定（低于原判）、24 与 60 个月成立、61 个月否定；原判 6 个月时，12 个月成立。

## 待法学复核的问题

1. **“原判刑期”**：指判决宣告的刑期，与第42条拘役期限（1–6 个月）的衔接。
2. **第三款起算日**：从判决确定之日起计算（不在本模型）。
3. **与第72条缓刑适用条件、第74条排除情形的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第73条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
