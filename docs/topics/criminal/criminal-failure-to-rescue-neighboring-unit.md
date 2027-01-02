# 拒不救援友邻部队罪：刑法第429条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-failure-to-rescue-neighboring-unit.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean) · [映射分片](../../mapping/criminal/criminal-failure-to-rescue-neighboring-unit.md)

《刑法》第429条规定：在战场上明知友邻部队处境危急请求救援，能救援而不救援，致使友邻部队遭受重大损失的，对指挥人员，处五年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百二十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“战场”“友邻部队”“处境危急”“请求救援”“能救援”“不救援”“重大损失”“指挥人员”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第429条（构成要件）**：明知友邻部队处境危急 ∧ 请求救援 ∧ 能救援 ∧ 不救援 ∧ 致使友邻部队遭受重大损失 → 构成要件成立（处罚对象为指挥人员）。
- **第429条有期徒刑幅度**：五年以下 = 6–60 个月（本条法定刑仅设“五年以下有期徒刑”）。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“友邻部队”“处境危急”**：认定标准。
2. **“请求救援”“能救援而不救援”**：认定标准与能力判断。
3. **“致使友邻部队遭受重大损失”**：认定标准与因果关系。
4. **“指挥人员”**：范围。
5. **与战时违抗命令罪等的界限**：留待法学复核。

## 范围与验证

- 模型证明的是第429条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
