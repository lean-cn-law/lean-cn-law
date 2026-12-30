# 徇私舞弊减刑、假释、暂予监外执行罪：刑法第401条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-judicial-commutation-malpractice.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/JudicialCommutationMalpracticeCrime.lean) · [映射分片](../../mapping/criminal/criminal-judicial-commutation-malpractice.md)

《刑法》第401条规定：司法工作人员徇私舞弊，对不符合减刑、假释、暂予监外执行条件的罪犯，予以减刑、假释或者暂予监外执行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“司法工作人员”“徇私舞弊”“不符合减刑、假释、暂予监外执行条件的罪犯”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第401条（构成要件）**：司法工作人员徇私舞弊 ∧ 对象不符合减刑、假释、暂予监外执行条件 ∧ 予以减刑、假释或者暂予监外执行 → 构成要件成立。
- **第401条（两档法定刑）**：构成要件成立且不属情节严重 → 基本档；构成要件成立且情节严重 → 情节严重档；两档互斥。
- **第401条有期徒刑幅度**：基本档三年以下 = 6–36 个月；情节严重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“司法工作人员”**：范围（监狱、法院、检察院等相关人员）。
2. **“不符合减刑、假释、暂予监外执行条件”**：条件与判断时点。
3. **“徇私舞弊”**：行为形式。
4. **“情节严重”**：认定标准。
5. **与受贿罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第401条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialCommutationMalpracticeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialCommutationMalpracticeCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
