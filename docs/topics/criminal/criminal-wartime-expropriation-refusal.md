# 战时拒绝军事征收、征用罪：刑法第381条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-wartime-expropriation-refusal.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean) · [映射分片](../../mapping/criminal/criminal-wartime-expropriation-refusal.md)

《刑法》第381条规定：战时拒绝军事征收、征用，情节严重的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百八十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 第381条属于分则第七章（危害国防利益罪）。本模块导入既有 [`art381RefuseRequisitionModel`](../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean)，该模型单独核验战时条件，输出含拘役的 0–36 个月合并量刑带。联合定理 `art377_and_art381_wartime_only_gates_iff` 在[覆盖分片](../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json)中登记于第377条。本模块区分两种战时拒绝行为，用三值判断要件，仅就有期徒刑核验 6–36 个月的范围。
- 未纳入：“战时”“军事征收”“军事征用”“拒绝”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第381条（构成要件）**：（战时拒绝军事征收 ∨ 战时拒绝军事征用） ∧ 情节严重 → 构成要件成立。
- **第381条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- `art381_elements_iff_existing_band` 将同一战时状态分别与两种拒绝行为合取，向既有模型传入两种拒绝行为的析取。战时和情节严重均成立时，一种拒绝被否定、另一种未定，本模型给出 `.undetermined`。两种拒绝均被否定时给出 `.negated`。既有模型在这两种情形下都给出 `none`。
- 择一 + 合取：任一种行为成立且情节严重 → 成立；两种行为均否定 → 否定；情节严重否定 → 否定；行为未定而情节严重成立 → 未定；一种行为成立而情节严重未定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“战时”**：起止与认定（与第451条“本章所称战时”的衔接）。
2. **“军事征收”“军事征用”**：两者区分与范围。
3. **“拒绝”**：行为形式。
4. **“情节严重”**：认定标准。

## 范围与验证

- 模型证明的是第381条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main` 的结果见对应提交的 CI。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
