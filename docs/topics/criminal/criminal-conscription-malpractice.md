# 接送不合格兵员罪：刑法第374条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-conscription-malpractice.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ConscriptionMalpracticeCrime.lean) · [映射分片](../../mapping/criminal/criminal-conscription-malpractice.md)

《刑法》第374条规定：在征兵工作中徇私舞弊，接送不合格兵员，情节严重的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“征兵工作”“徇私舞弊”“不合格兵员”“情节严重”“特别严重后果”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第374条（构成要件）**：在征兵工作中徇私舞弊 ∧ 接送不合格兵员 ∧ 情节严重 → 构成要件成立。
- **第374条（两档法定刑）**：构成要件成立且未造成特别严重后果 → 基本档；构成要件成立且造成特别严重后果 → 加重档；两档互斥。
- **第374条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；没有否定且至少一项未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且特别严重后果未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“征兵工作中徇私舞弊”**：行为形式与范围。
2. **“接送不合格兵员”**：行为方式（接收、输送等）。
3. **“情节严重”“特别严重后果”**：认定标准。
4. **与滥用职权罪等的关系**：竞合或法条竞合留待法学复核。

## 范围与验证

- 模型证明的是第374条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConscriptionMalpracticeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main` 的结果见对应提交的 CI。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConscriptionMalpracticeCrime.lean --check-downstream`：生成 51 个候选，本地按默认上限选取 24 个，全部有效且均被拦截。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
