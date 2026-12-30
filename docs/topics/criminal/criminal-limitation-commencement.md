# 追诉期限的起算与中断：刑法第89条的互斥规则

[English](../../en/topics/criminal/criminal-limitation-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean) · [映射分片](../../mapping/criminal/criminal-limitation-commencement.md)

《刑法》第89条规定：追诉期限从犯罪之日起计算；犯罪行为有连续或者继续状态的，从犯罪行为终了之日起计算。在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十九条。
- 与既有总则模块不重复。
- 未纳入：“连续或者继续状态”“犯罪行为终了之日”“追诉期限以内又犯罪”的认定，第87条追诉期限本身、第88条不受追诉期限限制的情形。

## 模型核到的边界

- **第89条第一款（起算规则）**：犯罪行为有连续或者继续状态 → 从犯罪行为终了之日起计算；无连续或者继续状态 → 从犯罪之日起计算；两规则互斥。
- **第89条第二款（重新起算）**：在追诉期限以内又犯罪 → 前罪追诉的期限从犯后罪之日起计算；否则不从犯后罪之日起重新起算；两情形互斥。

## 算例与边界

- 起算规则：有连续或者继续状态成立 → 从终了之日起算成立、从犯罪之日起算否定；否定 → 反之；未定 → 两规则均未定。
- 重新起算：在追诉期限以内又犯罪成立 → 从犯后罪之日起算成立、不重新起算否定；否定 → 反之；未定 → 均未定。

## 待法学复核的问题

1. **“连续或者继续状态”**：认定标准。
2. **“犯罪行为终了之日”**：认定标准。
3. **“追诉期限以内又犯罪”**：与第87、88条的衔接。

## 范围与验证

- 模型证明的是第89条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
