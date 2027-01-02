# 为违法犯罪分子通风报信：刑法第362条的四要件与罪名转致

[English](../../en/topics/criminal/criminal-tipping-off-offenders.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean) · [映射分片](../../mapping/criminal/criminal-tipping-off-offenders.md)

《刑法》第362条规定：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处卖淫、嫖娼活动时，为违法犯罪分子通风报信，情节严重的，依照本法第三百一十条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十二条。
- 与既有模块不重复。
- 未纳入：“旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员”“在公安机关查处卖淫、嫖娼活动时”“通风报信”“情节严重”的认定，第310条的构成要件与量刑。

## 模型核到的边界

- **第362条（为违法犯罪分子通风报信）**：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 在公安机关查处卖淫、嫖娼活动时 ∧ 为违法犯罪分子通风报信 ∧ 情节严重 → 依照第310条的规定定罪处罚。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 转致成立。

## 待法学复核的问题

1. **“单位的人员”**：所列行业的范围。
2. **“通风报信”**：行为形式。
3. **“情节严重”**：认定标准。
4. **与第310条窝藏、包庇罪的衔接**：留待法学复核。

## 范围与验证

- 模型证明的是第362条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
