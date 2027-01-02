## Guiding Case 23. When does the receipt total determine the tenfold award?

Module `CnLaw.Examples.GuidingCases.FoodPrice`, namespace `CnLaw.Examples.GuidingCases.FoodPrice`.

### Replaying the CNY 5,586 award

In [SPC Guiding Case 23](https://www.court.gov.cn/shenpan/xiangqing/13326.html), Sun Yinshan bought 15 packs of sausage on 1 May 2012. The 14 expired packs cost CNY 558.60 altogether. The Jiangning District People’s Court in Nanjing found that the seller knew and granted the sole claim for ten times the price under Article 96(2) of the [2009 Food Safety Law](https://sczxs.mofcom.gov.cn/article/ddfg/ag/200903/20090306102397.shtml). Neither party appealed the judgment of 10 September 2012. Reusing the raw multiplier yields CNY 5,586. Including the other pack at any positive price would overstate the award by ten times that price.

### A separate comparison under current rules

Assume a new ordinary food case under Article 148(2) of the [Food Safety Law](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=104105) (2025 amendment effective 1 December 2025) and Articles 1 and 12 of [SPC Interpretation No. 9 of 2024](https://www.court.gov.cn/fabu/xiangqing/440841.html). Article 19 specifies commencement on 22 August 2024 and the rules for final judgments and retrials. The comparison leaves the historical judgment intact. Assume household use, seller knowledge and no harmless labeling exception. The court supplies the reasonable quantity.

| Evidence of buyer knowledge and additional facts | Existing model |
| --- | --- |
| No evidence of prior knowledge after review | CNY 558.60 paid, CNY 5,586 additional compensation |
| Evidence still unresolved | Pending |
| Knowledge proved, quantity unresolved or set at zero | Pending or zero eligible quantity respectively. Neither automatically produces CNY 1,000 |
| Knowledge proved, all 14 packs included, uniform price unknown | The [pricing model](../../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/FoodPurchaseBasis.lean) remains pending. Once all packs count, the receipt total suffices arithmetically |
| Knowledge proved, CNY 39.90 per pack independently verified | For caps of 2, 3, 13 and 14 packs the additional awards are CNY 1,000, 1,197, 5,187 and 5,586 respectively |

### Which item prices can affect the award?

Assume a positive integer price in fen per item. The affected goods comprise `n` items costing `T` fen in total, with `k` counted. For `0 < k < n ≤ T`, every integer subtotal from `k` to `T − (n − k)` fen is attainable. If 13 of 14 packs count, an excluded pack costing CNY 39.90 or 39.91 gives an additional award of CNY 5,187.00 or 5,186.90. Exact divisibility cannot establish uniform prices.

With feasible prices and a positive quantity counted, the award is unique exactly when at least one of three conditions holds. All items count, every item necessarily costs one fen, or the largest possible subtotal is at most CNY 100. In the last case the CNY 1,000 floor fixes the award. The exercise tests what the receipt reveals. Selection of items, free goods, discounts and allocations need separate review.

| Check | Proof |
| --- | --- |
| Original judgment and one extra pack | `judgment23`, `extra_pack` |
| Knowledge, pending evidence, zero quantity and verified uniform prices | `ordinary_and_pending`, `missing_unit`, `uniform_award_iff`, `uniform_price` |
| Feasible prices, every attainable fen and the exact uniqueness criterion | `prices_iff`, `possible_iff`, `fixed_award_iff` |
| All or part of the purchase and a one-fen change at the floor | `full_vs_partial`, `floor_one_fen` |
