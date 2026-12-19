---

## Circular Economy Promotion Law · Sale of repaired, remanufactured and refurbished goods

The [PRC Circular Economy Promotion Law](https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml) (`cn_07_015`) took effect on 2009-01-01. This topic uses the [amendment effective on 2018-10-26](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm). The [resale module](../../../../CnLaw/Semantics/Ecology/CircularEconomy/Resale.lean) uses the theorem prefix `CnLaw.Semantics.CircularEconomy.Resale`.

A recovered appliance sold for reuse after repair meets the reuse standard but carries a label in an inconspicuous location. This breaches the placement duty in Article 39. Article 56 asks whether the requisite label is missing. If the legal effect of its placement is unresolved, the ground for a correction order remains open. If the label still counts, this ground fails. If the placement renders it equivalent to no label, the ground holds. Only the Article 56 result changes across these three inputs.

| Provision | Check | Public theorems |
|---|---|---|
| Art. 39(1) | For recovered electrical or electronic products sold after repair, check the reuse standard and conspicuous reuse label separately. | `repaired_violations` |
| Art. 40(2) | Either remanufactured or refurbished goods sold must meet national quality requirements and bear conspicuous labels. The examples in paragraph 1 do not limit the model. | `reworked_violations` |
| Art. 56(i)–(ii) | Check the corresponding missing label for each category. Either listed sale triggers an order by the local government’s market regulator to correct within a time limit. Item (i) does not add a repair requirement for reused electrical or electronic products. | `missing_iff`, `order_iff`, `placement_boundary`, `quality_contrast` |
| Art. 56 opening | Failure to correct by the deadline triggers the ground for business licence revocation. Loss caused by the violation triggers liability for compensation. Neither requires a fine. | `further_iff`, `independent_consequences` |
| Art. 56 opening | The fine is optional. The ordinary range is CNY 5,000 to 50,000 inclusive. | `fine_iff`, `pending_fine`, `fine_edges`, `fixed_fine_agreement` |

**Synthetic cases**　Selling a refurbished product that meets the quality standard but has no label still triggers Article 56. A quality failure alone with a proper conspicuous label breaches Article 40 but does not establish this Article 56 ground. For an unlabelled remanufactured product sold, 0 (omission), 500000, 500001, 4999999 and 5000000 fen pass, while 499999 and 5000001 fall outside the range. If failure to correct by the deadline is unknown but causation of loss is established, revocation remains unresolved and the compensation ground holds.

**Existing proof**　The [existing fine module](../../../../CnLaw/Semantics/Administrative/FixedFines/Ecology.lean) receives three Boolean inputs indicating whether sale and each category-specific absence have been established. Both models agree on affirmative outcomes at every proposed amount in fen. Where the old interface returns false, the new model can distinguish unknown from negated facts. Existing theorems have no duplicate registrations here.

**Review limits**　[Article 12(3) of the waste electrical and electronic product regulation](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_843b340e80dc494c9c54bd81e8c9683a.html) and [Article 11 of the measures on trade in used electrical and electronic products](https://www.mofcom.gov.cn/zcfb/gnmygl/art/2013/art_3e4ffd04643f4d518c5e0b09b7c9e988.html) address second-hand labelling. Whether a second-hand label alone suffices for reuse and the effect of poor placement require individual review. Sale, product category, applicable standards and test results, label content and location, deadline and causation require external findings. The ordinary consequences assessed here leave cumulative sanctions, relief and enforcement procedures open. No new defect is asserted. The [Article 54 lead](../../../../reports/national_300_semantic_audit/07_ecological_environment.md#L127) remains separate.
