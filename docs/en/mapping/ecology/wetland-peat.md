---

## Wetland Protection Law · Peat extraction and drainage

The [PRC Wetland Protection Law](https://www.mee.gov.cn/ywgz/fgbz/fl/202112/t20211227_965347.shtml) was adopted on 2021-12-24 and took effect on 2022-06-01 under Article 65 (`cn_07_020`).
The [Lean module](../../../../CnLaw/Semantics/Ecology/WetlandProtection/Peat.lean) is `CnLaw.Semantics.Ecology.WetlandProtection.Peat`. The theorem namespace is `CnLaw.Semantics.WetlandProtection.Peat`.

Suppose someone extracts peat and drains stored water at the same site. Does a confirmed need for disaster prevention or mitigation excuse both acts? The model reads the repeated prohibition after the punctuation break in Article 35(3) as limiting this exception to drainage.

| Provision | Test | Public theorems |
| --- | --- | --- |
| Art. 63(ii) | The site must be a marsh wetland with peat development. Designation as an important wetland is a separate question. | `site_iff` |
| Art. 35(3) | Check peat extraction, unauthorized groundwater extraction and outward discharge of stored water separately. Only the last depends on the disaster exception. | `breaches_iff`, `exception_scope` |
| Art. 57(1) | For peat extraction, use CNY 2,000 to 10,000 per cubic metre. Scaling both parts of a positive fraction by the same positive integer preserves the result. Missing volume or a zero numerator or denominator leaves the amount unresolved while preserving the violation assessment. | `extraction_iff`, `scaled_volume_iff`, `volume_unresolved`, `third_cube`, `sub_fen` |
| Art. 57(2) | Unlawful drainage of stored water under Article 35(3) carries an ordinary range of CNY 10,000 to 100,000 or, in serious cases, CNY 100,000 to 1 million. Check the trigger, seriousness and amount separately. | `drainage_iff`, `settled_bands_iff`, `both_bands_iff`, `unresolved_agreement`, `pending_severity`, `pending_exception` |

**Two synthetic cases**

- At one third of a cubic metre, 66,667 through 333,333 fen fit the range. Both 66,666 and 333,334 fail. The calculation cross-multiplies in whole fen without rounding the volume. For a positive volume below one millionth of a cubic metre, the maximum falls below one fen. No whole-fen amount then fits. Actual measurement, rounding and discretion require review. This arithmetic limit does not establish a legislative defect.
- Given unlawful drainage and unresolved seriousness, CNY 100,000 fits both bands. One fen either side requires a finding on seriousness. If the disaster exception is also unresolved, both the trigger and the CNY 100,000 proposal remain open. Compatibility alone cannot establish seriousness or determine the actual fine.

**Sources and scope**　Article 731(2) of the [Ecological and Environmental Code](https://www.mee.gov.cn/ywgz/fgbz/fl/202603/t20260313_1146496.shtml) repeats the prohibition from 2026-08-15 (Art. 1242). The national extraction groups three acts with one exception. Its scope still needs independent review. Registration here covers only the Wetland Protection Law. Independent Norm comparison remains pending. Article 57 names different authorities in its two paragraphs. Jurisdiction, orders to stop, restoration or other remedies, and confiscation of unlawful proceeds are outside scope. Determine whether the same act is involved before applying [Article 29 of the Administrative Penalty Law](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html). The model does not add fines.
