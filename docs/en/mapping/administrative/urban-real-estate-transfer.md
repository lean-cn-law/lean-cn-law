---

## Urban Real Estate Administration Law · Transfers, allocated land and presales

The [PRC Urban Real Estate Administration Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html) (`cn_04_021`) was amended for the third time on 2019-08-26, [effective 2020-01-01](https://fgs.moa.gov.cn/flfg/201908/t20190828_6323306.htm).
The [Lean module](../../../../CnLaw/Semantics/Administrative/UrbanRealEstate/Transfer.lean) declares theorems under `CnLaw.Semantics.UrbanRealEstate`. Transfers involving granted rights, transfers involving allocated rights and presales each take their own evidence. Unverified facts remain undetermined.

| Provision | Conditions and boundaries | Theorems |
|---|---|---|
| Art. 39(1) | Full payment of the grant fee under the contract, the land use certificate and contractual investment obligations all matter. Housing construction requires a development investment test. Tract development requires readiness for industrial or other construction use. A tract-only project needs no housing investment data. | `development_iff`, `tract_only` |
| Arts. 38(i), 39(2), 66 | For a granted right, failure of any applicable Art. 39 condition triggers this transfer prohibition. Art. 66 requires an actual transfer of land use rights and refers only to Art. 39(1). | `barred_iff`, `sanction_iff`, `title_only` |
| Art. 40 | Transfer involving allocated land requires submission for approval. On approval without a waiver, the transferee completes grant formalities and pays the fee. With a competent government waiver, the transferor remits the land proceeds to the state or handles them as otherwise prescribed. Neither follow-up duty is presumed while the waiver remains unresolved. | `allocation_iff`, `no_double_path` |
| Art. 45(1) | Investment for the housing offered for presale is tested separately. Check the fee, land certificate, planning permit, construction schedule, completion and delivery date, presale registration and presale permit. | `presale_iff` |
| Arts. 39(1)(ii), 45(1)(iii) | For each positive total in fen, compare four times the investment against the total. If either amount is missing or the total is zero, the ratio is undetermined. | `quarter_iff`, `missing_basis`, `extra_fen`, `independent_bases` |

**Synthetic cases**　With 80,000 fen invested out of 320,000 and all other Art. 39(1) conditions met, a completed house lacking an ownership certificate triggers Art. 38(i). Even following a transfer of land use rights, that omission alone does not satisfy Art. 66. If completion is instead unknown, the prohibition under this item is unresolved.

For a presale with a total of 10,000 fen and all other conditions met, 2,499 fails while 2,500 and 2,501 pass. Missing permission defeats an otherwise qualifying presale even at the exact threshold. For two separate accounts each showing 2,500 fen invested, a development total of 10,000 passes while a presale total of 10,001 leaves the investment one fen short. The scope of each account requires independent evidence.

**Scope**　A certificate and the underlying right are separate questions, as are registration and permission. Omitted formalities do not establish a waiver. Other Art. 38 prohibitions, contract validity, actual registration, penalty discretion, filing of presale contracts and use of proceeds remain outside scope. See also the [urban presale rules](https://www.mohurd.gov.cn/gongkai/zhengce/gzk/art/2022/art_17337_763945.html) on applications and supporting documents. Articles 5(ii) and 7 also require a construction permit, which needs a separate check. [Administrative audit lead 66](../../../../reports/national_300_semantic_audit/04_administrative.md#L824) concerns mortgages and remains separate.
