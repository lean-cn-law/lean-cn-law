---

## 国籍法 · 出生取得、入籍与恢复

[《中华人民共和国国籍法》](https://xzfy.moj.gov.cn/c/2021-01-06/487584.shtml)
（`cn_02_005`，1980-09-10 通过、公布，依第18条自公布之日起施行）。
新模块 [Acquisition.lean](../../../CnLaw/Semantics/Constitutional/Nationality/Acquisition.lean)
使用 `CnLaw.Semantics.Nationality.Acquisition`。
每次只查同一自然人、同一时点。事实有成立、否定、未定三值；未定不作否定。
第9–12、14条退籍与禁限见既有 `PublicOffice.Eligibility` 内 `Nationality` 命名空间，本专题不重复。

| 条款 | 判断与边界 | 定理 |
|---|---|---|
| 第4条 | 父母双方或一方为中国公民，且本人出生在中国，依本条具有中国国籍。 | `art4_iff` |
| 第5条 | 出生在外国且父母双方或一方为中国公民时依本条具有中国国籍；除外须“定居在外国”与“出生时即具有外国国籍”同时成立，缺一不可。出生在中国时本条路径不成立，第4条仍可独立成立。 | `art5_exclusion_iff`、`art5_iff`、`art5_settled_alone_not_exclusion`、`art5_foreign_alone_not_exclusion`、`place_of_birth_separates`、`art5_exclusion_blocks_abroad` |
| 第6条 | 父母无国籍或国籍不明、定居在中国，本人出生在中国，依本条具有中国国籍。 | `art6_iff` |
| 第7条 | 外国人或无国籍人愿意遵守宪法法律，并具备近亲属、定居中国或其他正当理由之一，可以经申请批准加入。三项条件择一，不能互相吸收。 | `naturalization_eligible_iff`、`naturalization_relative_route` |
| 第8条 | 获得批准即取得中国国籍；被批准加入的，不得再保留外国国籍。未批准则两者均不依本条成立。第3条不承认双重国籍作体系支持。 | `art8_effects`、`art8_approval_boundary` |
| 第13条 | 曾有中国国籍的外国人具有正当理由，可以申请恢复；被批准恢复的，不得再保留外国国籍。资格与批准分开。 | `restoration_eligible_iff`、`art13_effects` |

合成例：除外两项齐备时，纵出生在外国且父母为中国公民，亦不依第5条取得（`art5_exclusion_blocks_abroad`）。仅近亲属一项成立且守法意愿、外国人资格成立时具备第7条资格；批准未定时第8条效果待定（`naturalization_relative_route`）。

**复核边界**　“定居在外国”“出生时即具有外国国籍”“近亲属”“其他正当理由”“曾有过中国国籍”及公安部审批结果均须外部事实或决定。模型不裁定外国法如何赋予外国籍，也不预断未交出外国证件是否构成“保留”。第3条在本专题仅作第8、13条的体系支持，不单独导出禁止双重国籍的执行程序。第3–8、13条已与[司法部公开文本](https://xzfy.moj.gov.cn/c/2021-01-06/487584.shtml)逐字核对。第7条第（三）项官方文本作“其他正当理由”；镜像 `lexifina/china-law@8cfb75cf` 及本仓库 `CnLawNational` 语料该字作“其它”，本专题引文从官方文本，不改生成语料。待独立法学复核。
