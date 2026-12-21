## 证券公司何时可以开展融资融券业务

模块 `CnLaw.Semantics.Economic.SecuritiesCompany.MarginBusiness`，命名空间 `CnLaw.Semantics.SecuritiesCompany.MarginBusiness`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`）于 2019-12-28 修订公布，2020-03-01 施行。2026-12-19 核对[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)所列现行版本，表中引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

持证证券公司增办融资融券，其他业务已获核准能否代替本项核准？若增办构成业务范围变更，须核实该项变更。以下跨条推导仅适用于同一核准事实同时涵盖变更和增办业务的情形。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 122 | 变更业务范围、变更主要股东、变更实际控制人及合并、分立、停业、解散、破产共八类事项逐项核对。已经获准的事项仍属须核准事项。 | `firm_change_review` |
| 122（衔接第120条第1款第5项） | 公司已持证时，本项核准为是、否、未明，准入依次为是、否、待核，核准欠缺的结论相反或同为待核。任一条件明确不满足即不准入。其余七项核准不能替代本项。 | `margin_expansion_gap`、`margin_expansion_access` |
| 128(1) | 内控制度健全，隔离措施须对公司与客户之间、不同客户之间的冲突均有效。同一措施可覆盖两类冲突。若制度健全且第一类隔离有效，第二类效果未明则待核，明确无效则不满足。 | `firm_conflict_controls`、`margin_controls_pending` |

[证券公司业务专题](../civil-commercial/securities-company-controls.md)提供第118、119、120、123条判断。设立获批且第15日申请，未领证即实际经营仍命中无证禁令。股东兼客户获得依规融资融券，例外仅及该笔融资，另行担保仍受禁。准入成立也可能未满足隔离要求。第128条第2款的混合操作另查。

证券公司身份不符或未明时，本表判断待核。事实证据冲突未解时填未定。模型不推断核准文书份数、开户许可或实际上从未发生冲突。
