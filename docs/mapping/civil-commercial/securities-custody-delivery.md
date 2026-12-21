## 证券存管、登记与交收财产保护

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery`，命名空间 `CnLaw.Semantics.SecuritiesSettlement.CustodyAndDelivery`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`）2019-12-28 修订公布，2020-03-01 施行。[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?body=&navbarId=3&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)列为现行有效。2026-12-19 检索未见 2026-08-28 后通过的修改或废止决定。[2026-11-06 修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。市场监管总局所载下列引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

| 条.款 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 150.1 | 在证券交易所或经国务院批准的其他全国性证券交易场所交易，任一路径成立就须全部存管于证券登记结算机构。只否定前一路径、后者待核时，义务未定。交易已核时，全部存管情况待核则缺口待核，确认未全部存管才判定有缺口。 | `securities_custody_status`、`custody_routes_iff`、`custody_unverified_route` |
| 151.2 | 机构确认持有事实和提供登记资料，分别核查行为及其依据。两项都做了，只有确认依据登记结算结果，仍只有确认一项符合要求。主体未核定时两项均未定。确认符合要求、资料已提供但提供依据待核时，只有提供项待核。 | `holder_record_status`、`holder_record_checks`、`holder_record_scope` |
| 155.1 | 风险基金须存入指定银行的专门账户并实行专项管理。仅有专户不能补足银行未指定这一缺项。已存入指定银行专户时，即使未落实专项管理，存放仍符合要求。 | `settlement_fund_status`、`settlement_fund_controls` |
| 155.2 | 机构以基金赔偿后须向有关责任人追偿，即使存款银行未指定。赔偿已证、追偿待核时，义务成立，是否缺少追偿未定。否认赔偿却确认在该次赔偿后追偿，两项均退回核对。未赔偿也未追偿时，追偿义务未触发。 | `settlement_recourse_gap`、`settlement_recourse_conflict`、`settlement_recourse_after_payment`、`settlement_recourse_status` |
| 157.1–2 | 委托证券公司交易须经证券公司向登记结算机构申请开户。国家另规例外只排除通常证件要求。无证明本人公民、法人或合伙企业相应身份的合法证件时，例外待核则缺证结论也待核。未委托交易时，本款的申请路径要求不适用。无例外时，持有合法证件意味着已满足通常要求，该要求仍适用。 | `broker_application_gap`、`securities_document_gap`、`securities_exception_scope`、`securities_pending_exception`、`broker_application_status`、`securities_document_status` |
| 158.2 | 机构提供净额结算时，须要求参与人按货银对付原则足额交付证券和资金，并提供交收担保。其余要求齐备时，担保要求未查清与确认未提出的结果分别为未定和缺项。未提供净额结算时，本款义务未触发。 | `net_settlement_omission`、`net_settlement_guarantee`、`net_settlement_status` |
| 159.1 | 按业务规则收取的结算资金和证券不得被强制执行。另查清算交收专户和拟议用途。未入专户且拟用于未成交交易时，两项均有问题，禁令仍成立。收款已证不能替代收券证据。只收资金或只收证券时，仍须对所收财产分别检查专户和用途。机构身份未核定时，即使已按规则收取财产，执行禁令仍待核。 | `settlement_execution_by_asset`、`settlement_execution_bar`、`settlement_asset_limits`、`settlement_misplaced_assets`、`settlement_assets_separate`、`settlement_account_by_asset`、`settlement_use_by_asset` |

逐笔核查，机构指证券登记结算机构。有主体输入时，主体不符或身份未核定，相关判断均未定。证据相互抵触的事实记为未定，其他已知事实仍可能独立决定组合条件。场所批准、证件效力、另规适用及业务规则符合性均须外部核实。

第157条只核申请路径和通常证件要求，实际开户和另规要求另查。第158条只核机构向参与人提出的要求，参与人实际履行及违约处置另查。第159条限按业务规则用于已成交证券交易的清算交收。本条保护依据未成立，不能推导允许执行。以上证明限所列款句，未认定立法缺陷。
