## 土地经营权的设立、流转、合同、登记与融资担保

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.RuralLandManagementRight` · 命名空间 `CnLaw.Semantics.RuralLand.ManagementRight`。

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行）第二章第五节第 36 至 47 条（第 42、46 条已由 [`TransferRemedies.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/TransferRemedies.lean) 建模，本模块不重复）。原文取自仓库语料 `corpus/rural_land_contract_law.md`。模型位于 [`RuralLandManagementRight.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/RuralLandManagementRight.lean)。

| 条文 | 核验要点 | 代表定理 |
|---|---|---|
| 第 36 条 | 承包方可以自主决定依法以出租（转包）、入股或者其他方式向他人流转土地经营权，并向发包方备案；自主决定、依法、流转方式三项构成流转权限，备案义务独立判断，未备案不回溯否定流转权限。 | `art36TransferPermitted_iff`、`art36_transfer_without_autonomy`、`art36_transfer_requires_permitted_mode`、`art36FilingMet_iff`、`art36_filing_required`、`art36_filing_separate_from_permission` |
| 第 37 条 | 土地经营权人在合同约定期限内占有农村土地、自主开展农业生产经营并取得收益；约定期限、占有、自主经营、取得收益四项同时成立时权利成立。 | `art37Rights_iff`、`art37_rights_require_term`、`art37_no_income_no_right` |
| 第 38 条 | 流转五项原则：依法、自愿、有偿且不得强迫或阻碍；不得改变土地所有权性质和农业用途、不得破坏农业综合生产能力和农业生态环境；流转期限不得超过承包期剩余期限（按年数比较，恰好等于剩余期限为不超过）；受让方须有农业经营能力或者资质（二者为或）；同等条件下本集体经济组织成员享有优先权。 | `art38p1_iff`、`art38p1_forced_prohibited`、`art38p2_iff`、`art38p2_agri_use_change_not_allowed`、`art38TermWithin_iff`、`art38_term_at_boundary`、`art38_term_exceeds`、`art38p4_iff`、`art38p4_ability_only`、`art38p5_iff`、`art38p5_member_without_equal_conditions` |
| 第 39 条 | 流转价款由当事人双方协商确定；流转收益归承包方所有，任何组织和个人不得擅自截留、扣缴。 | `art39PriceAgreed_iff`、`art39Proceeds_iff`、`art39_interception_prohibited` |
| 第 40 条 | 流转应签订书面流转合同，一般包括八项条款（姓名住所、土地名称坐落面积质量等级、期限和起止日期、用途、权利义务、价款及支付方式、征收征用占用补偿费归属、违约责任）；承包方将土地交由他人代耕不超过一年的，可以不签订书面合同，其余流转仍须书面合同。 | `transferClauses_length`、`transferClauses_nodup`、`transferClausesSatisfied_iff`、`transferClausesSatisfied_missing`、`writtenTransferFormOk_iff`、`written_form_ok`、`oral_form_not_written`、`art40WritingRequired_iff`、`art40_proxy_one_year_exempt`、`art40_proxy_two_years_required`、`art40_non_proxy_always_required` |
| 第 41 条 | 流转期限五年以上的，当事人可以申请土地经营权登记；未经登记不得对抗善意第三人；已登记可对抗，未登记且第三人善意的不得对抗。 | `art41RegistrationAvailable_iff`、`art41_four_years_no_registration_application`、`art41_five_years_eligible`、`art41Opposable_iff`、`art41_unregistered_good_faith_not_opposable` |
| 第 43 条 | 经受让方投资改良土壤、建设农业生产附属、配套设施须经承包方同意并依法进行；按照合同约定对其投资部分获得合理补偿。 | `art43InvestmentPermitted_iff`、`art43Compensation_iff`、`art43_investment_compensable`、`art43_no_contract_no_compensation` |
| 第 44 条 | 承包方流转土地经营权的，其与发包方的承包关系不变；流转不改变承包关系。 | `art44RelationUnchanged_iff` |
| 第 45 条 | 县级以上地方人民政府应当建立工商企业等社会资本通过流转取得土地经营权的资格审查、项目审核和风险防范制度；本集体经济组织可以收取适量管理费用；具体办法由国务院农业农村、林业和草原主管部门规定。 | `art45SystemEstablished_iff`、`art45_review_incomplete`、`art45ManagementFee_iff`、`art45_fee_without_acquisition_not_permitted` |
| 第 47 条 | 承包方可以用承包地的土地经营权向金融机构融资担保，并向发包方备案；受让方通过流转取得的土地经营权，经承包方书面同意并向发包方备案，可以向金融机构融资担保；担保物权自融资担保合同生效时设立，可申请登记，未登记不得对抗善意第三人；实现担保物权时担保物权人有权就土地经营权优先受偿；具体办法由国务院有关部门规定。 | `art47ContractorFinancing_iff`、`art47_contractor_financing_requires_filing`、`art47TransfereeFinancing_iff`、`art47_transferee_financing_requires_written_consent`、`art47_contractor_vs_transferee_consent`、`art47SecurityEstablished_iff`、`art47Opposable_iff`、`art47_registered_opposable`、`art47_unregistered_good_faith_not_opposable`、`art47PriorityPayment_iff`、`art47_priority_on_realization` |

**实施口径与解释空白。** 第 45 条第三款、第 47 条第四款的授权国务院部门规定具体办法属 delegation 与混合授权，本模块只建模主规则的可判定要件，具体办法不建模。待填补的规范空白（待补解释空白）为：第 38 条第（四）项"农业经营能力或者资质"的认定标准、第（五）项"同等条件"的比较项目与优先权行使程序、第 39 条价款协商僵局的处理、第 43 条"合理补偿"的计算标准、第 45 条"适量管理费用"的量化标准；第 40 条第二款"一般包括"的八项属示范性条款，缺项不直接判为合同无效。本模块以外部核定的事实状态输入，不据此登记立法技术瑕疵。全模块未登记立法技术瑕疵。

**核验底稿。** 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。结论以 `CnLaw.Semantics.RuralLand.ManagementRight` 命名空间下的定理为准。
