## 农村土地的其他方式承包与过渡规则

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.RuralLandOtherAcquisition` · 命名空间 `CnLaw.Semantics.RuralLand.OtherAcquisition`。

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行）第二章第三节与第五章第 48 至 54、66、67 条。第 48 条为适用范围界定，只登记法源；第 49 至 54、66、67 条建模。原文取自仓库语料 `corpus/rural_land_contract_law.md`。模型位于 [`RuralLandOtherAcquisition.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/RuralLandOtherAcquisition.lean)。

| 条文 | 核验要点 | 代表定理 |
|---|---|---|
| 第 48 条 | 不宜采取家庭承包方式的荒山、荒沟、荒丘、荒滩等农村土地，通过招标、拍卖、公开协商等方式承包的，适用本章规定；属适用范围界定，不构造可判定谓词。 | 法源 `art48Text` |
| 第 49 条 | 以其他方式承包应当签订承包合同，承包方取得土地经营权；权利义务与承包期限由双方协商确定；招标、拍卖的承包费通过公开竞标、竞价确定，公开协商等方式的承包费由双方议定，两种承包费确定方式互斥且穷尽。 | `art49_fee_modes_partition`、`art49_bid_fee_by_competition`、`art49_consultation_fee_by_agreement`、`art49AcquiresRight_iff`、`art49_no_contract_no_acquisition`、`art49TermsByAgreement_iff` |
| 第 50 条 | 四荒可以直接承包，也可以将土地经营权折股分给本集体经济组织成员后再承包经营或者股份合作经营；承包四荒应遵守法律、行政法规，防止水土流失，保护生态环境，三项义务同时成立。 | `art50FormPermitted_iff`、`art50UsesShare_iff`、`art50EcologyObligations_iff`、`art50_erosion_control_required`、`art50_ecology_required` |
| 第 51 条 | 以其他方式承包农村土地，同等条件下本集体经济组织成员享有优先承包权；成员身份与同等条件同时成立时优先权成立。 | `art51MemberPriority_iff`、`art51_nonmember_no_priority`、`art51_unequal_conditions_no_priority`、`art51_member_equal_conditions_priority` |
| 第 52 条 | 发包给本集体经济组织以外的单位或者个人，须经成员会议三分之二以上成员或者村民代表会议三分之二以上村民代表同意并报乡（镇）人民政府批准；应审查承包方资信情况和经营能力后再签订承包合同。三分之二门槛用精确整数交叉比较，应到人数为零时不通过。 | `art52TwoThirds_iff`、`art52_two_thirds_exact_three`、`art52_two_thirds_three_one`、`art52_two_thirds_hundred_boundary`、`art52_two_thirds_zero_total`、`art52Consent_iff`、`art52OutsiderApproval_iff`、`art52_outsider_requires_consent`、`art52_outsider_requires_approval`、`art52OutsiderReview_iff`、`art52_outsider_requires_credit_review`、`art52_outsider_requires_capacity_review`、`art52OutsiderContracting_iff`、`art52_outsider_contracting_requires_credit`、`art52_insider_no_outside_procedure` |
| 第 53 条 | 通过招标、拍卖、公开协商等方式承包，经依法登记取得权属证书后，可以依法采取出租、入股、抵押或者其他方式流转土地经营权；登记、权属证书与依法流转三项同时成立。 | `art53ModePermitted_iff`、`art53RegistrationPrerequisite_iff`、`art53_transfer_requires_registration`、`art53_transfer_requires_certificate`、`art53_transfer_requires_lawfulness`、`art53TransferAvailable_iff` |
| 第 54 条 | 通过其他方式取得土地经营权的承包人死亡，应得承包收益依照继承法继承；承包期内其继承人可以继续承包。 | `art54IncomeInherited_iff`、`art54_no_death_no_inheritance`、`art54HeirContinue_iff`、`art54_heir_outside_term_no_continue`、`art54_heir_missing_no_continue`、`art54_heir_in_term_continues` |
| 第 66 条 | 本法实施前按国家有关农村土地承包规定承包的，包括承包期限长于本法规定的情形，实施后继续有效，不得重新承包土地；未颁发权属证书的应补发证书。承包期限较长不改变继续有效的结论。 | `art66ContinuesValid_iff`、`art66RecontractProhibited_iff`、`art66_recontract_after_prior_prohibited`、`art66SupplementCertificate_iff`、`art66_certificate_issued_no_supplement`、`art66_certificate_missing_supplement_required`、`art66TermLongerStillValid_iff`、`art66_longer_term_continues` |
| 第 67 条 | 实施前已预留机动地的，面积不得超过耕地总面积的百分之五，不足百分之五的不得再增加；实施前未留机动地的，实施后不得再留。以整数面积单位比较 100 × 机动地 ≤ 5 × 耕地总面积，给出百亩五亩恰好达标、六亩超限等边界。 | `art67WithinFivePercent_iff`、`art67BelowFivePercent_iff`、`art67_five_percent_boundary`、`art67_zero_total_not_within`、`art67_below_five_percent_example`、`art67_addition_at_cap_impossible`、`art67_addition_from_below_impossible`、`art67NoReserveAfter_iff`、`art67_no_reservation_after_absence` |

**实施口径与解释空白。** 规范空白（待补解释空白）为：第 49 条协商确定期限与权利义务僵局的处理、第 50 条折股程序与成员份额、第 52 条资信情况与经营能力审查标准、第 53 条登记类型与未登记流转的效力、第 54 条继承人继续承包的行权程序、第 66 条补发证书程序与第 67 条机动地面积计算基准。第 48 条适用范围界定、第 50 条股份合作的政策性安排均不作缺陷登记。全模块未登记立法技术瑕疵，未发现条文自相矛盾意义上的缺陷。

**核验底稿。** 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。结论以 `CnLaw.Semantics.RuralLand.OtherAcquisition` 命名空间下的定理为准。
