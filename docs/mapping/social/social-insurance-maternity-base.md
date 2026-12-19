---

## 《中华人民共和国社会保险法》生育津贴计发基数与新设单位上年度工资缺失

[《中华人民共和国社会保险法》](https://flk.npc.gov.cn/)（2018年12月29日修正施行；全国骨架 `law_id` `cn_06_020`，核对日期 2026-12-15，并经国家法律法规数据库官方现行文本复核第53、54、56、57条）。
模块 `CnLaw.Semantics.Social.SocialInsurance.MaternityBase`，定理前缀 `CnLaw.Semantics.SocialInsurance.MaternityBase`。关联[法学复核认领 #446](https://github.com/lean-cn-law/lean-cn-law/issues/446)。既有 `SocialInsuranceBaseBounds`、`Assessment` 等模块保留不动。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第53条 | 职工参加生育保险，由用人单位缴纳，职工不缴纳；义务主体由职工身份触发。 | `art53_iff` |
| 第54条 | 用人单位已缴生育保险费且以职工身份为前提的，其职工享受生育保险待遇；职工未就业配偶享受生育医疗费用待遇；基金支付同样以职工身份及单位缴费为前提，待遇包括医疗费用与生育津贴。 | `art54_iff`、`art54_fundPayment_iff`、`art54_employeeIdentityExamples` |
| 第56条第1款 | 按官方全文补齐三项情形：（一）女职工生育享受产假；（二）享受计划生育手术休假；（三）法律、法规规定的其他情形。任一项成立即符合情形要件，三项分别建模。 | `eligibleCircumstance_iff`、`art56EligibilityExamples` |
| 第56条第2款 | 职工身份、用人单位已缴且符合法定情形时享受生育津贴；严格按上年度职工月平均工资计发，上年度无数据时月计发基数缺失；本年度补位候选仅假定上年度无数据时可按本年度数据补位（该假设尚无依据，登记为反事实/草案对照），零工资数据不作为缺失；上年度数据存在时两读法均保留上年度基数。两候选以同一事实适用域（职工身份、单位缴费、情形要件与上年度无数据）为前提；同一缺口命题在严格路径与补位路径上仅于上年度无数据、本年度有数据时相反；两年均缺时两算法均保留缺口，候选结论一致。 | `maternityAllowance_gap_iff`、`maternityAllowance_fallback_gap_iff`、`bothYears_missing_agree`、`priorYear_preserved`、`maternityBaseExamples`、`maternityCandidates_unverified`、`maternityCandidates_disagree`、`maternityCandidates_agree_whenBothYearsMissing`、`art56_employeeIdentityExamples` |
| 第57条第1款 | 用人单位自成立之日起三十日内申请社会保险登记，经办机构自收到申请之日起十五日内审核发证；第30日与第15日含本数，次日起逾期，日期未知保留待定。 | `art57_lateApplication_iff`、`art57_noApplication_iff`、`registrationExamples`、`art57_reviewBreach_iff`、`art57_reviewExamples` |

合成回归固定其他事实，分别改变职工身份、三项第56条情形、上年度/本年度工资数据、单位缴费和零工资：三项情形任一单独成立均满足情形要件；新设单位上年度缺失但本年度有数据时，严格文义口径的基数缺口成立、本年度补位读法可得到基数；单位未缴费或情形不符时缺口不成立；职工身份否定或待定时，第54条职工待遇、基金支付以及第56条津贴资格、基数缺口与两项候选适用域相应否定或待定；上年度数据为 `some 0` 时基数保留零元而不视为缺失。两年工资均缺时两算法基数均缺失且缺口状态一致。登记期限回归验证第30日、第31日与经办审核第15日、第16日边界。

工资基数以整数“分”计，`Option Nat` 区分无数据与零工资；第56条第1款三项情形按官方文本建模，其中“法律、法规规定的其他情形”的开放外延由外部核定。未判断津贴发放月数、产假天数、医疗费用目录、本年度补位具体地方口径、第57条第2、3款变更注销及通报程序及其他条款。两项候选解释（严格上年度口径出现基数缺失、本年度工资补位）均登记为未核状态，不进入现行规则集，本年度补位假设按尚无依据的反事实/草案对照登记，未自行确定补位规则。新设单位无上年度工资时生育津贴计发基数缺失的线索（`ae8231661021`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。
