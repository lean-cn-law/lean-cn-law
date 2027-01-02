## 农村土地承包争议解决与法律责任

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.RuralLandDisputeLiability` · 命名空间 `CnLaw.Semantics.RuralLand.DisputeLiability`。

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行）第四章与第五章第 55 至 65、68 至 70 条（第 64 条已由 [`TransferRemedies.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/TransferRemedies.lean) 建模，本模块不重复）。第 56 至 61 条与第 63 条第二款建模；第 55 条争议解决途径与第 70 条施行日期属宣示性规定，第 62、65 条属刑事责任、行政处分等外部法域责任条款，第 68、69 条属授权立法条款，第 63 条第一款行政处罚属外部行政处罚，均只登记法源。原文取自仓库语料 `corpus/rural_land_contract_law.md`。模型位于 [`RuralLandDisputeLiability.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/RuralLandDisputeLiability.lean)。

| 条文 | 核验要点 | 代表定理 |
|---|---|---|
| 第 55 条 | 土地承包经营纠纷可以先协商、可以请求村民委员会或乡（镇）人民政府等调解；不愿协商、调解或者协商、调解不成的，可以申请农村土地承包仲裁机构仲裁，也可以直接向人民法院起诉；属救济途径宣示，不构造可判定谓词。 | 法源 `art55p1Text`、`art55p2Text` |
| 第 56 条 | 任何组织和个人侵害土地承包经营权、土地经营权的，应当承担民事责任；土地承包经营权与土地经营权均在保护范围，侵害主体与侵害事实同时成立时民事责任成立。 | `art56RightProtected_all`、`art56CivilLiability_iff`、`art56_no_infringement_no_liability` |
| 第 57 条 | 发包方有八类行为之一的，承担停止侵害、排除妨碍、消除危险、返还财产、恢复原状、赔偿损失等民事责任；八类行为清单与六项民事责任形式按原文列举，第八类为兜底；发包方与行为要件同时成立时责任成立。 | `art57ViolationList_length`、`art57ViolationList_nodup`、`art57ViolationListed_iff`、`art57Remedies_length`、`art57Remedies_nodup`、`art57RemedyAvailable_iff`、`art57Liability_iff`、`art57_no_violation_no_liability` |
| 第 58 条 | 承包合同中违背承包方意愿或者违反法律、行政法规有关不得收回、调整承包地等强制性规定的约定无效；两项要件为或关系，任一项成立即无效，均不成立才不落入无效。 | `art58ClauseInvalid_iff`、`art58_against_will_invalid`、`art58_mandatory_violation_invalid`、`art58_neither_invalid` |
| 第 59 条 | 当事人一方不履行合同义务或者履行义务不符合约定的，应当依法承担违约责任；两项要件为或关系。两项事实输入均为正向的违约事实（是否不履行、是否不符合约定），适当履行时两项均被否定，不承担违约责任。 | `art59Breach_iff`、`art59_nonperformance_breach`、`art59_nonconforming_breach`、`art59_full_performance_no_breach` |
| 第 60 条 | 任何组织和个人强迫进行土地承包经营权互换、转让或者土地经营权流转的，该互换、转让或者流转无效；三类行为均在无效范围，强迫主体与强迫事实同时成立时无效成立。 | `art60ActCovered_all`、`art60ForcedInvalid_iff`、`art60_no_force_no_invalidity`、`art60_forced_exchange_invalid` |
| 第 61 条 | 任何组织和个人擅自截留、扣缴土地承包经营权互换、转让或者土地经营权流转收益的，应当退还；主体、擅自与截留扣缴三项同时成立时退还义务成立，非擅自的截留扣缴不落入本条。 | `art61ProceedsCovered_all`、`art61ReturnDue_iff`、`art61_no_interception_no_return`、`art61_unauthorized_required` |
| 第 62 条 | 违反土地管理法规非法征收、征用、占用土地或者贪污、挪用补偿费用，构成犯罪的依法追究刑事责任，造成他人损害的承担损害赔偿等责任；属刑事责任等外部法域条款，不构造可判定谓词。 | 法源 `art62Text` |
| 第 63 条 | 第一款：违法将承包地用于非农建设的，由县级以上地方人民政府有关主管部门依法处罚，属外部行政处罚，不构造谓词。第二款：承包方给承包地造成永久性损害的，发包方有权制止并有权要求赔偿损失；制止权以本发包方资格与永久性损害为要件，赔偿请求权另须由此造成损失，非发包方第三人不享有该两项权利。 | `art63p1Text`、`art63p2StopRight_iff`、`art63p2CompensationRight_iff`、`art63p2_no_damage_no_remedy`、`art63p2_non_awardee_no_remedy`、`art63p2_permanent_damage_remedies`、`art63p2_damage_without_loss_stop_only` |
| 第 65 条 | 国家机关及其工作人员利用职权干涉承包经营、变更解除承包合同、干涉生产经营自主权、强迫或阻碍互换转让流转等，造成损失的承担损害赔偿等责任，情节严重的给予处分，构成犯罪的追究刑事责任；属刑事责任、处分等外部法域条款，不构造可判定谓词。 | 法源 `art65Text` |
| 第 68 条 | 各省、自治区、直辖市人民代表大会常务委员会可以根据本法并结合本行政区域实际情况制定实施办法；属授权立法条款，不构造可判定谓词。 | 法源 `art68Text` |
| 第 69 条 | 确认农村集体经济组织成员身份的原则、程序等由法律、法规规定；属授权立法条款，不构造可判定谓词。 | 法源 `art69Text` |
| 第 70 条 | 本法自 2003 年 3 月 1 日起施行；属施行日期条，不构造可判定谓词。 | 法源 `art70Text` |

**实施口径与解释空白。** 第 59 条两项事实输入均按正向违约事实理解：是否不履行合同义务、履行义务是否不符合约定；适当履行时两项均被否定。第 63 条第二款区分发包方资格、永久性损害与由此造成的损失：制止权以发包方资格与永久性损害为要件，损害赔偿请求权另须损失存在；非发包方第三人或者未造成永久性损害的，两项权利均不成立。规范空白（待补解释空白）为：第 56 条民事责任归责原则与损失计算、第 57 条兜底责任范围与各项责任能否并用、第 58 条违背意愿与强制性规定范围的认定、第 59 条违约责任转致合同法（现为民法典合同编）、第 60 条强迫的认定与无效后果、第 61 条擅自的认定与退还范围、第 63 条第二款永久性损害的认定与赔偿计算。第 55 条救济途径宣示、第 62 与 65 条外部刑事责任和行政处分、第 68 与 69 条授权、第 70 条施行日期均不作缺陷登记。全模块未登记立法技术瑕疵，未发现条文自相矛盾意义上的缺陷。

**核验底稿。** 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。结论以 `CnLaw.Semantics.RuralLand.DisputeLiability` 命名空间下的定理为准。
