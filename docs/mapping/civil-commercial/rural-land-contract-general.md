## 农村土地承包法总则与家庭承包发包方、承包方的权利义务

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.RuralLandContractGeneral` · 命名空间 `CnLaw.Semantics.RuralLand.ContractGeneral`。

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日起施行）第一章与第二章第一节。原文取自仓库语料 `corpus/rural_land_contract_law.md`。本模块建模第 5、6、11、13、14、15、16、17、18 条，共 9 条；模型位于 [`RuralLandContractGeneral.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/RuralLandContractGeneral.lean)。第 1、2、3、4、7、8、9、10 条属于立法目的、定义或原则，第 12 条属于行政职责分工，均只作范围说明或外部事实，不在本模块构造可判定谓词。

| 条文 | 核验要点 | 代表定理 |
|---|---|---|
| 第 5 条 | 成员身份与土地由本集体经济组织发包同时成立时，成员承包权成立；剥夺或非法限制事实只有在承包权基础成立时才构成第二款所禁止的干涉。成员身份被否定时承包权为否；在承包权成立时，干涉事实分别为待定、否定、成立时，结果对应待定、否定、成立。 | `memberContractRight_iff`、`memberRightInterference_iff`、`no_membership_no_right`、`interference_boundary` |
| 第 6 条 | 妇女身份、依法享有相应土地承包经营权以及剥夺或侵害事实同时成立时，成立本条禁止的侵害；主体不是妇女时该特别保护分支为否。在妇女身份与相应权益均成立的前提下，剥夺或侵害事实待定时，结果保持待定。 | `womanProtectionBreach_iff`、`not_woman_no_special_breach`、`womanProtectionBreach_boundary` |
| 第 11 条 | `nonAgriStatus` 同时给出非农建设的禁止状态与获准状态：实际用于非农建设且批准为否时禁止状态成立，用途与批准均成立时获准状态成立；两种状态不能同时成立。用途成立而批准待定时，两种状态均待定。 | `nonAgri_forbidden_iff`、`nonAgri_permitted_iff`、`nonAgri_exclusive`、`nonAgri_pending` |
| 第 13 条 | 按土地所有权归属形态列出候选发包主体：村农民集体所有对应村集体经济组织或村民委员会；村内两个以上农村集体经济组织分别所有对应各该集体经济组织或村民小组；国家所有且由农民集体使用对应使用土地的集体经济组织、村民委员会或村民小组。模型只列候选，不判断个案中哪个组织实际适格；各候选列表非空，前两种形态的列表不同。 | `village_issuers`、`internal_issuers`、`state_issuers`、`issuers_nonempty`、`village_internal_distinct` |
| 第 14 条 | 发包方的发包权、监督合理利用和保护土地的权利以发包方身份为基础；制止损害承包地和农业资源的权利还要求损害事实成立。明列权利的状态可逐项核验，法律法规规定的其他权利保留为待定；监督权的事实未定时，结果随发包方身份状态变化。 | `awardeeMayStop_iff`、`awardeeRightStatus_explicit_iff`、`awardeeRightStatus_other`、`awardeeRightStatus_unknown` |
| 第 15 条 | 明列的维护承包经营权、尊重经营自主权、提供生产技术信息等服务、执行土地利用总体规划并组织农业基础设施建设等义务的违反，须同时具备发包方身份与违反事实；其他法定义务保留为待定。发包方身份成立且明列义务的违反事实未核定时，结果为待定。 | `awardeeDutyStatus_iff`、`awardeeDutyStatus_other`、`awardeeDutyStatus_unknown` |
| 第 16 条 | 家庭承包的承包方资格要求农户身份与本集体经济组织成员资格同时成立；家庭成员身份与其平等承包土地权益被否定同时成立时，构成第二款所保护权益的侵害。农户身份或家庭成员身份被否定时，相应结果为否。 | `familyContractor_iff`、`household_required`、`familyEqualRightsBreach_iff`、`equal_rights_requires_family_member` |
| 第 17 条 | 承包方的使用收益、自主组织生产经营和处置产品、依法互换转让承包经营权、依法流转土地经营权等明列权利，以承包方身份与相应事实同时成立为条件；征收、征用、占用补偿权单独由承包方身份与相应事实刻画。其他法定权利保留为待定。 | `contractorRightStatus_iff`、`contractorRightStatus_other`、`compensationRight_iff` |
| 第 18 条 | 未经批准的非农建设或给土地造成永久性损害，任一事实成立即构成承包方义务违反；永久性损害成立时，即使其他事实未定，违反仍成立。非农用途为否且无永久性损害时不构成违反；非农用途成立而批准待定时，结果随永久性损害状态确定。 | `contractorBreach_iff`、`damage_sufficient`、`no_breach_when_approved`、`approval_pending` |

**实施口径与解释空白。** 成员身份、集体层级、土地所有权归属、批准状态以及具体违反事实均由外部认定，缺证保持待定。第 13 条只列法条规定的候选发包主体，不判断个案中实际适格的组织。第 14、15、17、18 条所称“其他”权利或义务保留为待定，不臆造其内容；本模块只判断列明的程序或事实组合，不推导行政处罚、赔偿责任、合同效力或其他救济后果。第 1、2、3、4、7、8、9、10 条的立法目的、定义或原则，以及第 12 条的行政职责分工，仅作范围说明或外部事实。

**核验底稿。** 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。结论以 `CnLaw.Semantics.RuralLand.ContractGeneral` 命名空间下的定理为准。
