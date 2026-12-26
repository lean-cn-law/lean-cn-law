import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国能源法》能源储备和应急、科技创新与监督管理

2024年11月8日第十四届全国人民代表大会常务委员会第十二次会议通过，
2025年1月1日施行，共9章80条。国家能源局转载中国人大网公布文本。
本专题为第46—64条共19条，覆盖第四章末国际投资与贸易合作、
第五章能源储备和应急、第六章能源科技创新、第七章监督管理前段。
全国库生态环境法 S024（131款规范节点／149条霍菲尔德规范），
逐字引文取自该固定镜像 i_77—i_112（对应 s_46—s_64），
并与 corpus/national/cn_07_024/articles 逐条语料、官方现行全文三方核对。
版别键 2024-11-08，与同目录 Disclosure.lean 的 .inEdition 绑定一致。

纯宣示性、倡导性、政策性条款（第46、47、56、58、59、60、61、62条，
第48条第1、4款，第49条第2款前段）不立语义模型；
第54条七项应急处置措施与第64条四项监督检查措施的镜像引文止于引导句冒号，
列举项文字只在 externalFacts、双语映射与专题记录披露，不虚构镜像不存在的引文字句。
同法既有登记分片仅覆盖第36、43、45、65、71、72、73条，本区间零覆盖；
按 article_dedup_index --lookup 落入唯一权威目录 CnLaw/Semantics/Ecology/Energy。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；「可以」裁量授权与「应当」羁束义务分列；
许可/审批与必要条作失败关闭门控，必要条未获确证时返回未定、不越级；
禁止规范以被禁止事实成立为触发作恒等映射，不以 .not 倒置含义；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，不臆造天数、月数、金额、比例、
机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Ecology.Energy.ReserveEmergencyAndSupervision
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 政府储备包括中央政府储备和地方政府储备，企业储备包括企业社会责任储备和企业其他生产经营库存 -/
@[legal_model] def art48ReserveCategoryDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 48) "2"
       "政府储备包括中央政府储备和地方政府储备，企业储备包括企业社会责任储备和企业其他生产经营库存。"
     methods := [.literal, .systematic]
     conclusion := "政府储备包括中央政府储备和地方政府储备，企业储备包括企业社会责任储备和企业其他生产经营库存"
     scopeNote := "按二分量逐分量锁死：第一分量以政府储备为必要条失败关闭门控，固定中央政府储备与地方政府储备作 established 主导择一析取；第二分量以企业储备为门控，固定企业社会责任储备与企业其他生产经营库存作择一析取；四项分类为法定定义，不臆断互斥或穷尽，不以 .not 倒置定义排除，两个分量互不推导。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["政府储备包括中央政府储备和地方政府储备", "企业储备包括企业社会责任储备和企业其他生产经营库存"] },
   fun governmentReserve centralGovernmentReserve localGovernmentReserve enterpriseReserve enterpriseSocialResponsibilityReserve enterpriseOtherBusinessInventory => (if governmentReserve = .established then (centralGovernmentReserve).or (localGovernmentReserve) else .undetermined, if enterpriseReserve = .established then (enterpriseSocialResponsibilityReserve).or (enterpriseOtherBusinessInventory) else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 能源储备的收储、轮换、动用，依照法律、行政法规和国家有关规定执行 -/
@[legal_model] def art48ReserveOperationsReferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 48) "3"
       "能源储备的收储、轮换、动用，依照法律、行政法规和国家有关规定执行。"
     methods := [.literal, .systematic]
     conclusion := "能源储备的收储、轮换、动用，依照法律、行政法规和国家有关规定执行"
     scopeNote := "「能源储备的收储、轮换、动用，依照法律、行政法规和国家有关规定执行」为转致性程序规范，以收储、轮换、动用任一成立作失败关闭门控，触发依照法律、行政法规和国家有关规定执行；三类行为作 established 主导择一析取、不臆断互斥，转致内容由外部核定，不把转致弱化为可以，不臆造收储、轮换、动用的具体条件或审批机关。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源储备的收储", "轮换", "动用", "依照法律、行政法规和国家有关规定执行"] },
   fun collectionOfReserve rotationOfReserve useOfReserve executedAccordingToLawsRegulationsAndStateRules => if ((collectionOfReserve).or (rotationOfReserve)).or (useOfReserve) = .established then executedAccordingToLawsRegulationsAndStateRules else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 政府储备承储运营机构应当依照法律、行政法规和国家有关规定，建立健全内部管理制度，加强储备管理，确保政府储备安全 -/
@[legal_model] def art49GovernmentReserveOperatorDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 49) "1"
       "政府储备承储运营机构应当依照法律、行政法规和国家有关规定，建立健全内部管理制度，加强储备管理，确保政府储备安全。"
     methods := [.literal, .systematic]
     conclusion := "政府储备承储运营机构应当依照法律、行政法规和国家有关规定，建立健全内部管理制度，加强储备管理，确保政府储备安全"
     scopeNote := "「政府储备承储运营机构应当依照法律、行政法规和国家有关规定，建立健全内部管理制度，加强储备管理，确保政府储备安全」为羁束义务，以承储运营机构身份与依法依规依据两项合取作失败关闭门控，触发建立健全内部管理制度、加强储备管理与确保政府储备安全三项并列合取、由 negated 主导；依法依规为转致由外部核定，不把羁束义务弱化为可以，不外推为安全责任的赔偿或处罚后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["政府储备承储运营机构", "依照法律、行政法规和国家有关规定", "建立健全内部管理制度", "加强储备管理", "确保政府储备安全"] },
   fun governmentReserveStorageOperator accordingToLawsRegulationsAndStateRules internalManagementSystem reserveManagement governmentReserveSafety => if (governmentReserveStorageOperator).and (accordingToLawsRegulationsAndStateRules) = .established then ((internalManagementSystem).and (reserveManagement)).and (governmentReserveSafety) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 承担社会责任储备的能源企业应当按照规定的种类、数量等落实储备责任，并接受政府有关部门的监督管理 -/
@[legal_model] def art49SocialResponsibilityReserveDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 49) "2"
       "承担社会责任储备的能源企业应当按照规定的种类、数量等落实储备责任，并接受政府有关部门的监督管理。"
     methods := [.literal, .systematic]
     conclusion := "承担社会责任储备的能源企业应当按照规定的种类、数量等落实储备责任，并接受政府有关部门的监督管理"
     scopeNote := "「承担社会责任储备的能源企业应当按照规定的种类、数量等落实储备责任，并接受政府有关部门的监督管理」为羁束义务，以承担社会责任储备的能源企业身份为必要条失败关闭门控，触发按规定的种类、数量等落实储备责任与接受政府有关部门监督管理两项并列合取、由 negated 主导；种类、数量等为开放列举由外部核定，不把羁束义务弱化为可以，不与前段企业所有、政策引导、监管有效的原则性定义互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["承担社会责任储备的能源企业", "按照规定的种类、数量等落实储备责任", "并接受政府有关部门的监督管理", "第49条第2款前段原则性定义见 i_84#1 与逐条语料"] },
   fun energyEnterpriseUndertakingSocialResponsibilityReserve specifiedTypesAndQuantities supervisionByGovernmentDepartments => if energyEnterpriseUndertakingSocialResponsibilityReserve = .established then (specifiedTypesAndQuantities).and (supervisionByGovernmentDepartments) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 能源产能储备的具体办法，由国务院能源主管部门会同国务院财政部门和其他有关部门制定 -/
@[legal_model] def art49CapacityReserveRulesAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 49) "3"
       "能源产能储备的具体办法，由国务院能源主管部门会同国务院财政部门和其他有关部门制定。"
     methods := [.literal, .systematic]
     conclusion := "能源产能储备的具体办法，由国务院能源主管部门会同国务院财政部门和其他有关部门制定"
     scopeNote := "「能源产能储备的具体办法，由国务院能源主管部门会同国务院财政部门和其他有关部门制定」为主体锁定型权限规范，以能源产能储备事项为必要条失败关闭门控，固定由国务院能源主管部门会同国务院财政部门和其他有关部门制定具体办法；会同部门清单为法条列明由外部核定，不臆造额外机关，不把权限规范编码为羁束义务，与第49条第4款矿产地储备办法的制定主体按事项分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源产能储备的具体办法", "由国务院能源主管部门会同国务院财政部门和其他有关部门制定"] },
   fun energyCapacityReserveMatter jointlyFormulatedByEnergyFinanceAndOtherDepartments => if energyCapacityReserveMatter = .established then jointlyFormulatedByEnergyFinanceAndOtherDepartments else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 能源矿产地储备的具体办法，由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定 -/
@[legal_model] def art49MineralLandReserveRulesAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 49) "4"
       "能源矿产地储备的具体办法，由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定。"
     methods := [.literal, .systematic]
     conclusion := "能源矿产地储备的具体办法，由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定"
     scopeNote := "「能源矿产地储备的具体办法，由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定」为主体锁定型权限规范，以能源矿产地储备事项为必要条失败关闭门控，固定由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定具体办法；牵头部门与第49条第3款产能储备办法不同，按事项锁定主体相对性，会同部门清单由外部核定，不把权限规范编码为羁束义务，两款不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源矿产地储备的具体办法", "由国务院自然资源主管部门会同国务院能源主管部门、国务院财政部门和其他有关部门制定"] },
   fun energyMineralLandReserveMatter jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments => if energyMineralLandReserveMatter = .established then jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 国家完善能源储备监管体制，加快能源储备设施建设，提高能源储备运营主体专业化水平，加强能源储备信息化建设，持续提升能源储备综合效能 -/
@[legal_model] def art50ReserveSupervisionImprovementDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 50) "1"
       "国家完善能源储备监管体制，加快能源储备设施建设，提高能源储备运营主体专业化水平，加强能源储备信息化建设，持续提升能源储备综合效能。"
     methods := [.literal, .systematic]
     conclusion := "国家完善能源储备监管体制，加快能源储备设施建设，提高能源储备运营主体专业化水平，加强能源储备信息化建设，持续提升能源储备综合效能"
     scopeNote := "「国家完善能源储备监管体制，加快能源储备设施建设，提高能源储备运营主体专业化水平，加强能源储备信息化建设，持续提升能源储备综合效能」为政策性羁束义务，以能源储备监管事项为必要条失败关闭门控，触发五项并列合取、由 negated 主导；完善、加快、提高、加强、持续提升均为开放概念与政策目标由外部核定，不把羁束义务弱化为可以，不臆造考核指标或完成期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家完善能源储备监管体制", "加快能源储备设施建设", "提高能源储备运营主体专业化水平", "加强能源储备信息化建设", "持续提升能源储备综合效能"] },
   fun stateReserveSupervisionMatter improveSupervisionRegime accelerateFacilityConstruction raiseOperatorProfessionalisation strengthenInformisationAndEfficiency => if stateReserveSupervisionMatter = .established then ((improveSupervisionRegime).and (accelerateFacilityConstruction)).and ((raiseOperatorProfessionalisation).and (strengthenInformisationAndEfficiency)) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 国家建立和完善能源预测预警体系，提高能源预测预警能力和水平，及时有效对能源供求变化、能源价格波动以及能源安全风险状况等进行预测预警 -/
@[legal_model] def art51ForecastWarningSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 51) "1"
       "国家建立和完善能源预测预警体系，提高能源预测预警能力和水平，及时有效对能源供求变化、能源价格波动以及能源安全风险状况等进行预测预警。"
     methods := [.literal, .systematic]
     conclusion := "国家建立和完善能源预测预警体系，提高能源预测预警能力和水平，及时有效对能源供求变化、能源价格波动以及能源安全风险状况等进行预测预警"
     scopeNote := "「国家建立和完善能源预测预警体系，提高能源预测预警能力和水平，及时有效对能源供求变化、能源价格波动以及能源安全风险状况等进行预测预警」为羁束义务，以能源预测预警事项为必要条失败关闭门控，触发建立完善体系与对供求变化、价格波动、安全风险状况等作预测预警的合取；三类对象作 established 主导择一析取且「等」为开放列举由外部核定、不建有限枚举，及时有效与能力水平为开放概念由外部核定，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家建立和完善能源预测预警体系", "提高能源预测预警能力和水平", "能源供求变化", "能源价格波动", "能源安全风险状况等"] },
   fun stateForecastWarningMatter establishAndImproveSystem energySupplyDemandChange energyPriceFluctuation energySecurityRisk => if stateForecastWarningMatter = .established then (establishAndImproveSystem).and (((energySupplyDemandChange).or (energyPriceFluctuation)).or (energySecurityRisk)) else .undetermined⟩

/-- 能源预测预警信息由国务院能源主管部门发布 -/
@[legal_model] def art51ForecastWarningReleaseAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 51) "2"
       "能源预测预警信息由国务院能源主管部门发布。"
     methods := [.literal, .systematic]
     conclusion := "能源预测预警信息由国务院能源主管部门发布"
     scopeNote := "「能源预测预警信息由国务院能源主管部门发布」为主体锁定型权限规范，以能源预测预警信息为必要条失败关闭门控，固定由国务院能源主管部门发布；发布主体按本款锁定，不臆造其他发布机关或转发渠道，不把权限规范编码为羁束义务，与第51条第1款预测预警体系建设义务按事项分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源预测预警信息", "由国务院能源主管部门发布"] },
   fun energyForecastWarningInformation releasedByStateCouncilEnergyDepartment => if energyForecastWarningInformation = .established then releasedByStateCouncilEnergyDepartment else .undetermined⟩

/-- 国家建立统一领导、分级负责、协调联动的能源应急管理体制 -/
@[legal_model] def art52EmergencyManagementSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 52) "1"
       "国家建立统一领导、分级负责、协调联动的能源应急管理体制。"
     methods := [.literal, .systematic]
     conclusion := "国家建立统一领导、分级负责、协调联动的能源应急管理体制"
     scopeNote := "「国家建立统一领导、分级负责、协调联动的能源应急管理体制」为羁束义务，以能源应急管理体制事项为必要条失败关闭门控，触发统一领导、分级负责与协调联动三项并列合取、由 negated 主导；三项特征为法定体制要素由外部核定，不把羁束义务弱化为可以，不臆造具体机构层级或指挥关系。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家建立统一领导、分级负责、协调联动的能源应急管理体制"] },
   fun stateEmergencyManagementSystemMatter unifiedLeadership gradedResponsibility coordinatedLinkage => if stateEmergencyManagementSystemMatter = .established then ((unifiedLeadership).and (gradedResponsibility)).and (coordinatedLinkage) else .undetermined⟩

/-- 县级以上人民政府应当采取有效措施，加强能源应急体系建设，定期开展能源应急演练和培训，提高能源应急能力 -/
@[legal_model] def art52LocalGovernmentEmergencyCapacityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 52) "2"
       "县级以上人民政府应当采取有效措施，加强能源应急体系建设，定期开展能源应急演练和培训，提高能源应急能力。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府应当采取有效措施，加强能源应急体系建设，定期开展能源应急演练和培训，提高能源应急能力"
     scopeNote := "「县级以上人民政府应当采取有效措施，加强能源应急体系建设，定期开展能源应急演练和培训，提高能源应急能力」为羁束义务，以县级以上人民政府为必要条失败关闭门控，触发采取有效措施、加强应急体系建设、定期开展演练和培训与提高应急能力四项并列合取、由 negated 主导；有效措施与定期为开放概念由外部核定，不把羁束义务弱化为可以，不与第52条第1款国家建立应急管理体制的义务按主体互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府", "应当采取有效措施", "加强能源应急体系建设", "定期开展能源应急演练和培训", "提高能源应急能力"] },
   fun countyLevelOrAbovePeopleGovernment effectiveMeasures emergencySystemConstruction regularDrillsAndTraining emergencyCapacityImprovement => if countyLevelOrAbovePeopleGovernment = .established then ((effectiveMeasures).and (emergencySystemConstruction)).and ((regularDrillsAndTraining).and (emergencyCapacityImprovement)) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 国务院能源主管部门会同国务院有关部门拟定全国的能源应急预案，报国务院批准后实施 -/
@[legal_model] def art53NationalEmergencyPlanApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 53) "1"
       "国务院能源主管部门会同国务院有关部门拟定全国的能源应急预案，报国务院批准后实施。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门拟定全国的能源应急预案，报国务院批准后实施"
     scopeNote := "「国务院能源主管部门会同国务院有关部门拟定全国的能源应急预案，报国务院批准后实施」为许可/审批性质的必要条失败关闭门控，以会同拟定全国能源应急预案与报国务院批准两项合取为必要条，触发批准后实施；批准未获确证（未定或明确否定）时返回未定、不越级，不把批准弱化为可以，不外推为未获批准时预案的效力或责任。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门拟定全国的能源应急预案", "报国务院批准后实施"] },
   fun nationalPlanDraftedByEnergyDepartmentWithDepartments approvedByStateCouncil implementedAfterApproval => if (nationalPlanDraftedByEnergyDepartmentWithDepartments).and (approvedByStateCouncil) = .established then implementedAfterApproval else .undetermined⟩

/-- 国务院能源主管部门会同国务院有关部门加强对跨省、自治区、直辖市能源应急工作的指导协调 -/
@[legal_model] def art53CrossProvincialEmergencyCoordination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 53) "2"
       "国务院能源主管部门会同国务院有关部门加强对跨省、自治区、直辖市能源应急工作的指导协调。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门加强对跨省、自治区、直辖市能源应急工作的指导协调"
     scopeNote := "「国务院能源主管部门会同国务院有关部门加强对跨省、自治区、直辖市能源应急工作的指导协调」为主体锁定型权限规范，以跨省、自治区、直辖市能源应急工作为必要条失败关闭门控，固定由国务院能源主管部门会同国务院有关部门加强指导协调；加强为开放概念由外部核定，不把权限规范编码为羁束义务，不与第53条第1款全国应急预案拟定与批准程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["跨省、自治区、直辖市能源应急工作", "国务院能源主管部门会同国务院有关部门加强指导协调"] },
   fun crossProvincialEmergencyWork guidanceAndCoordinationByEnergyDepartmentWithDepartments => if crossProvincialEmergencyWork = .established then guidanceAndCoordinationByEnergyDepartmentWithDepartments else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 省、自治区、直辖市人民政府根据本行政区域的实际情况，制定本行政区域的能源应急预案 -/
@[legal_model] def art53ProvincialEmergencyPlanFormulation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 53) "3"
       "省、自治区、直辖市人民政府根据本行政区域的实际情况，制定本行政区域的能源应急预案。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市人民政府根据本行政区域的实际情况，制定本行政区域的能源应急预案"
     scopeNote := "「省、自治区、直辖市人民政府根据本行政区域的实际情况，制定本行政区域的能源应急预案」为双层门控的权限规范，以省、自治区、直辖市人民政府为必要条，并以根据本行政区域的实际情况为内层必要条失败关闭门控，触发制定本行政区域的能源应急预案；实际情况为开放概念由外部核定，不把权限规范编码为羁束义务，与第53条第1款报国务院批准后实施的全国预案按层级分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["省、自治区、直辖市人民政府", "根据本行政区域的实际情况", "制定本行政区域的能源应急预案"] },
   fun provincialPeopleGovernment accordingToActualConditionsOfAdministrativeRegion formulateRegionalEmergencyPlan => if provincialPeopleGovernment = .established then if accordingToActualConditionsOfAdministrativeRegion = .established then formulateRegionalEmergencyPlan else .undetermined else .undetermined⟩

/-- 设区的市级人民政府、县级人民政府能源应急预案的制定，由省、自治区、直辖市人民政府决定 -/
@[legal_model] def art53LowerLevelPlanDecisionAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 53) "4"
       "设区的市级人民政府、县级人民政府能源应急预案的制定，由省、自治区、直辖市人民政府决定。"
     methods := [.literal, .systematic]
     conclusion := "设区的市级人民政府、县级人民政府能源应急预案的制定，由省、自治区、直辖市人民政府决定"
     scopeNote := "「设区的市级人民政府、县级人民政府能源应急预案的制定，由省、自治区、直辖市人民政府决定」为主体锁定型权限规范，以省、自治区、直辖市人民政府为必要条失败关闭门控，固定由其决定设区的市级人民政府、县级人民政府能源应急预案的制定；决定内容为开放结果由外部核定，不把权限规范编码为羁束义务，不臆造市县预案的报批或备案程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["设区的市级人民政府、县级人民政府能源应急预案的制定", "由省、自治区、直辖市人民政府决定"] },
   fun provincialPeopleGovernment decidesCityAndCountyPlanFormulation => if provincialPeopleGovernment = .established then decidesCityAndCountyPlanFormulation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 规模较大的能源企业和用能单位应当按照国家规定编制本单位能源应急预案 -/
@[legal_model] def art53LargeEnterpriseEmergencyPlanDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 53) "5"
       "规模较大的能源企业和用能单位应当按照国家规定编制本单位能源应急预案。"
     methods := [.literal, .systematic]
     conclusion := "规模较大的能源企业和用能单位应当按照国家规定编制本单位能源应急预案"
     scopeNote := "「规模较大的能源企业和用能单位应当按照国家规定编制本单位能源应急预案」为羁束义务，以规模较大的能源企业或用能单位作 established 主导择一析取，并按国家规定作合取必要条失败关闭门控，触发编制本单位能源应急预案；规模较大与国家规定为开放概念与转致由外部核定，不臆断两类主体互斥或穷尽，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["规模较大的能源企业和用能单位", "应当按照国家规定", "编制本单位能源应急预案"] },
   fun largeEnergyEnterprise largeEnergyUser accordingToStateRules formulateOwnEmergencyPlan => if ((largeEnergyEnterprise).or (largeEnergyUser)).and (accordingToStateRules) = .established then formulateOwnEmergencyPlan else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 出现能源供应严重短缺、供应中断等能源应急状态时，有关人民政府应当按照权限及时启动应急响应，根据实际情况和需要，可以依法采取下列应急处置措施 -/
@[legal_model] def art54EmergencyResponseAndMeasuresAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 54) "1"
       "出现能源供应严重短缺、供应中断等能源应急状态时，有关人民政府应当按照权限及时启动应急响应，根据实际情况和需要，可以依法采取下列应急处置措施："
     methods := [.literal, .systematic]
     conclusion := "出现能源供应严重短缺、供应中断等能源应急状态时，有关人民政府应当按照权限及时启动应急响应，根据实际情况和需要，可以依法采取下列应急处置措施"
     scopeNote := "「出现能源供应严重短缺、供应中断等能源应急状态时，有关人民政府应当按照权限及时启动应急响应，根据实际情况和需要，可以依法采取下列应急处置措施」为羁束义务与裁量授权分层：以严重短缺、供应中断等应急状态作 established 主导择一析取与按照权限合取作失败关闭门控，触发及时启动应急响应的羁束义务；再以根据实际情况和需要为内层门控触发可以依法采取应急处置措施的裁量授权。镜像引文止于引导句冒号，第（一）至（七）项措施在逐条语料与 externalFacts 披露、不虚构，列举作开放列举由外部核定、不建有限枚举；授权不编码为羁束义务，不外推为必须采取全部措施或具体措施的选择结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["出现能源供应严重短缺、供应中断等能源应急状态时", "有关人民政府应当按照权限及时启动应急响应", "根据实际情况和需要，可以依法采取下列应急处置措施", "（一）发布能源供求等相关信息；（二）实施能源生产、运输、供应紧急调度或者直接组织能源生产、运输、供应；（三）征用相关能源产品、能源储备设施、运输工具以及保障能源供应的其他物资", "（四）实施价格干预措施和价格紧急措施；（五）按照规定组织投放能源储备；（六）按照能源供应保障顺序组织实施能源供应；（七）其他必要措施"] },
   fun seriousEnergySupplyShortage supplyInterruptionOrOtherEmergencyState accordingToAuthority timelyLaunchEmergencyResponse accordingToActualSituationAndNeeds mayTakeStatutoryEmergencyMeasures => if ((seriousEnergySupplyShortage).or (supplyInterruptionOrOtherEmergencyState)).and (accordingToAuthority) = .established then if timelyLaunchEmergencyResponse = .established then if accordingToActualSituationAndNeeds = .established then mayTakeStatutoryEmergencyMeasures else .undetermined else .undetermined else .undetermined⟩

/-- 能源应急状态消除后，有关人民政府应当及时终止实施应急处置措施 -/
@[legal_model] def art54TerminationOfEmergencyMeasuresDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 54) "2"
       "能源应急状态消除后，有关人民政府应当及时终止实施应急处置措施。"
     methods := [.literal, .systematic]
     conclusion := "能源应急状态消除后，有关人民政府应当及时终止实施应急处置措施"
     scopeNote := "「能源应急状态消除后，有关人民政府应当及时终止实施应急处置措施」为羁束义务，以能源应急状态消除为必要条失败关闭门控，触发及时终止实施应急处置措施；及时与应急状态消除的认定为开放概念由外部核定，不把羁束义务弱化为可以，不外推为继续实施措施的责任或终止后的补偿清算。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源应急状态消除后", "有关人民政府应当及时终止实施应急处置措施"] },
   fun energyEmergencyStateEliminated timelyTerminateEmergencyMeasures => if energyEmergencyStateEliminated = .established then timelyTerminateEmergencyMeasures else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 出现本法第五十四条规定的能源应急状态时，能源企业、能源用户以及其他有关单位和个人应当服从有关人民政府的统一指挥和安排，按照规定承担相应的能源应急义务，配合采取应急处置措施，协助维护能源市场秩序 -/
@[legal_model] def art55EmergencyObedienceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 55) "1"
       "出现本法第五十四条规定的能源应急状态时，能源企业、能源用户以及其他有关单位和个人应当服从有关人民政府的统一指挥和安排，按照规定承担相应的能源应急义务，配合采取应急处置措施，协助维护能源市场秩序。"
     methods := [.literal, .systematic]
     conclusion := "出现本法第五十四条规定的能源应急状态时，能源企业、能源用户以及其他有关单位和个人应当服从有关人民政府的统一指挥和安排，按照规定承担相应的能源应急义务，配合采取应急处置措施，协助维护能源市场秩序"
     scopeNote := "「出现本法第五十四条规定的能源应急状态时，能源企业、能源用户以及其他有关单位和个人应当服从有关人民政府的统一指挥和安排，按照规定承担相应的能源应急义务，配合采取应急处置措施，协助维护能源市场秩序」为羁束义务，以出现第54条规定的能源应急状态与能源企业、能源用户以及其他有关单位和个人作 established 主导择一析取两类合取作失败关闭门控，触发服从统一指挥和安排、按照规定承担相应的能源应急义务、配合采取应急处置措施与协助维护能源市场秩序四项并列合取、由 negated 主导；主体清单与按照规定为开放列举与转致由外部核定，「出现本法第五十四条规定的能源应急状态」为转致引用由外部核定，不把羁束义务弱化为可以，不外推为本条自身的罚则（第73条另定，不在本专题内）。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["出现本法第五十四条规定的能源应急状态时", "能源企业、能源用户以及其他有关单位和个人", "应当服从有关人民政府的统一指挥和安排", "按照规定承担相应的能源应急义务", "配合采取应急处置措施，协助维护能源市场秩序"] },
   fun article54EmergencyState energyEnterprise energyUser otherUnitsAndIndividuals obeyUnifiedCommandAndArrangement bearEmergencyObligations cooperateWithEmergencyMeasures assistMarketOrder => if (article54EmergencyState).and (((energyEnterprise).or (energyUser)).or (otherUnitsAndIndividuals)) = .established then ((obeyUnifiedCommandAndArrangement).and (bearEmergencyObligations)).and ((cooperateWithEmergencyMeasures).and (assistMarketOrder)) else .undetermined⟩

/-- 因执行能源应急处置措施给有关单位、个人造成损失的，有关人民政府应当依法予以补偿 -/
@[legal_model] def art55CompensationForEmergencyMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 55) "2"
       "因执行能源应急处置措施给有关单位、个人造成损失的，有关人民政府应当依法予以补偿。"
     methods := [.literal, .systematic]
     conclusion := "因执行能源应急处置措施给有关单位、个人造成损失的，有关人民政府应当依法予以补偿"
     scopeNote := "「因执行能源应急处置措施给有关单位、个人造成损失的，有关人民政府应当依法予以补偿」为羁束性补偿义务，以因执行能源应急处置措施给有关单位、个人造成损失为必要条失败关闭门控，触发有关人民政府依法予以补偿；因果关系、损失范围与补偿标准为转致与开放概念由外部核定，不把羁束义务弱化为可以，不臆造补偿数额或申请程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["因执行能源应急处置措施给有关单位、个人造成损失的", "有关人民政府应当依法予以补偿"] },
   fun lossToUnitsOrIndividualsCausedByEmergencyMeasures governmentCompensatesAccordingToLaw => if lossToUnitsOrIndividualsCausedByEmergencyMeasures = .established then governmentCompensatesAccordingToLaw else .undetermined⟩

/-- 能源科技创新应当纳入国家科技发展和高技术产业发展相关规划的重点支持领域 -/
@[legal_model] def art57InnovationPlanningSupportDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 57) "2"
       "能源科技创新应当纳入国家科技发展和高技术产业发展相关规划的重点支持领域。"
     methods := [.literal, .systematic]
     conclusion := "能源科技创新应当纳入国家科技发展和高技术产业发展相关规划的重点支持领域"
     scopeNote := "「能源科技创新应当纳入国家科技发展和高技术产业发展相关规划的重点支持领域」为羁束义务，以能源科技创新为必要条失败关闭门控，触发纳入国家科技发展和高技术产业发展相关规划的重点支持领域；相关规划与重点支持领域为转致与开放概念由外部核定，不把羁束义务弱化为可以，不与第57条第1款鼓励支持的倡导性政策互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源科技创新应当纳入国家科技发展和高技术产业发展相关规划的重点支持领域"] },
   fun energyTechnologyInnovation includedInKeySupportAreasOfNationalPlans => if energyTechnologyInnovation = .established then includedInKeySupportAreasOfNationalPlans else .undetermined⟩

/-- 县级以上人民政府能源主管部门和其他有关部门应当按照职责分工，加强对有关能源工作的监督检查，及时查处违法行为 -/
@[legal_model] def art63SupervisionAndLawEnforcementDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 63) "1"
       "县级以上人民政府能源主管部门和其他有关部门应当按照职责分工，加强对有关能源工作的监督检查，及时查处违法行为。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府能源主管部门和其他有关部门应当按照职责分工，加强对有关能源工作的监督检查，及时查处违法行为"
     scopeNote := "「县级以上人民政府能源主管部门和其他有关部门应当按照职责分工，加强对有关能源工作的监督检查，及时查处违法行为」为羁束义务，以县级以上人民政府能源主管部门和其他有关部门与按照职责分工两项合取作失败关闭门控，触发加强对有关能源工作的监督检查与及时查处违法行为两项并列合取、由 negated 主导；职责分工、违法行为与及时为转致与开放概念由外部核定，不把羁束义务弱化为可以，不外推为处罚种类或程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府能源主管部门和其他有关部门应当按照职责分工", "加强对有关能源工作的监督检查", "及时查处违法行为"] },
   fun countyLevelOrAboveEnergyAndOtherDepartments accordingToDivisionOfDuties strengthenSupervisionAndInspection promptlyInvestigateIllegalActs => if (countyLevelOrAboveEnergyAndOtherDepartments).and (accordingToDivisionOfDuties) = .established then (strengthenSupervisionAndInspection).and (promptlyInvestigateIllegalActs) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 县级以上人民政府能源主管部门和其他有关部门按照职责分工依法履行监督检查职责，可以采取下列措施 -/
@[legal_model] def art64SupervisionMeasuresAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 64) "1"
       "县级以上人民政府能源主管部门和其他有关部门按照职责分工依法履行监督检查职责，可以采取下列措施："
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府能源主管部门和其他有关部门按照职责分工依法履行监督检查职责，可以采取下列措施"
     scopeNote := "「县级以上人民政府能源主管部门和其他有关部门按照职责分工依法履行监督检查职责，可以采取下列措施」为裁量授权，以按照职责分工依法履行监督检查职责为必要条失败关闭门控，触发可以采取法定监督检查措施；镜像引文止于引导句冒号，第（一）进入现场检查、第（二）询问并要求说明、第（三）查阅复制文件资料电子数据、第（四）法律、法规规定的其他措施在逐条语料与 externalFacts 披露、不虚构，列举作开放列举由外部核定、不建有限枚举；授权不编码为羁束义务，不外推为必须采取全部措施。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府能源主管部门和其他有关部门按照职责分工依法履行监督检查职责，可以采取下列措施", "（一）进入能源企业、调度机构、能源市场交易机构、能源用户等单位实施现场检查", "（二）询问与检查事项有关的人员，要求其对有关事项作出说明", "（三）查阅、复制与检查事项有关的文件、资料、电子数据", "（四）法律、法规规定的其他措施"] },
   fun performSupervisionDutiesAccordingToLawAndDivision mayTakeStatutorySupervisionMeasures => if performSupervisionDutiesAccordingToLawAndDivision = .established then mayTakeStatutorySupervisionMeasures else .undetermined⟩

/-- 对能源主管部门和其他有关部门依法实施的监督检查，被检查单位及其有关人员应当予以配合，不得拒绝、阻碍 -/
@[legal_model] def art64InspectedPartyCooperationAndNonObstruction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 64) "2"
       "对能源主管部门和其他有关部门依法实施的监督检查，被检查单位及其有关人员应当予以配合，不得拒绝、阻碍。"
     methods := [.literal, .systematic]
     conclusion := "对能源主管部门和其他有关部门依法实施的监督检查，被检查单位及其有关人员应当予以配合，不得拒绝、阻碍"
     scopeNote := "按二分量逐分量锁死：第一分量以对能源主管部门和其他有关部门依法实施的监督检查为必要条失败关闭门控，触发被检查单位及其有关人员应当予以配合的羁束义务；第二分量为禁止规范，以被禁止事实（拒绝、阻碍）成立为触发作恒等映射，established 事实对应 established 禁止成立，不以 .not 倒置含义、不把「无拒绝阻碍」编码为禁止成立；「不得拒绝、阻碍」为禁止而非效力否定，两项分量互不推导，不外推为罚则或强制措施。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对能源主管部门和其他有关部门依法实施的监督检查", "被检查单位及其有关人员应当予以配合", "不得拒绝、阻碍"] },
   fun lawfulSupervisionAndInspection shallCooperate refusalOrObstruction => (if lawfulSupervisionAndInspection = .established then shallCooperate else .undetermined, if lawfulSupervisionAndInspection = .established then refusalOrObstruction else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、金额、比例、机关清单与应急处置措施列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或措施穷尽
/-- 能源主管部门和其他有关部门及其工作人员对监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息依法负有保密义务 -/
@[legal_model] def art64ConfidentialityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 64) "3"
       "能源主管部门和其他有关部门及其工作人员对监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息依法负有保密义务。"
     methods := [.literal, .systematic]
     conclusion := "能源主管部门和其他有关部门及其工作人员对监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息依法负有保密义务"
     scopeNote := "「能源主管部门和其他有关部门及其工作人员对监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息依法负有保密义务」为羁束义务，以监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息作 established 主导择一析取作失败关闭门控，触发依法负有保密义务；四类信息为法条列明由外部核定、不臆断互斥或穷尽，依法为转致由外部核定，不把羁束义务弱化为可以，不外推为泄密责任或处罚档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源主管部门和其他有关部门及其工作人员", "对监督检查过程中知悉的国家秘密、商业秘密、个人隐私和个人信息", "依法负有保密义务"] },
   fun stateSecret businessSecret personalPrivacy personalInformation confidentialityDutyAccordingToLaw => if ((stateSecret).or (businessSecret)).or ((personalPrivacy).or (personalInformation)) = .established then confidentialityDutyAccordingToLaw else .undetermined⟩

theorem art48_reserve_category_definition_states :
    (art48ReserveCategoryDefinition.expected .established .established .established .established .established .established).1 = .established ∧ (art48ReserveCategoryDefinition.expected .established .established .established .established .established .established).2 = .established ∧
    (art48ReserveCategoryDefinition.expected .established .negated .negated .established .established .established).1 = .negated ∧ (art48ReserveCategoryDefinition.expected .established .negated .negated .established .established .established).2 = .established ∧
    (art48ReserveCategoryDefinition.expected .established .negated .undetermined .established .established .established).1 = .undetermined ∧ (art48ReserveCategoryDefinition.expected .established .negated .undetermined .established .established .established).2 = .established ∧
    (art48ReserveCategoryDefinition.expected .established .established .established .established .established .undetermined).1 = .established ∧ (art48ReserveCategoryDefinition.expected .established .established .established .established .established .undetermined).2 = .established := by decide

theorem art48_reserve_category_definition_components_distinct :
    (art48ReserveCategoryDefinition.expected .established .established .established .established .negated .negated).1 = .established ∧ (art48ReserveCategoryDefinition.expected .established .established .established .established .negated .negated).2 = .negated := by decide

theorem art48_reserve_category_definition_gate_undetermined_witness :
    (art48ReserveCategoryDefinition.expected .undetermined .established .established .established .established .established).1 = .undetermined ∧ (art48ReserveCategoryDefinition.expected .undetermined .established .established .established .established .established).2 = .established ∧
    (art48ReserveCategoryDefinition.expected .established .established .established .undetermined .established .established).1 = .established ∧ (art48ReserveCategoryDefinition.expected .established .established .established .undetermined .established .established).2 = .undetermined := by decide

theorem art48_reserve_category_definition_provision_article : art48ReserveCategoryDefinition.provision.article = .ordinary 48 := by decide

theorem art48_reserve_operations_referral_states :
    art48ReserveOperationsReferral.expected .established .established .established .established = .established ∧
    art48ReserveOperationsReferral.expected .established .established .established .negated = .negated ∧
    art48ReserveOperationsReferral.expected .established .established .established .undetermined = .undetermined := by decide

theorem art48_reserve_operations_referral_established_iff (collectionOfReserve : FactStatus) (rotationOfReserve : FactStatus) (useOfReserve : FactStatus) (executedAccordingToLawsRegulationsAndStateRules : FactStatus) :
    art48ReserveOperationsReferral.expected collectionOfReserve rotationOfReserve useOfReserve executedAccordingToLawsRegulationsAndStateRules = .established ↔ (((collectionOfReserve = .established ∨ rotationOfReserve = .established) ∨ useOfReserve = .established) ∧ executedAccordingToLawsRegulationsAndStateRules = .established) := by
  cases collectionOfReserve <;> cases rotationOfReserve <;> cases useOfReserve <;> cases executedAccordingToLawsRegulationsAndStateRules <;> decide

theorem art48_reserve_operations_referral_gate_undetermined_witness :
    art48ReserveOperationsReferral.expected .undetermined .established .established .established = .established ∧
    art48ReserveOperationsReferral.expected .established .undetermined .established .established = .established ∧
    art48ReserveOperationsReferral.expected .established .established .undetermined .established = .established ∧
    art48ReserveOperationsReferral.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art48_reserve_operations_referral_provision_article : art48ReserveOperationsReferral.provision.article = .ordinary 48 := by decide

theorem art49_government_reserve_operator_duty_states :
    art49GovernmentReserveOperatorDuty.expected .established .established .established .established .established = .established ∧
    art49GovernmentReserveOperatorDuty.expected .established .established .established .established .negated = .negated ∧
    art49GovernmentReserveOperatorDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art49_government_reserve_operator_duty_gate_undetermined_witness :
    art49GovernmentReserveOperatorDuty.expected .established .undetermined .established .established .established = .undetermined ∧
    art49GovernmentReserveOperatorDuty.expected .undetermined .established .established .established .established = .undetermined ∧
    art49GovernmentReserveOperatorDuty.expected .undetermined .undetermined .established .established .established = .undetermined := by decide

theorem art49_government_reserve_operator_duty_provision_article : art49GovernmentReserveOperatorDuty.provision.article = .ordinary 49 := by decide

theorem art49_social_responsibility_reserve_duty_states :
    art49SocialResponsibilityReserveDuty.expected .established .established .established = .established ∧
    art49SocialResponsibilityReserveDuty.expected .established .established .negated = .negated ∧
    art49SocialResponsibilityReserveDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art49_social_responsibility_reserve_duty_established_iff (energyEnterpriseUndertakingSocialResponsibilityReserve : FactStatus) (specifiedTypesAndQuantities : FactStatus) (supervisionByGovernmentDepartments : FactStatus) :
    art49SocialResponsibilityReserveDuty.expected energyEnterpriseUndertakingSocialResponsibilityReserve specifiedTypesAndQuantities supervisionByGovernmentDepartments = .established ↔ (energyEnterpriseUndertakingSocialResponsibilityReserve = .established ∧ (specifiedTypesAndQuantities = .established ∧ supervisionByGovernmentDepartments = .established)) := by
  cases energyEnterpriseUndertakingSocialResponsibilityReserve <;> cases specifiedTypesAndQuantities <;> cases supervisionByGovernmentDepartments <;> decide

theorem art49_social_responsibility_reserve_duty_negated_iff (energyEnterpriseUndertakingSocialResponsibilityReserve : FactStatus) (specifiedTypesAndQuantities : FactStatus) (supervisionByGovernmentDepartments : FactStatus) :
    art49SocialResponsibilityReserveDuty.expected energyEnterpriseUndertakingSocialResponsibilityReserve specifiedTypesAndQuantities supervisionByGovernmentDepartments = .negated ↔ (energyEnterpriseUndertakingSocialResponsibilityReserve = .established ∧ (specifiedTypesAndQuantities = .negated ∨ supervisionByGovernmentDepartments = .negated)) := by
  cases energyEnterpriseUndertakingSocialResponsibilityReserve <;> cases specifiedTypesAndQuantities <;> cases supervisionByGovernmentDepartments <;> decide

theorem art49_social_responsibility_reserve_duty_gate_undetermined_witness :
    art49SocialResponsibilityReserveDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art49_social_responsibility_reserve_duty_provision_article : art49SocialResponsibilityReserveDuty.provision.article = .ordinary 49 := by decide

theorem art49_capacity_reserve_rules_authority_states :
    art49CapacityReserveRulesAuthority.expected .established .established = .established ∧
    art49CapacityReserveRulesAuthority.expected .established .negated = .negated ∧
    art49CapacityReserveRulesAuthority.expected .established .undetermined = .undetermined := by decide

theorem art49_capacity_reserve_rules_authority_established_iff (energyCapacityReserveMatter : FactStatus) (jointlyFormulatedByEnergyFinanceAndOtherDepartments : FactStatus) :
    art49CapacityReserveRulesAuthority.expected energyCapacityReserveMatter jointlyFormulatedByEnergyFinanceAndOtherDepartments = .established ↔ (energyCapacityReserveMatter = .established ∧ jointlyFormulatedByEnergyFinanceAndOtherDepartments = .established) := by
  cases energyCapacityReserveMatter <;> cases jointlyFormulatedByEnergyFinanceAndOtherDepartments <;> decide

theorem art49_capacity_reserve_rules_authority_negated_iff (energyCapacityReserveMatter : FactStatus) (jointlyFormulatedByEnergyFinanceAndOtherDepartments : FactStatus) :
    art49CapacityReserveRulesAuthority.expected energyCapacityReserveMatter jointlyFormulatedByEnergyFinanceAndOtherDepartments = .negated ↔ (energyCapacityReserveMatter = .established ∧ jointlyFormulatedByEnergyFinanceAndOtherDepartments = .negated) := by
  cases energyCapacityReserveMatter <;> cases jointlyFormulatedByEnergyFinanceAndOtherDepartments <;> decide

theorem art49_capacity_reserve_rules_authority_gate_undetermined_witness :
    art49CapacityReserveRulesAuthority.expected .undetermined .established = .undetermined := by decide

theorem art49_capacity_reserve_rules_authority_provision_article : art49CapacityReserveRulesAuthority.provision.article = .ordinary 49 := by decide

theorem art49_mineral_land_reserve_rules_authority_states :
    art49MineralLandReserveRulesAuthority.expected .established .established = .established ∧
    art49MineralLandReserveRulesAuthority.expected .established .negated = .negated ∧
    art49MineralLandReserveRulesAuthority.expected .established .undetermined = .undetermined := by decide

theorem art49_mineral_land_reserve_rules_authority_established_iff (energyMineralLandReserveMatter : FactStatus) (jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments : FactStatus) :
    art49MineralLandReserveRulesAuthority.expected energyMineralLandReserveMatter jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments = .established ↔ (energyMineralLandReserveMatter = .established ∧ jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments = .established) := by
  cases energyMineralLandReserveMatter <;> cases jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments <;> decide

theorem art49_mineral_land_reserve_rules_authority_negated_iff (energyMineralLandReserveMatter : FactStatus) (jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments : FactStatus) :
    art49MineralLandReserveRulesAuthority.expected energyMineralLandReserveMatter jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments = .negated ↔ (energyMineralLandReserveMatter = .established ∧ jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments = .negated) := by
  cases energyMineralLandReserveMatter <;> cases jointlyFormulatedByNaturalResourcesEnergyFinanceAndOtherDepartments <;> decide

theorem art49_mineral_land_reserve_rules_authority_gate_undetermined_witness :
    art49MineralLandReserveRulesAuthority.expected .undetermined .established = .undetermined := by decide

theorem art49_mineral_land_reserve_rules_authority_provision_article : art49MineralLandReserveRulesAuthority.provision.article = .ordinary 49 := by decide

theorem art50_reserve_supervision_improvement_duty_states :
    art50ReserveSupervisionImprovementDuty.expected .established .established .established .established .established = .established ∧
    art50ReserveSupervisionImprovementDuty.expected .established .established .established .established .negated = .negated ∧
    art50ReserveSupervisionImprovementDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art50_reserve_supervision_improvement_duty_gate_undetermined_witness :
    art50ReserveSupervisionImprovementDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art50_reserve_supervision_improvement_duty_provision_article : art50ReserveSupervisionImprovementDuty.provision.article = .ordinary 50 := by decide

theorem art51_forecast_warning_system_duty_states :
    art51ForecastWarningSystemDuty.expected .established .established .established .established .established = .established ∧
    art51ForecastWarningSystemDuty.expected .established .established .negated .negated .negated = .negated ∧
    art51ForecastWarningSystemDuty.expected .established .established .negated .negated .undetermined = .undetermined ∧
    art51ForecastWarningSystemDuty.expected .established .established .established .established .undetermined = .established := by decide

theorem art51_forecast_warning_system_duty_gate_undetermined_witness :
    art51ForecastWarningSystemDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art51_forecast_warning_system_duty_provision_article : art51ForecastWarningSystemDuty.provision.article = .ordinary 51 := by decide

theorem art51_forecast_warning_release_authority_states :
    art51ForecastWarningReleaseAuthority.expected .established .established = .established ∧
    art51ForecastWarningReleaseAuthority.expected .established .negated = .negated ∧
    art51ForecastWarningReleaseAuthority.expected .established .undetermined = .undetermined := by decide

theorem art51_forecast_warning_release_authority_established_iff (energyForecastWarningInformation : FactStatus) (releasedByStateCouncilEnergyDepartment : FactStatus) :
    art51ForecastWarningReleaseAuthority.expected energyForecastWarningInformation releasedByStateCouncilEnergyDepartment = .established ↔ (energyForecastWarningInformation = .established ∧ releasedByStateCouncilEnergyDepartment = .established) := by
  cases energyForecastWarningInformation <;> cases releasedByStateCouncilEnergyDepartment <;> decide

theorem art51_forecast_warning_release_authority_negated_iff (energyForecastWarningInformation : FactStatus) (releasedByStateCouncilEnergyDepartment : FactStatus) :
    art51ForecastWarningReleaseAuthority.expected energyForecastWarningInformation releasedByStateCouncilEnergyDepartment = .negated ↔ (energyForecastWarningInformation = .established ∧ releasedByStateCouncilEnergyDepartment = .negated) := by
  cases energyForecastWarningInformation <;> cases releasedByStateCouncilEnergyDepartment <;> decide

theorem art51_forecast_warning_release_authority_gate_undetermined_witness :
    art51ForecastWarningReleaseAuthority.expected .undetermined .established = .undetermined := by decide

theorem art51_forecast_warning_release_authority_provision_article : art51ForecastWarningReleaseAuthority.provision.article = .ordinary 51 := by decide

theorem art52_emergency_management_system_duty_states :
    art52EmergencyManagementSystemDuty.expected .established .established .established .established = .established ∧
    art52EmergencyManagementSystemDuty.expected .established .established .established .negated = .negated ∧
    art52EmergencyManagementSystemDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art52_emergency_management_system_duty_established_iff (stateEmergencyManagementSystemMatter : FactStatus) (unifiedLeadership : FactStatus) (gradedResponsibility : FactStatus) (coordinatedLinkage : FactStatus) :
    art52EmergencyManagementSystemDuty.expected stateEmergencyManagementSystemMatter unifiedLeadership gradedResponsibility coordinatedLinkage = .established ↔ (stateEmergencyManagementSystemMatter = .established ∧ ((unifiedLeadership = .established ∧ gradedResponsibility = .established) ∧ coordinatedLinkage = .established)) := by
  cases stateEmergencyManagementSystemMatter <;> cases unifiedLeadership <;> cases gradedResponsibility <;> cases coordinatedLinkage <;> decide

theorem art52_emergency_management_system_duty_gate_undetermined_witness :
    art52EmergencyManagementSystemDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art52_emergency_management_system_duty_provision_article : art52EmergencyManagementSystemDuty.provision.article = .ordinary 52 := by decide

theorem art52_local_government_emergency_capacity_duty_states :
    art52LocalGovernmentEmergencyCapacityDuty.expected .established .established .established .established .established = .established ∧
    art52LocalGovernmentEmergencyCapacityDuty.expected .established .established .established .established .negated = .negated ∧
    art52LocalGovernmentEmergencyCapacityDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art52_local_government_emergency_capacity_duty_gate_undetermined_witness :
    art52LocalGovernmentEmergencyCapacityDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art52_local_government_emergency_capacity_duty_provision_article : art52LocalGovernmentEmergencyCapacityDuty.provision.article = .ordinary 52 := by decide

theorem art53_national_emergency_plan_approval_states :
    art53NationalEmergencyPlanApproval.expected .established .established .established = .established ∧
    art53NationalEmergencyPlanApproval.expected .established .established .negated = .negated ∧
    art53NationalEmergencyPlanApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art53_national_emergency_plan_approval_established_iff (nationalPlanDraftedByEnergyDepartmentWithDepartments : FactStatus) (approvedByStateCouncil : FactStatus) (implementedAfterApproval : FactStatus) :
    art53NationalEmergencyPlanApproval.expected nationalPlanDraftedByEnergyDepartmentWithDepartments approvedByStateCouncil implementedAfterApproval = .established ↔ ((nationalPlanDraftedByEnergyDepartmentWithDepartments = .established ∧ approvedByStateCouncil = .established) ∧ implementedAfterApproval = .established) := by
  cases nationalPlanDraftedByEnergyDepartmentWithDepartments <;> cases approvedByStateCouncil <;> cases implementedAfterApproval <;> decide

theorem art53_national_emergency_plan_approval_negated_iff (nationalPlanDraftedByEnergyDepartmentWithDepartments : FactStatus) (approvedByStateCouncil : FactStatus) (implementedAfterApproval : FactStatus) :
    art53NationalEmergencyPlanApproval.expected nationalPlanDraftedByEnergyDepartmentWithDepartments approvedByStateCouncil implementedAfterApproval = .negated ↔ ((nationalPlanDraftedByEnergyDepartmentWithDepartments = .established ∧ approvedByStateCouncil = .established) ∧ implementedAfterApproval = .negated) := by
  cases nationalPlanDraftedByEnergyDepartmentWithDepartments <;> cases approvedByStateCouncil <;> cases implementedAfterApproval <;> decide

theorem art53_national_emergency_plan_approval_gate_undetermined_witness :
    art53NationalEmergencyPlanApproval.expected .established .undetermined .established = .undetermined ∧
    art53NationalEmergencyPlanApproval.expected .undetermined .established .established = .undetermined ∧
    art53NationalEmergencyPlanApproval.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art53_national_emergency_plan_approval_provision_article : art53NationalEmergencyPlanApproval.provision.article = .ordinary 53 := by decide

theorem art53_cross_provincial_emergency_coordination_states :
    art53CrossProvincialEmergencyCoordination.expected .established .established = .established ∧
    art53CrossProvincialEmergencyCoordination.expected .established .negated = .negated ∧
    art53CrossProvincialEmergencyCoordination.expected .established .undetermined = .undetermined := by decide

theorem art53_cross_provincial_emergency_coordination_established_iff (crossProvincialEmergencyWork : FactStatus) (guidanceAndCoordinationByEnergyDepartmentWithDepartments : FactStatus) :
    art53CrossProvincialEmergencyCoordination.expected crossProvincialEmergencyWork guidanceAndCoordinationByEnergyDepartmentWithDepartments = .established ↔ (crossProvincialEmergencyWork = .established ∧ guidanceAndCoordinationByEnergyDepartmentWithDepartments = .established) := by
  cases crossProvincialEmergencyWork <;> cases guidanceAndCoordinationByEnergyDepartmentWithDepartments <;> decide

theorem art53_cross_provincial_emergency_coordination_negated_iff (crossProvincialEmergencyWork : FactStatus) (guidanceAndCoordinationByEnergyDepartmentWithDepartments : FactStatus) :
    art53CrossProvincialEmergencyCoordination.expected crossProvincialEmergencyWork guidanceAndCoordinationByEnergyDepartmentWithDepartments = .negated ↔ (crossProvincialEmergencyWork = .established ∧ guidanceAndCoordinationByEnergyDepartmentWithDepartments = .negated) := by
  cases crossProvincialEmergencyWork <;> cases guidanceAndCoordinationByEnergyDepartmentWithDepartments <;> decide

theorem art53_cross_provincial_emergency_coordination_gate_undetermined_witness :
    art53CrossProvincialEmergencyCoordination.expected .undetermined .established = .undetermined := by decide

theorem art53_cross_provincial_emergency_coordination_provision_article : art53CrossProvincialEmergencyCoordination.provision.article = .ordinary 53 := by decide

theorem art53_provincial_emergency_plan_formulation_states :
    art53ProvincialEmergencyPlanFormulation.expected .established .established .established = .established ∧
    art53ProvincialEmergencyPlanFormulation.expected .established .established .negated = .negated ∧
    art53ProvincialEmergencyPlanFormulation.expected .established .established .undetermined = .undetermined := by decide

theorem art53_provincial_emergency_plan_formulation_established_iff (provincialPeopleGovernment : FactStatus) (accordingToActualConditionsOfAdministrativeRegion : FactStatus) (formulateRegionalEmergencyPlan : FactStatus) :
    art53ProvincialEmergencyPlanFormulation.expected provincialPeopleGovernment accordingToActualConditionsOfAdministrativeRegion formulateRegionalEmergencyPlan = .established ↔ (provincialPeopleGovernment = .established ∧ (accordingToActualConditionsOfAdministrativeRegion = .established ∧ formulateRegionalEmergencyPlan = .established)) := by
  cases provincialPeopleGovernment <;> cases accordingToActualConditionsOfAdministrativeRegion <;> cases formulateRegionalEmergencyPlan <;> decide

theorem art53_provincial_emergency_plan_formulation_negated_iff (provincialPeopleGovernment : FactStatus) (accordingToActualConditionsOfAdministrativeRegion : FactStatus) (formulateRegionalEmergencyPlan : FactStatus) :
    art53ProvincialEmergencyPlanFormulation.expected provincialPeopleGovernment accordingToActualConditionsOfAdministrativeRegion formulateRegionalEmergencyPlan = .negated ↔ (provincialPeopleGovernment = .established ∧ (accordingToActualConditionsOfAdministrativeRegion = .established ∧ formulateRegionalEmergencyPlan = .negated)) := by
  cases provincialPeopleGovernment <;> cases accordingToActualConditionsOfAdministrativeRegion <;> cases formulateRegionalEmergencyPlan <;> decide

theorem art53_provincial_emergency_plan_formulation_gate_undetermined_witness :
    art53ProvincialEmergencyPlanFormulation.expected .undetermined .established .established = .undetermined ∧
    art53ProvincialEmergencyPlanFormulation.expected .established .undetermined .established = .undetermined := by decide

theorem art53_provincial_emergency_plan_formulation_provision_article : art53ProvincialEmergencyPlanFormulation.provision.article = .ordinary 53 := by decide

theorem art53_lower_level_plan_decision_authority_states :
    art53LowerLevelPlanDecisionAuthority.expected .established .established = .established ∧
    art53LowerLevelPlanDecisionAuthority.expected .established .negated = .negated ∧
    art53LowerLevelPlanDecisionAuthority.expected .established .undetermined = .undetermined := by decide

theorem art53_lower_level_plan_decision_authority_established_iff (provincialPeopleGovernment : FactStatus) (decidesCityAndCountyPlanFormulation : FactStatus) :
    art53LowerLevelPlanDecisionAuthority.expected provincialPeopleGovernment decidesCityAndCountyPlanFormulation = .established ↔ (provincialPeopleGovernment = .established ∧ decidesCityAndCountyPlanFormulation = .established) := by
  cases provincialPeopleGovernment <;> cases decidesCityAndCountyPlanFormulation <;> decide

theorem art53_lower_level_plan_decision_authority_negated_iff (provincialPeopleGovernment : FactStatus) (decidesCityAndCountyPlanFormulation : FactStatus) :
    art53LowerLevelPlanDecisionAuthority.expected provincialPeopleGovernment decidesCityAndCountyPlanFormulation = .negated ↔ (provincialPeopleGovernment = .established ∧ decidesCityAndCountyPlanFormulation = .negated) := by
  cases provincialPeopleGovernment <;> cases decidesCityAndCountyPlanFormulation <;> decide

theorem art53_lower_level_plan_decision_authority_gate_undetermined_witness :
    art53LowerLevelPlanDecisionAuthority.expected .undetermined .established = .undetermined := by decide

theorem art53_lower_level_plan_decision_authority_provision_article : art53LowerLevelPlanDecisionAuthority.provision.article = .ordinary 53 := by decide

theorem art53_large_enterprise_emergency_plan_duty_states :
    art53LargeEnterpriseEmergencyPlanDuty.expected .established .established .established .established = .established ∧
    art53LargeEnterpriseEmergencyPlanDuty.expected .established .established .established .negated = .negated ∧
    art53LargeEnterpriseEmergencyPlanDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art53_large_enterprise_emergency_plan_duty_established_iff (largeEnergyEnterprise : FactStatus) (largeEnergyUser : FactStatus) (accordingToStateRules : FactStatus) (formulateOwnEmergencyPlan : FactStatus) :
    art53LargeEnterpriseEmergencyPlanDuty.expected largeEnergyEnterprise largeEnergyUser accordingToStateRules formulateOwnEmergencyPlan = .established ↔ (((largeEnergyEnterprise = .established ∨ largeEnergyUser = .established) ∧ accordingToStateRules = .established) ∧ formulateOwnEmergencyPlan = .established) := by
  cases largeEnergyEnterprise <;> cases largeEnergyUser <;> cases accordingToStateRules <;> cases formulateOwnEmergencyPlan <;> decide

theorem art53_large_enterprise_emergency_plan_duty_gate_undetermined_witness :
    art53LargeEnterpriseEmergencyPlanDuty.expected .established .established .undetermined .established = .undetermined ∧
    art53LargeEnterpriseEmergencyPlanDuty.expected .undetermined .established .established .established = .established ∧
    art53LargeEnterpriseEmergencyPlanDuty.expected .established .undetermined .established .established = .established ∧
    art53LargeEnterpriseEmergencyPlanDuty.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art53_large_enterprise_emergency_plan_duty_provision_article : art53LargeEnterpriseEmergencyPlanDuty.provision.article = .ordinary 53 := by decide

theorem art54_emergency_response_and_measures_authorisation_states :
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .established .established .established .established = .established ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .established .established .established .negated = .negated ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art54_emergency_response_and_measures_authorisation_gate_undetermined_witness :
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .undetermined .established .established .established = .undetermined ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .undetermined .established .established .established .established .established = .established ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .undetermined .established .established .established .established = .established ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .undetermined .undetermined .undetermined .established .established .established = .undetermined ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .established .undetermined .established .established = .undetermined ∧
    art54EmergencyResponseAndMeasuresAuthorisation.expected .established .established .established .established .undetermined .established = .undetermined := by decide

theorem art54_emergency_response_and_measures_authorisation_provision_article : art54EmergencyResponseAndMeasuresAuthorisation.provision.article = .ordinary 54 := by decide

theorem art54_termination_of_emergency_measures_duty_states :
    art54TerminationOfEmergencyMeasuresDuty.expected .established .established = .established ∧
    art54TerminationOfEmergencyMeasuresDuty.expected .established .negated = .negated ∧
    art54TerminationOfEmergencyMeasuresDuty.expected .established .undetermined = .undetermined := by decide

theorem art54_termination_of_emergency_measures_duty_established_iff (energyEmergencyStateEliminated : FactStatus) (timelyTerminateEmergencyMeasures : FactStatus) :
    art54TerminationOfEmergencyMeasuresDuty.expected energyEmergencyStateEliminated timelyTerminateEmergencyMeasures = .established ↔ (energyEmergencyStateEliminated = .established ∧ timelyTerminateEmergencyMeasures = .established) := by
  cases energyEmergencyStateEliminated <;> cases timelyTerminateEmergencyMeasures <;> decide

theorem art54_termination_of_emergency_measures_duty_negated_iff (energyEmergencyStateEliminated : FactStatus) (timelyTerminateEmergencyMeasures : FactStatus) :
    art54TerminationOfEmergencyMeasuresDuty.expected energyEmergencyStateEliminated timelyTerminateEmergencyMeasures = .negated ↔ (energyEmergencyStateEliminated = .established ∧ timelyTerminateEmergencyMeasures = .negated) := by
  cases energyEmergencyStateEliminated <;> cases timelyTerminateEmergencyMeasures <;> decide

theorem art54_termination_of_emergency_measures_duty_gate_undetermined_witness :
    art54TerminationOfEmergencyMeasuresDuty.expected .undetermined .established = .undetermined := by decide

theorem art54_termination_of_emergency_measures_duty_provision_article : art54TerminationOfEmergencyMeasuresDuty.provision.article = .ordinary 54 := by decide

theorem art55_emergency_obedience_duty_states :
    art55EmergencyObedienceDuty.expected .established .established .established .established .established .established .established .established = .established ∧
    art55EmergencyObedienceDuty.expected .established .established .established .established .established .established .established .negated = .negated ∧
    art55EmergencyObedienceDuty.expected .established .established .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art55_emergency_obedience_duty_gate_undetermined_witness :
    art55EmergencyObedienceDuty.expected .undetermined .established .established .established .established .established .established .established = .undetermined ∧
    art55EmergencyObedienceDuty.expected .established .undetermined .established .established .established .established .established .established = .established ∧
    art55EmergencyObedienceDuty.expected .established .established .undetermined .established .established .established .established .established = .established ∧
    art55EmergencyObedienceDuty.expected .established .established .established .undetermined .established .established .established .established = .established ∧
    art55EmergencyObedienceDuty.expected .undetermined .undetermined .undetermined .undetermined .established .established .established .established = .undetermined := by decide

theorem art55_emergency_obedience_duty_provision_article : art55EmergencyObedienceDuty.provision.article = .ordinary 55 := by decide

theorem art55_compensation_for_emergency_measures_states :
    art55CompensationForEmergencyMeasures.expected .established .established = .established ∧
    art55CompensationForEmergencyMeasures.expected .established .negated = .negated ∧
    art55CompensationForEmergencyMeasures.expected .established .undetermined = .undetermined := by decide

theorem art55_compensation_for_emergency_measures_established_iff (lossToUnitsOrIndividualsCausedByEmergencyMeasures : FactStatus) (governmentCompensatesAccordingToLaw : FactStatus) :
    art55CompensationForEmergencyMeasures.expected lossToUnitsOrIndividualsCausedByEmergencyMeasures governmentCompensatesAccordingToLaw = .established ↔ (lossToUnitsOrIndividualsCausedByEmergencyMeasures = .established ∧ governmentCompensatesAccordingToLaw = .established) := by
  cases lossToUnitsOrIndividualsCausedByEmergencyMeasures <;> cases governmentCompensatesAccordingToLaw <;> decide

theorem art55_compensation_for_emergency_measures_negated_iff (lossToUnitsOrIndividualsCausedByEmergencyMeasures : FactStatus) (governmentCompensatesAccordingToLaw : FactStatus) :
    art55CompensationForEmergencyMeasures.expected lossToUnitsOrIndividualsCausedByEmergencyMeasures governmentCompensatesAccordingToLaw = .negated ↔ (lossToUnitsOrIndividualsCausedByEmergencyMeasures = .established ∧ governmentCompensatesAccordingToLaw = .negated) := by
  cases lossToUnitsOrIndividualsCausedByEmergencyMeasures <;> cases governmentCompensatesAccordingToLaw <;> decide

theorem art55_compensation_for_emergency_measures_gate_undetermined_witness :
    art55CompensationForEmergencyMeasures.expected .undetermined .established = .undetermined := by decide

theorem art55_compensation_for_emergency_measures_provision_article : art55CompensationForEmergencyMeasures.provision.article = .ordinary 55 := by decide

theorem art57_innovation_planning_support_duty_states :
    art57InnovationPlanningSupportDuty.expected .established .established = .established ∧
    art57InnovationPlanningSupportDuty.expected .established .negated = .negated ∧
    art57InnovationPlanningSupportDuty.expected .established .undetermined = .undetermined := by decide

theorem art57_innovation_planning_support_duty_established_iff (energyTechnologyInnovation : FactStatus) (includedInKeySupportAreasOfNationalPlans : FactStatus) :
    art57InnovationPlanningSupportDuty.expected energyTechnologyInnovation includedInKeySupportAreasOfNationalPlans = .established ↔ (energyTechnologyInnovation = .established ∧ includedInKeySupportAreasOfNationalPlans = .established) := by
  cases energyTechnologyInnovation <;> cases includedInKeySupportAreasOfNationalPlans <;> decide

theorem art57_innovation_planning_support_duty_negated_iff (energyTechnologyInnovation : FactStatus) (includedInKeySupportAreasOfNationalPlans : FactStatus) :
    art57InnovationPlanningSupportDuty.expected energyTechnologyInnovation includedInKeySupportAreasOfNationalPlans = .negated ↔ (energyTechnologyInnovation = .established ∧ includedInKeySupportAreasOfNationalPlans = .negated) := by
  cases energyTechnologyInnovation <;> cases includedInKeySupportAreasOfNationalPlans <;> decide

theorem art57_innovation_planning_support_duty_gate_undetermined_witness :
    art57InnovationPlanningSupportDuty.expected .undetermined .established = .undetermined := by decide

theorem art57_innovation_planning_support_duty_provision_article : art57InnovationPlanningSupportDuty.provision.article = .ordinary 57 := by decide

theorem art63_supervision_and_law_enforcement_duty_states :
    art63SupervisionAndLawEnforcementDuty.expected .established .established .established .established = .established ∧
    art63SupervisionAndLawEnforcementDuty.expected .established .established .established .negated = .negated ∧
    art63SupervisionAndLawEnforcementDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art63_supervision_and_law_enforcement_duty_established_iff (countyLevelOrAboveEnergyAndOtherDepartments : FactStatus) (accordingToDivisionOfDuties : FactStatus) (strengthenSupervisionAndInspection : FactStatus) (promptlyInvestigateIllegalActs : FactStatus) :
    art63SupervisionAndLawEnforcementDuty.expected countyLevelOrAboveEnergyAndOtherDepartments accordingToDivisionOfDuties strengthenSupervisionAndInspection promptlyInvestigateIllegalActs = .established ↔ ((countyLevelOrAboveEnergyAndOtherDepartments = .established ∧ accordingToDivisionOfDuties = .established) ∧ (strengthenSupervisionAndInspection = .established ∧ promptlyInvestigateIllegalActs = .established)) := by
  cases countyLevelOrAboveEnergyAndOtherDepartments <;> cases accordingToDivisionOfDuties <;> cases strengthenSupervisionAndInspection <;> cases promptlyInvestigateIllegalActs <;> decide

theorem art63_supervision_and_law_enforcement_duty_gate_undetermined_witness :
    art63SupervisionAndLawEnforcementDuty.expected .established .undetermined .established .established = .undetermined ∧
    art63SupervisionAndLawEnforcementDuty.expected .undetermined .established .established .established = .undetermined ∧
    art63SupervisionAndLawEnforcementDuty.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art63_supervision_and_law_enforcement_duty_provision_article : art63SupervisionAndLawEnforcementDuty.provision.article = .ordinary 63 := by decide

theorem art64_supervision_measures_authorisation_states :
    art64SupervisionMeasuresAuthorisation.expected .established .established = .established ∧
    art64SupervisionMeasuresAuthorisation.expected .established .negated = .negated ∧
    art64SupervisionMeasuresAuthorisation.expected .established .undetermined = .undetermined := by decide

theorem art64_supervision_measures_authorisation_established_iff (performSupervisionDutiesAccordingToLawAndDivision : FactStatus) (mayTakeStatutorySupervisionMeasures : FactStatus) :
    art64SupervisionMeasuresAuthorisation.expected performSupervisionDutiesAccordingToLawAndDivision mayTakeStatutorySupervisionMeasures = .established ↔ (performSupervisionDutiesAccordingToLawAndDivision = .established ∧ mayTakeStatutorySupervisionMeasures = .established) := by
  cases performSupervisionDutiesAccordingToLawAndDivision <;> cases mayTakeStatutorySupervisionMeasures <;> decide

theorem art64_supervision_measures_authorisation_negated_iff (performSupervisionDutiesAccordingToLawAndDivision : FactStatus) (mayTakeStatutorySupervisionMeasures : FactStatus) :
    art64SupervisionMeasuresAuthorisation.expected performSupervisionDutiesAccordingToLawAndDivision mayTakeStatutorySupervisionMeasures = .negated ↔ (performSupervisionDutiesAccordingToLawAndDivision = .established ∧ mayTakeStatutorySupervisionMeasures = .negated) := by
  cases performSupervisionDutiesAccordingToLawAndDivision <;> cases mayTakeStatutorySupervisionMeasures <;> decide

theorem art64_supervision_measures_authorisation_gate_undetermined_witness :
    art64SupervisionMeasuresAuthorisation.expected .undetermined .established = .undetermined := by decide

theorem art64_supervision_measures_authorisation_provision_article : art64SupervisionMeasuresAuthorisation.provision.article = .ordinary 64 := by decide

theorem art64_inspected_party_cooperation_and_non_obstruction_states :
    (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .established).1 = .established ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .established).2 = .established ∧
    (art64InspectedPartyCooperationAndNonObstruction.expected .established .negated .established).1 = .negated ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .established .negated .established).2 = .established ∧
    (art64InspectedPartyCooperationAndNonObstruction.expected .established .undetermined .established).1 = .undetermined ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .established .undetermined .established).2 = .established ∧
    (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .undetermined).1 = .established ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art64_inspected_party_cooperation_and_non_obstruction_components_distinct :
    (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .negated).1 = .established ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .established .established .negated).2 = .negated := by decide

theorem art64_inspected_party_cooperation_and_non_obstruction_gate_undetermined_witness :
    (art64InspectedPartyCooperationAndNonObstruction.expected .undetermined .established .established).1 = .undetermined ∧ (art64InspectedPartyCooperationAndNonObstruction.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art64_inspected_party_cooperation_and_non_obstruction_provision_article : art64InspectedPartyCooperationAndNonObstruction.provision.article = .ordinary 64 := by decide

theorem art64_confidentiality_duty_states :
    art64ConfidentialityDuty.expected .established .established .established .established .established = .established ∧
    art64ConfidentialityDuty.expected .established .established .established .established .negated = .negated ∧
    art64ConfidentialityDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art64_confidentiality_duty_gate_undetermined_witness :
    art64ConfidentialityDuty.expected .established .undetermined .established .established .established = .established ∧
    art64ConfidentialityDuty.expected .established .established .established .undetermined .established = .established ∧
    art64ConfidentialityDuty.expected .established .established .undetermined .established .established = .established ∧
    art64ConfidentialityDuty.expected .undetermined .established .established .established .established = .established ∧
    art64ConfidentialityDuty.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art64_confidentiality_duty_provision_article : art64ConfidentialityDuty.provision.article = .ordinary 64 := by decide

end CnLaw.Semantics.Ecology.Energy.ReserveEmergencyAndSupervision
