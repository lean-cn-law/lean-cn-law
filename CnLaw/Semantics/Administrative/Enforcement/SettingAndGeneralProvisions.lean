import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政强制法》第1—17条 · 总则、行政强制的设定与实施一般规定
2011-06-30 第十一届全国人民代表大会常务委员会第二十一次会议通过，2012-01-01 施行，
共 7 章 71 条。版别键取通过日 2011-06-30，与 corpus/national/cn_04_057/source.json
（edition 2011-06-30、effective 2012-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；本区间条号自
2012 年施行以来未修正、无位移，无旧版条号陷阱。官方法条全文（国家法律法规数据库
flk.npc.gov.cn、中国人大网现行有效文本）与仓库固定镜像 CnLawNational.N.Administrative.S057
（i_0—i_31 对应 s_1—s_17，32 款规范节点／36 条逐字引文）及
corpus/national/cn_04_057/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块按 article_dedup_index --lookup 落入既有唯一权威目录
CnLaw/Semantics/Administrative/Enforcement，覆盖第一章总则第1—8条、第二章行政强制的
种类和设定第9—15条、第三章行政强制措施实施程序第一节一般规定第16—17条共17个此前
未登记的条文：适用范围与两类法定例外、法定原则与适当原则及禁止规范、陈述申辩与救济
赔偿权利、行政强制措施种类与执行方式、法律与行政法规与地方性法规的设定权配置、
扩大规定禁止与但书、起草听证论证与说明义务、设定机关与实施机关评价、意见建议与反馈、
实施机关与执法人员资格、委托禁止与相对集中处罚权衔接。同法既有登记分片覆盖
第37、43、51、61条，在审语义模块 PR 覆盖第18、24、25条，已合并模块覆盖第19、20、
39、40条，本专题区间与之零重叠；第18—71条不在本专题范围。第1条立法目的与第6条
教育与强制相结合属纯宣示性、倡导性条款，不立语义模型。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外与但书以独立门控表达，
授权、批准、认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，
范围外保持未定。第2条法定情形与主体、第3条突发事件类型与有关法律行政法规、第4条法定
权限范围条件程序、第5条适当与非强制手段、第8条依法救济与损害赔偿、第9条与第12条
开放列举种类与方式、第10条与第11条条文转致与排除范围、第14条听证论证形式、第15条
定期适时与适当方式、第16条情节显著轻微与没有明显社会危害、第17条法定职权范围与
具备资格等开放列举、开放概念与转致内容均由外部核定；本模块不硬编码天数、金额、比例或
周期，不以裸 Nat 表达日期，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
镜像 i_13#1 引文止于引导句冒号，五项列举文字见规范节点 rule 字段并在 externalFacts
与双语映射披露，不虚构镜像不存在的引文字句。
-/

namespace CnLaw.Semantics.Administrative.Enforcement.SettingAndGeneralProvisions
open CnLaw CnLaw.Organization

/-- 本法所称行政强制，包括行政强制措施和行政强制执行。 -/
@[legal_model] def art2DefinitionOfAdministrativeCoercion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 2) "1"
       "本法所称行政强制，包括行政强制措施和行政强制执行。"
     methods := [.literal, .systematic]
     conclusion := "本法所称行政强制，包括行政强制措施和行政强制执行。"
     scopeNote := "「包括……和……」为定义性开放列举，以行政强制措施与行政强制执行作 established 主导择一析取，不建有限枚举、不臆断穷尽；两者外延由第2条第二款与第三款各自的定义条文核定，术语相对性限定本条第一款，范围外保持未定。"
     externalFacts := ["行政强制措施", "行政强制执行"] },
   fun administrativeCoercionMeasures administrativeCoercionExecution => (administrativeCoercionMeasures).or (administrativeCoercionExecution)⟩

/-- 行政强制措施，是指行政机关在行政管理过程中，为制止违法行为、防止证据损毁、避免危害发生、控制危险扩大等情形，依法对公民的人身自由实施暂时性限制，或者对公民、法人或者其他组织的财物实施暂时性控制的行为。 -/
@[legal_model] def art2DefinitionOfCoercionMeasures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 2) "2"
       "行政强制措施，是指行政机关在行政管理过程中，为制止违法行为、防止证据损毁、避免危害发生、控制危险扩大等情形，依法对公民的人身自由实施暂时性限制，或者对公民、法人或者其他组织的财物实施暂时性控制的行为。"
     methods := [.literal, .systematic]
     conclusion := "行政强制措施，是指行政机关在行政管理过程中，为制止违法行为、防止证据损毁、避免危害发生、控制危险扩大等情形，依法对公民的人身自由实施暂时性限制，或者对公民、法人或者其他组织的财物实施暂时性控制的行为。"
     scopeNote := "以行政机关在行政管理过程中为必要条失败关闭门控，依法对人身自由暂时性限制或者对财物暂时性控制作 established 主导择一析取；「为制止违法行为、防止证据损毁、避免危害发生、控制危险扩大等情形」为开放列举目的与「依法」转致由外部核定，不臆断情形清单、不把定义编码为授权或义务，术语相对性限定本条第二款。"
     externalFacts := ["在行政管理过程中", "为制止违法行为、防止证据损毁、避免危害发生、控制危险扩大等情形", "对公民的人身自由实施暂时性限制", "对财物的暂时性控制"] },
   fun inAdministrativeManagementProcess temporaryRestrictionOnPersonalFreedom temporaryControlOfProperty => if inAdministrativeManagementProcess = .established then (temporaryRestrictionOnPersonalFreedom).or (temporaryControlOfProperty) else .undetermined⟩

/-- 行政强制执行，是指行政机关或者行政机关申请人民法院，对不履行行政决定的公民、法人或者其他组织，依法强制履行义务的行为。 -/
@[legal_model] def art2DefinitionOfCoercionExecution : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 2) "3"
       "行政强制执行，是指行政机关或者行政机关申请人民法院，对不履行行政决定的公民、法人或者其他组织，依法强制履行义务的行为。"
     methods := [.literal, .systematic]
     conclusion := "行政强制执行，是指行政机关或者行政机关申请人民法院，对不履行行政决定的公民、法人或者其他组织，依法强制履行义务的行为。"
     scopeNote := "以不履行行政决定与行政机关或者行政机关申请人民法院两项合取为失败关闭门控，「依法强制履行义务」为定义性结论；主体择一为开放列举由外部核定，不建有限枚举、不臆造执行方式（第12条另定），术语相对性限定本条第三款。"
     externalFacts := ["对不履行行政决定的公民、法人或者其他组织", "行政机关或者行政机关申请人民法院", "依法强制履行义务"] },
   fun nonPerformanceOfAdministrativeDecision byAdministrativeAgencyOrCourtApplication compelledPerformanceOfDuty => if (nonPerformanceOfAdministrativeDecision).and (byAdministrativeAgencyOrCourtApplication) = .established then compelledPerformanceOfDuty else .undetermined⟩

/-- 行政强制的设定和实施，适用本法。 -/
@[legal_model] def art3ScopeOfApplication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 3) "1"
       "行政强制的设定和实施，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "行政强制的设定和实施，适用本法。"
     scopeNote := "「适用本法」为适用范围的羁束规则，以行政强制的设定和实施为必要条失败关闭门控；本条第二款、第三款的法定例外另立独立门控，不以 .not 倒置本款一般规则、不以例外否定适用范围，术语相对性限定本条第一款。"
     externalFacts := ["行政强制的设定和实施", "适用本法"] },
   fun settingOrImplementationOfAdministrativeCoercion appliesThisLaw => if settingOrImplementationOfAdministrativeCoercion = .established then appliesThisLaw else .undetermined⟩

/-- 发生或者即将发生自然灾害、事故灾难、公共卫生事件或者社会安全事件等突发事件，行政机关采取应急措施或者临时措施，依照有关法律、行政法规的规定执行。 -/
@[legal_model] def art3EmergencyMeasuresException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 3) "2"
       "发生或者即将发生自然灾害、事故灾难、公共卫生事件或者社会安全事件等突发事件，行政机关采取应急措施或者临时措施，依照有关法律、行政法规的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "发生或者即将发生自然灾害、事故灾难、公共卫生事件或者社会安全事件等突发事件，行政机关采取应急措施或者临时措施，依照有关法律、行政法规的规定执行。"
     scopeNote := "以发生或者即将发生突发事件与采取应急措施或者临时措施两项合取为法定例外的独立失败关闭门控，「依照有关法律、行政法规的规定执行」为转致由外部核定；突发事件类型与「有关法律、行政法规」为开放列举，不建有限枚举、不臆造应急程序或期限，例外作恒等表达不以 .not 倒置、不否定第1款适用范围，术语相对性限定本条第二款。"
     externalFacts := ["发生或者即将发生自然灾害、事故灾难、公共卫生事件或者社会安全事件等突发事件", "采取应急措施或者临时措施", "依照有关法律、行政法规的规定执行"] },
   fun emergencyEventOccurringOrImminent emergencyOrTemporaryMeasuresTaken executedAccordingToRelevantLawsAndRegulations => if (emergencyEventOccurringOrImminent).and (emergencyOrTemporaryMeasuresTaken) = .established then executedAccordingToRelevantLawsAndRegulations else .undetermined⟩

/-- 行政机关采取金融业审慎监管措施、进出境货物强制性技术监控措施，依照有关法律、行政法规的规定执行。 -/
@[legal_model] def art3SpecialSupervisionMeasuresException : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 3) "3"
       "行政机关采取金融业审慎监管措施、进出境货物强制性技术监控措施，依照有关法律、行政法规的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "行政机关采取金融业审慎监管措施、进出境货物强制性技术监控措施，依照有关法律、行政法规的规定执行。"
     scopeNote := "以采取金融业审慎监管措施、进出境货物强制性技术监控措施为法定例外的独立失败关闭门控，「依照有关法律、行政法规的规定执行」为转致由外部核定；两类措施为开放列举由外部核定、不建有限枚举，例外作恒等表达不以 .not 倒置，术语相对性限定本条第三款。"
     externalFacts := ["金融业审慎监管措施", "进出境货物强制性技术监控措施", "依照有关法律、行政法规的规定执行"] },
   fun financialPrudentialSupervisionOrBorderTechnicalMonitoring executedAccordingToRelevantLawsAndRegulations => if financialPrudentialSupervisionOrBorderTechnicalMonitoring = .established then executedAccordingToRelevantLawsAndRegulations else .undetermined⟩

/-- 行政强制的设定和实施，应当依照法定的权限、范围、条件和程序。 -/
@[legal_model] def art4StatutoryPrincipleDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 4) "1"
       "行政强制的设定和实施，应当依照法定的权限、范围、条件和程序。"
     methods := [.literal, .systematic]
     conclusion := "行政强制的设定和实施，应当依照法定的权限、范围、条件和程序。"
     scopeNote := "「应当」为羁束义务，以行政强制的设定和实施为必要条失败关闭门控，法定权限、范围、条件、程序四项并列合取、由 negated 主导；「法定」为转致由外部核定，不臆造权限清单、不把羁束义务弱化为可以，术语相对性限定本条。"
     externalFacts := ["法定的权限", "法定的范围", "法定的条件", "法定的程序"] },
   fun settingOrImplementation statutoryAuthority statutoryScope statutoryConditions statutoryProcedures => if settingOrImplementation = .established then ((statutoryAuthority).and (statutoryScope)).and ((statutoryConditions).and (statutoryProcedures)) else .undetermined⟩

/-- 行政强制的设定和实施，应当适当。 -/
@[legal_model] def art5AppropriatenessDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 5) "1"
       "行政强制的设定和实施，应当适当。"
     methods := [.literal, .systematic]
     conclusion := "行政强制的设定和实施，应当适当。"
     scopeNote := "「应当适当」为羁束义务，以行政强制的设定和实施为必要条失败关闭门控；「适当」为开放概念由外部核定，不臆造比例标准或审查基准，与同款后段禁止规范分列、不互推，术语相对性限定本条第一款前段。"
     externalFacts := ["行政强制的设定和实施", "应当适当"] },
   fun settingOrImplementation appropriateness => if settingOrImplementation = .established then appropriateness else .undetermined⟩

/-- 采用非强制手段可以达到行政管理目的的，不得设定和实施行政强制。 -/
@[legal_model] def art5ProhibitionWhenNonCoerciveMeansSuffice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 5) "1"
       "采用非强制手段可以达到行政管理目的的，不得设定和实施行政强制。"
     methods := [.literal, .systematic]
     conclusion := "采用非强制手段可以达到行政管理目的的，不得设定和实施行政强制。"
     scopeNote := "「不得设定和实施行政强制」为禁止规范，作以采用非强制手段可以达到行政管理目的这一被禁止前提 established 为触发的恒等映射，established 事实→established 禁止成立，不以 .not 倒置含义；「非强制手段」「可以达到行政管理目的」由外部核定，禁止仅及于设定和实施行政强制、不外推为处罚或无效，范围外保持未定，术语相对性限定本条第一款后段。"
     externalFacts := ["采用非强制手段可以达到行政管理目的", "不得设定和实施行政强制"] },
   fun nonCoerciveMeansAchievesAdministrativePurpose prohibitionOnSettingAndImplementingCoercionEstablished => if nonCoerciveMeansAchievesAdministrativePurpose = .established then prohibitionOnSettingAndImplementingCoercionEstablished else .undetermined⟩

/-- 行政机关及其工作人员不得利用行政强制权为单位或者个人谋取利益。 -/
@[legal_model] def art7ProhibitionOnSeekingGainByCoercionPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 7) "1"
       "行政机关及其工作人员不得利用行政强制权为单位或者个人谋取利益。"
     methods := [.literal, .systematic]
     conclusion := "行政机关及其工作人员不得利用行政强制权为单位或者个人谋取利益。"
     scopeNote := "「不得利用行政强制权为单位或者个人谋取利益」为禁止规范，作以该被禁止事实 established 为触发的恒等映射，不以 .not 倒置；主体限于行政机关及其工作人员，「谋取利益」由外部核定，禁止不外推为罚则或行为无效，范围外保持未定，术语相对性限定本条。"
     externalFacts := ["行政机关及其工作人员", "利用行政强制权为单位或者个人谋取利益"] },
   fun usesCoercionPowerForUnitOrIndividualGain prohibitionOnSeekingGainEstablished => if usesCoercionPowerForUnitOrIndividualGain = .established then prohibitionOnSeekingGainEstablished else .undetermined⟩

/-- 公民、法人或者其他组织对行政机关实施行政强制，享有陈述权、申辩权；有权依法申请行政复议或者提起行政诉讼；因行政机关违法实施行政强制受到损害的，有权依法要求赔偿。 -/
@[legal_model] def art8RightsOfStatementDefenseReconsiderationAndCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 8) "1"
       "公民、法人或者其他组织对行政机关实施行政强制，享有陈述权、申辩权；有权依法申请行政复议或者提起行政诉讼；因行政机关违法实施行政强制受到损害的，有权依法要求赔偿。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织对行政机关实施行政强制，享有陈述权、申辩权；有权依法申请行政复议或者提起行政诉讼；因行政机关违法实施行政强制受到损害的，有权依法要求赔偿。"
     scopeNote := "以公民、法人或者其他组织对行政机关实施行政强制为必要条失败关闭门控，陈述权申辩权、依法申请行政复议或者提起行政诉讼、因违法实施行政强制受到损害依法要求赔偿三项权利并列合取、由 negated 主导；「依法」与「违法实施行政强制」「受到损害」为转致与开放概念由外部核定，不臆造救济期限或赔偿标准，权利不编码为义务，术语相对性限定本条第一款。"
     externalFacts := ["享有陈述权、申辩权", "有权依法申请行政复议或者提起行政诉讼", "因行政机关违法实施行政强制受到损害的，有权依法要求赔偿"] },
   fun citizenLegalPersonOrOtherOrganizationSubjectToCoercion rightToStatementAndDefense rightToReconsiderationOrAdministrativeLawsuit rightToCompensationForUnlawfulCoercion => if citizenLegalPersonOrOtherOrganizationSubjectToCoercion = .established then ((rightToStatementAndDefense).and (rightToReconsiderationOrAdministrativeLawsuit)).and (rightToCompensationForUnlawfulCoercion) else .undetermined⟩

/-- 公民、法人或者其他组织因人民法院在强制执行中有违法行为或者扩大强制执行范围受到损害的，有权依法要求赔偿。 -/
@[legal_model] def art8CompensationForCourtEnforcementDamage : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 8) "2"
       "公民、法人或者其他组织因人民法院在强制执行中有违法行为或者扩大强制执行范围受到损害的，有权依法要求赔偿。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织因人民法院在强制执行中有违法行为或者扩大强制执行范围受到损害的，有权依法要求赔偿。"
     scopeNote := "以因人民法院在强制执行中有违法行为或者扩大强制执行范围受到损害作择一析取事实为必要条失败关闭门控，「有权依法要求赔偿」为权利性规范非义务；「依法」与损害认定为转致与开放概念由外部核定，不臆造赔偿程序或数额，与本条第一款行政机关实施场域按主体相对性分列，术语相对性限定本条第二款。"
     externalFacts := ["人民法院在强制执行中有违法行为或者扩大强制执行范围", "受到损害", "有权依法要求赔偿"] },
   fun damageFromUnlawfulActOrExpandedScopeInCourtEnforcement rightToCompensationAccordingToLaw => if damageFromUnlawfulActOrExpandedScopeInCourtEnforcement = .established then rightToCompensationAccordingToLaw else .undetermined⟩

/-- 行政强制措施的种类： -/
@[legal_model] def art9CategoriesOfCoercionMeasures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 9) "1"
       "行政强制措施的种类："
     methods := [.literal, .systematic]
     conclusion := "行政强制措施的种类："
     scopeNote := "「行政强制措施的种类」为定义性开放列举，以限制公民人身自由、查封场所设施或者财物、扣押财物、冻结存款汇款及其他行政强制措施作 established 主导择一析取、不建有限枚举、不臆断穷尽；镜像引文止于引导句冒号，五项列举文字见规范节点 rule 字段并在 externalFacts 与双语映射披露，本模型不虚构镜像不存在的引文字句，术语相对性限定本条。"
     externalFacts := ["限制公民人身自由", "查封场所、设施或者财物", "扣押财物", "冻结存款、汇款", "其他行政强制措施"] },
   fun restrictionOfPersonalFreedom sealingOfPlacesFacilitiesOrProperty seizureOfProperty freezingOfDepositsOrRemittances otherCoercionMeasuresDeterminedExternally => ((((restrictionOfPersonalFreedom).or (sealingOfPlacesFacilitiesOrProperty)).or (seizureOfProperty)).or (freezingOfDepositsOrRemittances)).or (otherCoercionMeasuresDeterminedExternally)⟩

/-- 行政强制措施由法律设定。 -/
@[legal_model] def art10SettingOfMeasuresByLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 10) "1"
       "行政强制措施由法律设定。"
     methods := [.literal, .systematic]
     conclusion := "行政强制措施由法律设定。"
     scopeNote := "「由法律设定」为设定权归属的羁束规则，以法律设定为必要条失败关闭门控；不作 .not 倒置，不把法律设定权编码为禁止其他位阶设定的推论（第10条第二至四款另立门控），不臆造法律名称或设定程序，术语相对性限定本条第一款。"
     externalFacts := ["行政强制措施", "由法律设定"] },
   fun setByLaw settingPowerOfAdministrativeCoercionMeasuresEstablished => if setByLaw = .established then settingPowerOfAdministrativeCoercionMeasuresEstablished else .undetermined⟩

/-- 尚未制定法律，且属于国务院行政管理职权事项的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。 -/
@[legal_model] def art10AdministrativeRegulationSettingPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 10) "2"
       "尚未制定法律，且属于国务院行政管理职权事项的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "尚未制定法律，且属于国务院行政管理职权事项的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。"
     scopeNote := "「可以设定」为裁量授权非羁束义务，以尚未制定法律、属于国务院行政管理职权事项、排除本法第九条第一项第四项和应当由法律规定的行政强制措施三项合取为失败关闭门控；「其他行政强制措施」与排除范围属开放列举与条文转致由外部核定，不臆造措施种类、不把授权编码为义务，门控未获确证时返回未定不越级，术语相对性限定本条第二款。"
     externalFacts := ["尚未制定法律", "属于国务院行政管理职权事项", "除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外", "可以设定其他行政强制措施"] },
   fun noLawEnacted matterWithinStateCouncilAdministrativeAuthority excludesItemsOneFourAndThoseReservedByLaw maySetOtherCoercionMeasures => if ((noLawEnacted).and (matterWithinStateCouncilAdministrativeAuthority)).and (excludesItemsOneFourAndThoseReservedByLaw) = .established then maySetOtherCoercionMeasures else .undetermined⟩

/-- 尚未制定法律、行政法规，且属于地方性事务的，地方性法规可以设定本法第九条第二项、第三项的行政强制措施。 -/
@[legal_model] def art10LocalRegulationSettingPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 10) "3"
       "尚未制定法律、行政法规，且属于地方性事务的，地方性法规可以设定本法第九条第二项、第三项的行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "尚未制定法律、行政法规，且属于地方性事务的，地方性法规可以设定本法第九条第二项、第三项的行政强制措施。"
     scopeNote := "「可以设定」为裁量授权非羁束义务，以尚未制定法律行政法规与属于地方性事务两项合取为失败关闭门控；「本法第九条第二项、第三项」为条文转致由外部核定，不臆造措施种类、不把授权编码为义务、不推断地方性法规可设定其他种类的措施，术语相对性限定本条第三款。"
     externalFacts := ["尚未制定法律、行政法规", "属于地方性事务", "可以设定本法第九条第二项、第三项的行政强制措施"] },
   fun noLawOrAdministrativeRegulation matterOfLocalNature maySetItemsTwoAndThree => if (noLawOrAdministrativeRegulation).and (matterOfLocalNature) = .established then maySetItemsTwoAndThree else .undetermined⟩

/-- 法律、法规以外的其他规范性文件不得设定行政强制措施。 -/
@[legal_model] def art10ProhibitionOnOtherNormativeDocuments : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 10) "4"
       "法律、法规以外的其他规范性文件不得设定行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "法律、法规以外的其他规范性文件不得设定行政强制措施。"
     scopeNote := "「不得设定行政强制措施」为禁止规范，作以法律、法规以外的其他规范性文件这一主体事实 established 为触发的恒等映射，不以 .not 倒置；「法律、法规以外的其他规范性文件」由外部核定，禁止仅及于设定行政强制措施、不外推为罚则或文件无效，范围外保持未定，术语相对性限定本条第四款。"
     externalFacts := ["法律、法规以外的其他规范性文件", "不得设定行政强制措施"] },
   fun normativeDocumentOtherThanLawsAndRegulations prohibitionOnSettingMeasuresEstablished => if normativeDocumentOtherThanLawsAndRegulations = .established then prohibitionOnSettingMeasuresEstablished else .undetermined⟩

/-- 法律对行政强制措施的对象、条件、种类作了规定的，行政法规、地方性法规不得作出扩大规定。 -/
@[legal_model] def art11ProhibitionOnExpansionByRegulations : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 11) "1"
       "法律对行政强制措施的对象、条件、种类作了规定的，行政法规、地方性法规不得作出扩大规定。"
     methods := [.literal, .systematic]
     conclusion := "法律对行政强制措施的对象、条件、种类作了规定的，行政法规、地方性法规不得作出扩大规定。"
     scopeNote := "「不得作出扩大规定」为禁止规范，以法律对行政强制措施的对象条件种类作了规定与行政法规、地方性法规主体两项合取为失败关闭门控，作 established 触发的恒等映射不以 .not 倒置；「扩大规定」由外部核定，不臆造扩大认定标准，禁止仅及于扩大规定本身、不外推为法规整体无效，术语相对性限定本条第一款。"
     externalFacts := ["法律对行政强制措施的对象、条件、种类作了规定", "行政法规、地方性法规", "不得作出扩大规定"] },
   fun lawPrescribesObjectConditionAndKind administrativeOrLocalRegulation prohibitionOnExpandingProvisionsEstablished => if (lawPrescribesObjectConditionAndKind).and (administrativeOrLocalRegulation) = .established then prohibitionOnExpandingProvisionsEstablished else .undetermined⟩

/-- 法律中未设定行政强制措施的，行政法规、地方性法规不得设定行政强制措施。但是，法律规定特定事项由行政法规规定具体管理措施的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。 -/
@[legal_model] def art11NoSettingWithoutLawAndButSentence : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 11) "2"
       "法律中未设定行政强制措施的，行政法规、地方性法规不得设定行政强制措施。但是，法律规定特定事项由行政法规规定具体管理措施的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "法律中未设定行政强制措施的，行政法规、地方性法规不得设定行政强制措施。但是，法律规定特定事项由行政法规规定具体管理措施的，行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施。"
     scopeNote := "两分量逐分量锁死：第一分量为禁止规范，以法律中未设定行政强制措施为必要条失败关闭门控，作 established 触发的恒等映射不以 .not 倒置；第二分量为「但是」但书的独立门控，以法律规定特定事项由行政法规规定具体管理措施与排除本法第九条第一项第四项和应当由法律规定的行政强制措施两项合取，触发行政法规「可以设定」的裁量授权但书，例外不否定第一分量的一般规则、不以 .not 倒置。「特定事项」「具体管理措施」为转致与开放概念由外部核定，术语相对性限定本条第二款。"
     externalFacts := ["法律中未设定行政强制措施", "行政法规、地方性法规不得设定行政强制措施", "法律规定特定事项由行政法规规定具体管理措施", "行政法规可以设定除本法第九条第一项、第四项和应当由法律规定的行政强制措施以外的其他行政强制措施"] },
   fun lawHasNoCoercionMeasure lawAssignsSpecificMattersToAdministrativeRegulation excludesItemsOneFourAndThoseReservedByLaw prohibitionOnSettingByRegulationsEstablished maySetOtherCoercionMeasuresUnderButSentence => (if lawHasNoCoercionMeasure = .established then prohibitionOnSettingByRegulationsEstablished else .undetermined, if (lawAssignsSpecificMattersToAdministrativeRegulation).and (excludesItemsOneFourAndThoseReservedByLaw) = .established then maySetOtherCoercionMeasuresUnderButSentence else .undetermined)⟩

/-- 行政强制执行的方式：（一）加处罚款或者滞纳金；（二）划拨存款、汇款；（三）拍卖或者依法处理查封、扣押的场所、设施或者财物；（四）排除妨碍、恢复原状；（五）代履行；（六）其他强制执行方式。 -/
@[legal_model] def art12ModesOfCoercionExecution : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 12) "1"
       "行政强制执行的方式：（一）加处罚款或者滞纳金；（二）划拨存款、汇款；（三）拍卖或者依法处理查封、扣押的场所、设施或者财物；（四）排除妨碍、恢复原状；（五）代履行；（六）其他强制执行方式。"
     methods := [.literal, .systematic]
     conclusion := "行政强制执行的方式：（一）加处罚款或者滞纳金；（二）划拨存款、汇款；（三）拍卖或者依法处理查封、扣押的场所、设施或者财物；（四）排除妨碍、恢复原状；（五）代履行；（六）其他强制执行方式。"
     scopeNote := "「行政强制执行的方式」为定义性开放列举，以加处罚款或者滞纳金、划拨存款汇款、拍卖或者依法处理查封扣押的场所设施或者财物、排除妨碍恢复原状、代履行及其他强制执行方式作 established 主导择一析取、不建有限枚举、不臆断穷尽；「依法处理」「其他强制执行方式」由外部核定，本模型只固定定义性列举，与第13条设定权规范分列，术语相对性限定本条。"
     externalFacts := ["加处罚款或者滞纳金", "划拨存款、汇款", "拍卖或者依法处理查封、扣押的场所、设施或者财物", "排除妨碍、恢复原状", "代履行", "其他强制执行方式"] },
   fun additionalFineOrLateFee transferOfDepositsOrRemittances auctionOrDisposalOfSealedProperty removalOfObstructionOrRestoration substitutedPerformance otherExecutionModesDeterminedExternally => (((((additionalFineOrLateFee).or (transferOfDepositsOrRemittances)).or (auctionOrDisposalOfSealedProperty)).or (removalOfObstructionOrRestoration)).or (substitutedPerformance)).or (otherExecutionModesDeterminedExternally)⟩

/-- 行政强制执行由法律设定。 -/
@[legal_model] def art13SettingOfExecutionByLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 13) "1"
       "行政强制执行由法律设定。"
     methods := [.literal, .systematic]
     conclusion := "行政强制执行由法律设定。"
     scopeNote := "「由法律设定」为设定权归属的羁束规则，以法律设定为必要条失败关闭门控；不作 .not 倒置、不臆造法律名称，与第10条第一款行政强制措施的设定权按客体相对性分列，术语相对性限定本条第一款。"
     externalFacts := ["行政强制执行", "由法律设定"] },
   fun setByLaw settingPowerOfAdministrativeCoercionExecutionEstablished => if setByLaw = .established then settingPowerOfAdministrativeCoercionExecutionEstablished else .undetermined⟩

/-- 法律没有规定行政机关强制执行的，作出行政决定的行政机关应当申请人民法院强制执行。 -/
@[legal_model] def art13ApplicationToCourtWhenAgencyLacksEnforcementPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 13) "2"
       "法律没有规定行政机关强制执行的，作出行政决定的行政机关应当申请人民法院强制执行。"
     methods := [.literal, .systematic]
     conclusion := "法律没有规定行政机关强制执行的，作出行政决定的行政机关应当申请人民法院强制执行。"
     scopeNote := "「应当申请人民法院强制执行」为羁束义务，以法律没有规定行政机关强制执行与作出行政决定的行政机关两项合取为失败关闭门控；申请条件与程序为转致由外部核定，不臆造期限或材料，不把羁束义务弱化为可以，术语相对性限定本条第二款。"
     externalFacts := ["法律没有规定行政机关强制执行", "作出行政决定的行政机关", "应当申请人民法院强制执行"] },
   fun lawDoesNotGrantAgencyEnforcement agencyMakingAdministrativeDecision shallApplyToPeoplesCourtForEnforcement => if (lawDoesNotGrantAgencyEnforcement).and (agencyMakingAdministrativeDecision) = .established then shallApplyToPeoplesCourtForEnforcement else .undetermined⟩

/-- 起草法律草案、法规草案，拟设定行政强制的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政强制的必要性、可能产生的影响以及听取和采纳意见的情况。 -/
@[legal_model] def art14DraftingHearingAndExplanationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 14) "1"
       "起草法律草案、法规草案，拟设定行政强制的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政强制的必要性、可能产生的影响以及听取和采纳意见的情况。"
     methods := [.literal, .systematic]
     conclusion := "起草法律草案、法规草案，拟设定行政强制的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政强制的必要性、可能产生的影响以及听取和采纳意见的情况。"
     scopeNote := "「应当」为羁束义务，以起草法律草案、法规草案拟设定行政强制为必要条失败关闭门控，采取听证会论证会等形式听取意见与向制定机关说明必要性影响及意见采纳情况两项并列合取、由 negated 主导；「等形式」「必要性」「可能产生的影响」为开放列举与开放概念由外部核定，不臆造听证程序或说明格式，术语相对性限定本条。"
     externalFacts := ["起草法律草案、法规草案，拟设定行政强制", "采取听证会、论证会等形式听取意见", "向制定机关说明设定该行政强制的必要性、可能产生的影响以及听取和采纳意见的情况"] },
   fun draftingLawOrRegulationWithIntendedCoercion hearingOrDeliberationFormsToCollectOpinions explainsNecessityImpactAndOpinionsToEnactingAuthority => if draftingLawOrRegulationWithIntendedCoercion = .established then (hearingOrDeliberationFormsToCollectOpinions).and (explainsNecessityImpactAndOpinionsToEnactingAuthority) else .undetermined⟩

/-- 行政强制的设定机关应当定期对其设定的行政强制进行评价，并对不适当的行政强制及时予以修改或者废止。 -/
@[legal_model] def art15SettingAuthorityEvaluationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 15) "1"
       "行政强制的设定机关应当定期对其设定的行政强制进行评价，并对不适当的行政强制及时予以修改或者废止。"
     methods := [.literal, .systematic]
     conclusion := "行政强制的设定机关应当定期对其设定的行政强制进行评价，并对不适当的行政强制及时予以修改或者废止。"
     scopeNote := "「应当」为羁束义务，以行政强制的设定机关为必要条失败关闭门控，定期评价与对不适当的行政强制及时修改或者废止两项并列合取、由 negated 主导；「定期」「及时」「不适当」为开放概念由外部核定，不硬编码周期或天数、不以裸 Nat 表达日期，与第二款实施机关的「可以」评价按主体相对性分列，术语相对性限定本条第一款。"
     externalFacts := ["行政强制的设定机关", "定期对其设定的行政强制进行评价", "对不适当的行政强制及时予以修改或者废止"] },
   fun settingAuthorityOfCoercion periodicallyEvaluatesItsSetCoercion timelyAmendsOrRepealsInappropriateCoercion => if settingAuthorityOfCoercion = .established then (periodicallyEvaluatesItsSetCoercion).and (timelyAmendsOrRepealsInappropriateCoercion) else .undetermined⟩

/-- 行政强制的实施机关可以对已设定的行政强制的实施情况及存在的必要性适时进行评价，并将意见报告该行政强制的设定机关。 -/
@[legal_model] def art15ImplementingAuthorityMayEvaluate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 15) "2"
       "行政强制的实施机关可以对已设定的行政强制的实施情况及存在的必要性适时进行评价，并将意见报告该行政强制的设定机关。"
     methods := [.literal, .systematic]
     conclusion := "行政强制的实施机关可以对已设定的行政强制的实施情况及存在的必要性适时进行评价，并将意见报告该行政强制的设定机关。"
     scopeNote := "「可以……评价」为裁量授权非羁束义务，以行政强制的实施机关为必要条失败关闭门控，并将意见报告设定机关并列；「适时」「存在的必要性」为开放概念由外部核定，不硬编码周期或天数，不把授权编码为义务、不与第一款设定机关的羁束评价义务互推，术语相对性限定本条第二款。"
     externalFacts := ["行政强制的实施机关", "可以对已设定的行政强制的实施情况及存在的必要性适时进行评价", "将意见报告该行政强制的设定机关"] },
   fun implementingAuthorityOfCoercion mayEvaluateImplementationAndNecessityInDueTime reportsOpinionsToSettingAuthority => if implementingAuthorityOfCoercion = .established then (mayEvaluateImplementationAndNecessityInDueTime).and (reportsOpinionsToSettingAuthority) else .undetermined⟩

/-- 公民、法人或者其他组织可以向行政强制的设定机关和实施机关就行政强制的设定和实施提出意见和建议。 -/
@[legal_model] def art15RightToSubmitOpinionsAndSuggestions : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 15) "3"
       "公民、法人或者其他组织可以向行政强制的设定机关和实施机关就行政强制的设定和实施提出意见和建议。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织可以向行政强制的设定机关和实施机关就行政强制的设定和实施提出意见和建议。"
     scopeNote := "「可以……提出意见和建议」为权利性与裁量授权规范、非羁束义务，以公民、法人或者其他组织为必要条失败关闭门控；不编码有关机关的对应反馈义务（同一规范节点后段另立模型），不臆造提出形式或期限，术语相对性限定本条第三款前段。"
     externalFacts := ["公民、法人或者其他组织", "向行政强制的设定机关和实施机关", "就行政强制的设定和实施提出意见和建议"] },
   fun citizenLegalPersonOrOtherOrganization maySubmitOpinionsAndSuggestionsOnSettingAndImplementation => if citizenLegalPersonOrOtherOrganization = .established then maySubmitOpinionsAndSuggestionsOnSettingAndImplementation else .undetermined⟩

/-- 有关机关应当认真研究论证，并以适当方式予以反馈。 -/
@[legal_model] def art15AuthorityDutyToStudyAndGiveFeedback : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 15) "3"
       "有关机关应当认真研究论证，并以适当方式予以反馈。"
     methods := [.literal, .systematic]
     conclusion := "有关机关应当认真研究论证，并以适当方式予以反馈。"
     scopeNote := "「应当认真研究论证，并以适当方式予以反馈」为羁束义务，以公民、法人或者其他组织提出意见和建议为必要条失败关闭门控，研究论证与反馈两项并列合取、由 negated 主导；「适当方式」为开放概念由外部核定，不臆造反馈形式或期限，与前段授权按主体相对性分列，术语相对性限定本条第三款后段。"
     externalFacts := ["公民、法人或者其他组织提出意见和建议", "有关机关应当认真研究论证", "以适当方式予以反馈"] },
   fun opinionsAndSuggestionsSubmitted relevantAuthorityStudiesAndDemonstrates feedbackInAppropriateManner => if opinionsAndSuggestionsSubmitted = .established then (relevantAuthorityStudiesAndDemonstrates).and (feedbackInAppropriateManner) else .undetermined⟩

/-- 行政机关履行行政管理职责，依照法律、法规的规定，实施行政强制措施。 -/
@[legal_model] def art16ImplementationAccordingToLaw : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 16) "1"
       "行政机关履行行政管理职责，依照法律、法规的规定，实施行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "行政机关履行行政管理职责，依照法律、法规的规定，实施行政强制措施。"
     scopeNote := "以履行行政管理职责与依照法律、法规的规定两项合取为失败关闭门控，实施行政强制措施为授权性实施规则；「依照法律、法规的规定」为转致由外部核定，不臆造措施清单或程序，与同条第二款「可以不采取」的裁量按款分列、不互推，术语相对性限定本条第一款。"
     externalFacts := ["行政机关履行行政管理职责", "依照法律、法规的规定", "实施行政强制措施"] },
   fun performsAdministrativeManagementDuties accordingToLawsAndRegulations implementsAdministrativeCoercionMeasures => if (performsAdministrativeManagementDuties).and (accordingToLawsAndRegulations) = .established then implementsAdministrativeCoercionMeasures else .undetermined⟩

/-- 违法行为情节显著轻微或者没有明显社会危害的，可以不采取行政强制措施。 -/
@[legal_model] def art16MayRefrainForMinorViolations : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 16) "2"
       "违法行为情节显著轻微或者没有明显社会危害的，可以不采取行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "违法行为情节显著轻微或者没有明显社会危害的，可以不采取行政强制措施。"
     scopeNote := "「可以不采取」为裁量授权非羁束义务，以违法行为情节显著轻微或者没有明显社会危害作 established 主导择一析取的必要条失败关闭门控，作 established 触发的恒等传播不以 .not 倒置；「情节显著轻微」「没有明显社会危害」为开放概念由外部核定，不臆造认定标准，不把授权编码为义务、不否定第1款实施规则，术语相对性限定本条第二款。"
     externalFacts := ["违法行为情节显著轻微", "没有明显社会危害", "可以不采取行政强制措施"] },
   fun circumstancesObviouslyMinor noObviousSocialHarm mayRefrainFromCoercionMeasures => if (circumstancesObviouslyMinor).or (noObviousSocialHarm) = .established then mayRefrainFromCoercionMeasures else .undetermined⟩

/-- 行政强制措施由法律、法规规定的行政机关在法定职权范围内实施。 -/
@[legal_model] def art17ImplementationByStatutoryAgency : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 17) "1"
       "行政强制措施由法律、法规规定的行政机关在法定职权范围内实施。"
     methods := [.literal, .systematic]
     conclusion := "行政强制措施由法律、法规规定的行政机关在法定职权范围内实施。"
     scopeNote := "以法律、法规规定的行政机关与在法定职权范围内两项合取为失败关闭门控，实施行政强制措施为授权性实施规则；「法定职权范围」为转致由外部核定，不臆造机关清单，与同规范节点后段「行政强制措施权不得委托」禁止规范分列，术语相对性限定本条第一款前段。"
     externalFacts := ["法律、法规规定的行政机关", "在法定职权范围内", "实施行政强制措施"] },
   fun agencyPrescribedByLawsOrRegulations withinStatutoryAuthority implementsCoercionMeasures => if (agencyPrescribedByLawsOrRegulations).and (withinStatutoryAuthority) = .established then implementsCoercionMeasures else .undetermined⟩

/-- 行政强制措施权不得委托。 -/
@[legal_model] def art17ProhibitionOnDelegationOfMeasurePower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 17) "1"
       "行政强制措施权不得委托。"
     methods := [.literal, .systematic]
     conclusion := "行政强制措施权不得委托。"
     scopeNote := "「不得委托」为禁止规范，作以行政强制措施权委托这一被禁止事实 established 为触发的恒等映射，不以 .not 倒置；委托形式与主体由外部核定，禁止仅及于行政强制措施权的委托、不外推为处罚或授权无效，范围外保持未定，术语相对性限定本条第一款后段。"
     externalFacts := ["行政强制措施权", "不得委托"] },
   fun delegationOfAdministrativeCoercionMeasurePower prohibitionOnDelegationEstablished => if delegationOfAdministrativeCoercionMeasurePower = .established then prohibitionOnDelegationEstablished else .undetermined⟩

/-- 依据《中华人民共和国行政处罚法》的规定行使相对集中行政处罚权的行政机关，可以实施法律、法规规定的与行政处罚权有关的行政强制措施。 -/
@[legal_model] def art17ConcentratedPenaltyAuthorityMayImplement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 17) "2"
       "依据《中华人民共和国行政处罚法》的规定行使相对集中行政处罚权的行政机关，可以实施法律、法规规定的与行政处罚权有关的行政强制措施。"
     methods := [.literal, .systematic]
     conclusion := "依据《中华人民共和国行政处罚法》的规定行使相对集中行政处罚权的行政机关，可以实施法律、法规规定的与行政处罚权有关的行政强制措施。"
     scopeNote := "「可以实施」为裁量授权非羁束义务，以依据行政处罚法行使相对集中行政处罚权与法律、法规规定的与行政处罚权有关的行政强制措施两项合取为失败关闭门控；《中华人民共和国行政处罚法》与「有关」为转致与开放概念由外部核定，不臆造措施清单、不把授权编码为义务、不与第一款一般实施规则互推，术语相对性限定本条第二款。"
     externalFacts := ["依据《中华人民共和国行政处罚法》的规定行使相对集中行政处罚权", "法律、法规规定的与行政处罚权有关的行政强制措施", "可以实施"] },
   fun exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations mayImplementRelatedCoercionMeasures => if (exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw).and (measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations) = .established then mayImplementRelatedCoercionMeasures else .undetermined⟩

/-- 行政强制措施应当由行政机关具备资格的行政执法人员实施，其他人员不得实施。 -/
@[legal_model] def art17QualifiedOfficersAndOtherPersonnelBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 17) "3"
       "行政强制措施应当由行政机关具备资格的行政执法人员实施，其他人员不得实施。"
     methods := [.literal, .systematic]
     conclusion := "行政强制措施应当由行政机关具备资格的行政执法人员实施，其他人员不得实施。"
     scopeNote := "两分量逐分量锁死：第一分量「应当由行政机关具备资格的行政执法人员实施」为羁束义务，以行政强制措施与具备资格的行政执法人员两项合取为失败关闭门控；第二分量「其他人员不得实施」为禁止规范，以其他人员这一主体事实 established 为触发的独立恒等映射，不以 .not 倒置。「具备资格」由外部核定，不臆造资格标准，义务与禁止分列、不互推，术语相对性限定本条第三款。"
     externalFacts := ["行政机关具备资格的行政执法人员", "应当由具备资格的行政执法人员实施", "其他人员不得实施"] },
   fun administrativeCoercionMeasures qualifiedAdministrativeEnforcementOfficer shallBeImplementedByQualifiedOfficer otherPersonnel prohibitionOnOtherPersonnelEstablished => (if (administrativeCoercionMeasures).and (qualifiedAdministrativeEnforcementOfficer) = .established then shallBeImplementedByQualifiedOfficer else .undetermined, if otherPersonnel = .established then prohibitionOnOtherPersonnelEstablished else .undetermined)⟩

/-- 其他人员不得实施。 -/
@[legal_model] def art17ProhibitionOnOtherPersonnel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2011-06-30"⟩ (.ordinary 17) "3"
       "其他人员不得实施。"
     methods := [.literal, .systematic]
     conclusion := "其他人员不得实施。"
     scopeNote := "「其他人员不得实施」为禁止规范，作以其他人员实施行政强制措施这一被禁止事实 established 为触发的恒等映射，不以 .not 倒置；「其他人员」相对于本条第三款具备资格的行政执法人员由外部核定，禁止仅及于实施行为本身、不外推为罚则或措施无效，范围外保持未定，术语相对性限定本条第三款后段。"
     externalFacts := ["其他人员", "不得实施"] },
   fun otherPersonnelThanQualifiedOfficers prohibitionOnImplementationEstablished => if otherPersonnelThanQualifiedOfficers = .established then prohibitionOnImplementationEstablished else .undetermined⟩

theorem art2_definition_of_administrative_coercion_states :
    art2DefinitionOfAdministrativeCoercion.expected .established .established = .established ∧
    art2DefinitionOfAdministrativeCoercion.expected .negated .negated = .negated ∧
    art2DefinitionOfAdministrativeCoercion.expected .negated .undetermined = .undetermined ∧
    art2DefinitionOfAdministrativeCoercion.expected .established .undetermined = .established := by decide

theorem art2_definition_of_administrative_coercion_established_iff (administrativeCoercionMeasures : FactStatus) (administrativeCoercionExecution : FactStatus) :
    art2DefinitionOfAdministrativeCoercion.expected administrativeCoercionMeasures administrativeCoercionExecution = .established ↔ (administrativeCoercionMeasures = .established ∨ administrativeCoercionExecution = .established) := by
  cases administrativeCoercionMeasures <;> cases administrativeCoercionExecution <;> decide

theorem art2_definition_of_administrative_coercion_negated_iff (administrativeCoercionMeasures : FactStatus) (administrativeCoercionExecution : FactStatus) :
    art2DefinitionOfAdministrativeCoercion.expected administrativeCoercionMeasures administrativeCoercionExecution = .negated ↔ (administrativeCoercionMeasures = .negated ∧ administrativeCoercionExecution = .negated) := by
  cases administrativeCoercionMeasures <;> cases administrativeCoercionExecution <;> decide

theorem art2_definition_of_administrative_coercion_provision_article : art2DefinitionOfAdministrativeCoercion.provision.article = .ordinary 2 := by decide

theorem art2_definition_of_coercion_measures_states :
    art2DefinitionOfCoercionMeasures.expected .established .established .established = .established ∧
    art2DefinitionOfCoercionMeasures.expected .established .negated .negated = .negated ∧
    art2DefinitionOfCoercionMeasures.expected .established .negated .undetermined = .undetermined ∧
    art2DefinitionOfCoercionMeasures.expected .established .established .undetermined = .established := by decide

theorem art2_definition_of_coercion_measures_established_iff (inAdministrativeManagementProcess : FactStatus) (temporaryRestrictionOnPersonalFreedom : FactStatus) (temporaryControlOfProperty : FactStatus) :
    art2DefinitionOfCoercionMeasures.expected inAdministrativeManagementProcess temporaryRestrictionOnPersonalFreedom temporaryControlOfProperty = .established ↔ (inAdministrativeManagementProcess = .established ∧ (temporaryRestrictionOnPersonalFreedom = .established ∨ temporaryControlOfProperty = .established)) := by
  cases inAdministrativeManagementProcess <;> cases temporaryRestrictionOnPersonalFreedom <;> cases temporaryControlOfProperty <;> decide

theorem art2_definition_of_coercion_measures_negated_iff (inAdministrativeManagementProcess : FactStatus) (temporaryRestrictionOnPersonalFreedom : FactStatus) (temporaryControlOfProperty : FactStatus) :
    art2DefinitionOfCoercionMeasures.expected inAdministrativeManagementProcess temporaryRestrictionOnPersonalFreedom temporaryControlOfProperty = .negated ↔ (inAdministrativeManagementProcess = .established ∧ (temporaryRestrictionOnPersonalFreedom = .negated ∧ temporaryControlOfProperty = .negated)) := by
  cases inAdministrativeManagementProcess <;> cases temporaryRestrictionOnPersonalFreedom <;> cases temporaryControlOfProperty <;> decide

theorem art2_definition_of_coercion_measures_gate_undetermined_witness :
    art2DefinitionOfCoercionMeasures.expected .undetermined .established .established = .undetermined := by decide

theorem art2_definition_of_coercion_measures_provision_article : art2DefinitionOfCoercionMeasures.provision.article = .ordinary 2 := by decide

theorem art2_definition_of_coercion_execution_states :
    art2DefinitionOfCoercionExecution.expected .established .established .established = .established ∧
    art2DefinitionOfCoercionExecution.expected .established .established .negated = .negated ∧
    art2DefinitionOfCoercionExecution.expected .established .established .undetermined = .undetermined := by decide

theorem art2_definition_of_coercion_execution_established_iff (nonPerformanceOfAdministrativeDecision : FactStatus) (byAdministrativeAgencyOrCourtApplication : FactStatus) (compelledPerformanceOfDuty : FactStatus) :
    art2DefinitionOfCoercionExecution.expected nonPerformanceOfAdministrativeDecision byAdministrativeAgencyOrCourtApplication compelledPerformanceOfDuty = .established ↔ ((nonPerformanceOfAdministrativeDecision = .established ∧ byAdministrativeAgencyOrCourtApplication = .established) ∧ compelledPerformanceOfDuty = .established) := by
  cases nonPerformanceOfAdministrativeDecision <;> cases byAdministrativeAgencyOrCourtApplication <;> cases compelledPerformanceOfDuty <;> decide

theorem art2_definition_of_coercion_execution_negated_iff (nonPerformanceOfAdministrativeDecision : FactStatus) (byAdministrativeAgencyOrCourtApplication : FactStatus) (compelledPerformanceOfDuty : FactStatus) :
    art2DefinitionOfCoercionExecution.expected nonPerformanceOfAdministrativeDecision byAdministrativeAgencyOrCourtApplication compelledPerformanceOfDuty = .negated ↔ ((nonPerformanceOfAdministrativeDecision = .established ∧ byAdministrativeAgencyOrCourtApplication = .established) ∧ compelledPerformanceOfDuty = .negated) := by
  cases nonPerformanceOfAdministrativeDecision <;> cases byAdministrativeAgencyOrCourtApplication <;> cases compelledPerformanceOfDuty <;> decide

theorem art2_definition_of_coercion_execution_gate_undetermined_witness :
    art2DefinitionOfCoercionExecution.expected .established .undetermined .established = .undetermined ∧
    art2DefinitionOfCoercionExecution.expected .undetermined .established .established = .undetermined ∧
    art2DefinitionOfCoercionExecution.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art2_definition_of_coercion_execution_provision_article : art2DefinitionOfCoercionExecution.provision.article = .ordinary 2 := by decide

theorem art3_scope_of_application_states :
    art3ScopeOfApplication.expected .established .established = .established ∧
    art3ScopeOfApplication.expected .established .negated = .negated ∧
    art3ScopeOfApplication.expected .established .undetermined = .undetermined := by decide

theorem art3_scope_of_application_established_iff (settingOrImplementationOfAdministrativeCoercion : FactStatus) (appliesThisLaw : FactStatus) :
    art3ScopeOfApplication.expected settingOrImplementationOfAdministrativeCoercion appliesThisLaw = .established ↔ (settingOrImplementationOfAdministrativeCoercion = .established ∧ appliesThisLaw = .established) := by
  cases settingOrImplementationOfAdministrativeCoercion <;> cases appliesThisLaw <;> decide

theorem art3_scope_of_application_negated_iff (settingOrImplementationOfAdministrativeCoercion : FactStatus) (appliesThisLaw : FactStatus) :
    art3ScopeOfApplication.expected settingOrImplementationOfAdministrativeCoercion appliesThisLaw = .negated ↔ (settingOrImplementationOfAdministrativeCoercion = .established ∧ appliesThisLaw = .negated) := by
  cases settingOrImplementationOfAdministrativeCoercion <;> cases appliesThisLaw <;> decide

theorem art3_scope_of_application_gate_undetermined_witness :
    art3ScopeOfApplication.expected .undetermined .established = .undetermined := by decide

theorem art3_scope_of_application_provision_article : art3ScopeOfApplication.provision.article = .ordinary 3 := by decide

theorem art3_emergency_measures_exception_states :
    art3EmergencyMeasuresException.expected .established .established .established = .established ∧
    art3EmergencyMeasuresException.expected .established .established .negated = .negated ∧
    art3EmergencyMeasuresException.expected .established .established .undetermined = .undetermined := by decide

theorem art3_emergency_measures_exception_established_iff (emergencyEventOccurringOrImminent : FactStatus) (emergencyOrTemporaryMeasuresTaken : FactStatus) (executedAccordingToRelevantLawsAndRegulations : FactStatus) :
    art3EmergencyMeasuresException.expected emergencyEventOccurringOrImminent emergencyOrTemporaryMeasuresTaken executedAccordingToRelevantLawsAndRegulations = .established ↔ ((emergencyEventOccurringOrImminent = .established ∧ emergencyOrTemporaryMeasuresTaken = .established) ∧ executedAccordingToRelevantLawsAndRegulations = .established) := by
  cases emergencyEventOccurringOrImminent <;> cases emergencyOrTemporaryMeasuresTaken <;> cases executedAccordingToRelevantLawsAndRegulations <;> decide

theorem art3_emergency_measures_exception_negated_iff (emergencyEventOccurringOrImminent : FactStatus) (emergencyOrTemporaryMeasuresTaken : FactStatus) (executedAccordingToRelevantLawsAndRegulations : FactStatus) :
    art3EmergencyMeasuresException.expected emergencyEventOccurringOrImminent emergencyOrTemporaryMeasuresTaken executedAccordingToRelevantLawsAndRegulations = .negated ↔ ((emergencyEventOccurringOrImminent = .established ∧ emergencyOrTemporaryMeasuresTaken = .established) ∧ executedAccordingToRelevantLawsAndRegulations = .negated) := by
  cases emergencyEventOccurringOrImminent <;> cases emergencyOrTemporaryMeasuresTaken <;> cases executedAccordingToRelevantLawsAndRegulations <;> decide

theorem art3_emergency_measures_exception_gate_undetermined_witness :
    art3EmergencyMeasuresException.expected .undetermined .established .established = .undetermined ∧
    art3EmergencyMeasuresException.expected .established .undetermined .established = .undetermined ∧
    art3EmergencyMeasuresException.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art3_emergency_measures_exception_provision_article : art3EmergencyMeasuresException.provision.article = .ordinary 3 := by decide

theorem art3_special_supervision_measures_exception_states :
    art3SpecialSupervisionMeasuresException.expected .established .established = .established ∧
    art3SpecialSupervisionMeasuresException.expected .established .negated = .negated ∧
    art3SpecialSupervisionMeasuresException.expected .established .undetermined = .undetermined := by decide

theorem art3_special_supervision_measures_exception_established_iff (financialPrudentialSupervisionOrBorderTechnicalMonitoring : FactStatus) (executedAccordingToRelevantLawsAndRegulations : FactStatus) :
    art3SpecialSupervisionMeasuresException.expected financialPrudentialSupervisionOrBorderTechnicalMonitoring executedAccordingToRelevantLawsAndRegulations = .established ↔ (financialPrudentialSupervisionOrBorderTechnicalMonitoring = .established ∧ executedAccordingToRelevantLawsAndRegulations = .established) := by
  cases financialPrudentialSupervisionOrBorderTechnicalMonitoring <;> cases executedAccordingToRelevantLawsAndRegulations <;> decide

theorem art3_special_supervision_measures_exception_negated_iff (financialPrudentialSupervisionOrBorderTechnicalMonitoring : FactStatus) (executedAccordingToRelevantLawsAndRegulations : FactStatus) :
    art3SpecialSupervisionMeasuresException.expected financialPrudentialSupervisionOrBorderTechnicalMonitoring executedAccordingToRelevantLawsAndRegulations = .negated ↔ (financialPrudentialSupervisionOrBorderTechnicalMonitoring = .established ∧ executedAccordingToRelevantLawsAndRegulations = .negated) := by
  cases financialPrudentialSupervisionOrBorderTechnicalMonitoring <;> cases executedAccordingToRelevantLawsAndRegulations <;> decide

theorem art3_special_supervision_measures_exception_gate_undetermined_witness :
    art3SpecialSupervisionMeasuresException.expected .undetermined .established = .undetermined := by decide

theorem art3_special_supervision_measures_exception_provision_article : art3SpecialSupervisionMeasuresException.provision.article = .ordinary 3 := by decide

theorem art4_statutory_principle_duty_states :
    art4StatutoryPrincipleDuty.expected .established .established .established .established .established = .established ∧
    art4StatutoryPrincipleDuty.expected .established .established .established .established .negated = .negated ∧
    art4StatutoryPrincipleDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art4_statutory_principle_duty_gate_undetermined_witness :
    art4StatutoryPrincipleDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art4_statutory_principle_duty_provision_article : art4StatutoryPrincipleDuty.provision.article = .ordinary 4 := by decide

theorem art5_appropriateness_duty_states :
    art5AppropriatenessDuty.expected .established .established = .established ∧
    art5AppropriatenessDuty.expected .established .negated = .negated ∧
    art5AppropriatenessDuty.expected .established .undetermined = .undetermined := by decide

theorem art5_appropriateness_duty_established_iff (settingOrImplementation : FactStatus) (appropriateness : FactStatus) :
    art5AppropriatenessDuty.expected settingOrImplementation appropriateness = .established ↔ (settingOrImplementation = .established ∧ appropriateness = .established) := by
  cases settingOrImplementation <;> cases appropriateness <;> decide

theorem art5_appropriateness_duty_negated_iff (settingOrImplementation : FactStatus) (appropriateness : FactStatus) :
    art5AppropriatenessDuty.expected settingOrImplementation appropriateness = .negated ↔ (settingOrImplementation = .established ∧ appropriateness = .negated) := by
  cases settingOrImplementation <;> cases appropriateness <;> decide

theorem art5_appropriateness_duty_gate_undetermined_witness :
    art5AppropriatenessDuty.expected .undetermined .established = .undetermined := by decide

theorem art5_appropriateness_duty_provision_article : art5AppropriatenessDuty.provision.article = .ordinary 5 := by decide

theorem art5_prohibition_when_non_coercive_means_suffice_states :
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected .established .established = .established ∧
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected .established .negated = .negated ∧
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected .established .undetermined = .undetermined := by decide

theorem art5_prohibition_when_non_coercive_means_suffice_established_iff (nonCoerciveMeansAchievesAdministrativePurpose : FactStatus) (prohibitionOnSettingAndImplementingCoercionEstablished : FactStatus) :
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected nonCoerciveMeansAchievesAdministrativePurpose prohibitionOnSettingAndImplementingCoercionEstablished = .established ↔ (nonCoerciveMeansAchievesAdministrativePurpose = .established ∧ prohibitionOnSettingAndImplementingCoercionEstablished = .established) := by
  cases nonCoerciveMeansAchievesAdministrativePurpose <;> cases prohibitionOnSettingAndImplementingCoercionEstablished <;> decide

theorem art5_prohibition_when_non_coercive_means_suffice_negated_iff (nonCoerciveMeansAchievesAdministrativePurpose : FactStatus) (prohibitionOnSettingAndImplementingCoercionEstablished : FactStatus) :
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected nonCoerciveMeansAchievesAdministrativePurpose prohibitionOnSettingAndImplementingCoercionEstablished = .negated ↔ (nonCoerciveMeansAchievesAdministrativePurpose = .established ∧ prohibitionOnSettingAndImplementingCoercionEstablished = .negated) := by
  cases nonCoerciveMeansAchievesAdministrativePurpose <;> cases prohibitionOnSettingAndImplementingCoercionEstablished <;> decide

theorem art5_prohibition_when_non_coercive_means_suffice_gate_undetermined_witness :
    art5ProhibitionWhenNonCoerciveMeansSuffice.expected .undetermined .established = .undetermined := by decide

theorem art5_prohibition_when_non_coercive_means_suffice_provision_article : art5ProhibitionWhenNonCoerciveMeansSuffice.provision.article = .ordinary 5 := by decide

theorem art7_prohibition_on_seeking_gain_by_coercion_power_states :
    art7ProhibitionOnSeekingGainByCoercionPower.expected .established .established = .established ∧
    art7ProhibitionOnSeekingGainByCoercionPower.expected .established .negated = .negated ∧
    art7ProhibitionOnSeekingGainByCoercionPower.expected .established .undetermined = .undetermined := by decide

theorem art7_prohibition_on_seeking_gain_by_coercion_power_established_iff (usesCoercionPowerForUnitOrIndividualGain : FactStatus) (prohibitionOnSeekingGainEstablished : FactStatus) :
    art7ProhibitionOnSeekingGainByCoercionPower.expected usesCoercionPowerForUnitOrIndividualGain prohibitionOnSeekingGainEstablished = .established ↔ (usesCoercionPowerForUnitOrIndividualGain = .established ∧ prohibitionOnSeekingGainEstablished = .established) := by
  cases usesCoercionPowerForUnitOrIndividualGain <;> cases prohibitionOnSeekingGainEstablished <;> decide

theorem art7_prohibition_on_seeking_gain_by_coercion_power_negated_iff (usesCoercionPowerForUnitOrIndividualGain : FactStatus) (prohibitionOnSeekingGainEstablished : FactStatus) :
    art7ProhibitionOnSeekingGainByCoercionPower.expected usesCoercionPowerForUnitOrIndividualGain prohibitionOnSeekingGainEstablished = .negated ↔ (usesCoercionPowerForUnitOrIndividualGain = .established ∧ prohibitionOnSeekingGainEstablished = .negated) := by
  cases usesCoercionPowerForUnitOrIndividualGain <;> cases prohibitionOnSeekingGainEstablished <;> decide

theorem art7_prohibition_on_seeking_gain_by_coercion_power_gate_undetermined_witness :
    art7ProhibitionOnSeekingGainByCoercionPower.expected .undetermined .established = .undetermined := by decide

theorem art7_prohibition_on_seeking_gain_by_coercion_power_provision_article : art7ProhibitionOnSeekingGainByCoercionPower.provision.article = .ordinary 7 := by decide

theorem art8_rights_of_statement_defense_reconsideration_and_compensation_states :
    art8RightsOfStatementDefenseReconsiderationAndCompensation.expected .established .established .established .established = .established ∧
    art8RightsOfStatementDefenseReconsiderationAndCompensation.expected .established .established .established .negated = .negated ∧
    art8RightsOfStatementDefenseReconsiderationAndCompensation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art8_rights_of_statement_defense_reconsideration_and_compensation_established_iff (citizenLegalPersonOrOtherOrganizationSubjectToCoercion : FactStatus) (rightToStatementAndDefense : FactStatus) (rightToReconsiderationOrAdministrativeLawsuit : FactStatus) (rightToCompensationForUnlawfulCoercion : FactStatus) :
    art8RightsOfStatementDefenseReconsiderationAndCompensation.expected citizenLegalPersonOrOtherOrganizationSubjectToCoercion rightToStatementAndDefense rightToReconsiderationOrAdministrativeLawsuit rightToCompensationForUnlawfulCoercion = .established ↔ (citizenLegalPersonOrOtherOrganizationSubjectToCoercion = .established ∧ ((rightToStatementAndDefense = .established ∧ rightToReconsiderationOrAdministrativeLawsuit = .established) ∧ rightToCompensationForUnlawfulCoercion = .established)) := by
  cases citizenLegalPersonOrOtherOrganizationSubjectToCoercion <;> cases rightToStatementAndDefense <;> cases rightToReconsiderationOrAdministrativeLawsuit <;> cases rightToCompensationForUnlawfulCoercion <;> decide

theorem art8_rights_of_statement_defense_reconsideration_and_compensation_gate_undetermined_witness :
    art8RightsOfStatementDefenseReconsiderationAndCompensation.expected .undetermined .established .established .established = .undetermined := by decide

theorem art8_rights_of_statement_defense_reconsideration_and_compensation_provision_article : art8RightsOfStatementDefenseReconsiderationAndCompensation.provision.article = .ordinary 8 := by decide

theorem art8_compensation_for_court_enforcement_damage_states :
    art8CompensationForCourtEnforcementDamage.expected .established .established = .established ∧
    art8CompensationForCourtEnforcementDamage.expected .established .negated = .negated ∧
    art8CompensationForCourtEnforcementDamage.expected .established .undetermined = .undetermined := by decide

theorem art8_compensation_for_court_enforcement_damage_established_iff (damageFromUnlawfulActOrExpandedScopeInCourtEnforcement : FactStatus) (rightToCompensationAccordingToLaw : FactStatus) :
    art8CompensationForCourtEnforcementDamage.expected damageFromUnlawfulActOrExpandedScopeInCourtEnforcement rightToCompensationAccordingToLaw = .established ↔ (damageFromUnlawfulActOrExpandedScopeInCourtEnforcement = .established ∧ rightToCompensationAccordingToLaw = .established) := by
  cases damageFromUnlawfulActOrExpandedScopeInCourtEnforcement <;> cases rightToCompensationAccordingToLaw <;> decide

theorem art8_compensation_for_court_enforcement_damage_negated_iff (damageFromUnlawfulActOrExpandedScopeInCourtEnforcement : FactStatus) (rightToCompensationAccordingToLaw : FactStatus) :
    art8CompensationForCourtEnforcementDamage.expected damageFromUnlawfulActOrExpandedScopeInCourtEnforcement rightToCompensationAccordingToLaw = .negated ↔ (damageFromUnlawfulActOrExpandedScopeInCourtEnforcement = .established ∧ rightToCompensationAccordingToLaw = .negated) := by
  cases damageFromUnlawfulActOrExpandedScopeInCourtEnforcement <;> cases rightToCompensationAccordingToLaw <;> decide

theorem art8_compensation_for_court_enforcement_damage_gate_undetermined_witness :
    art8CompensationForCourtEnforcementDamage.expected .undetermined .established = .undetermined := by decide

theorem art8_compensation_for_court_enforcement_damage_provision_article : art8CompensationForCourtEnforcementDamage.provision.article = .ordinary 8 := by decide

theorem art9_categories_of_coercion_measures_states :
    art9CategoriesOfCoercionMeasures.expected .established .established .established .established .established = .established ∧
    art9CategoriesOfCoercionMeasures.expected .negated .negated .negated .negated .negated = .negated ∧
    art9CategoriesOfCoercionMeasures.expected .negated .negated .negated .negated .undetermined = .undetermined ∧
    art9CategoriesOfCoercionMeasures.expected .established .established .established .established .undetermined = .established := by decide

theorem art9_categories_of_coercion_measures_provision_article : art9CategoriesOfCoercionMeasures.provision.article = .ordinary 9 := by decide

theorem art10_setting_of_measures_by_law_states :
    art10SettingOfMeasuresByLaw.expected .established .established = .established ∧
    art10SettingOfMeasuresByLaw.expected .established .negated = .negated ∧
    art10SettingOfMeasuresByLaw.expected .established .undetermined = .undetermined := by decide

theorem art10_setting_of_measures_by_law_established_iff (setByLaw : FactStatus) (settingPowerOfAdministrativeCoercionMeasuresEstablished : FactStatus) :
    art10SettingOfMeasuresByLaw.expected setByLaw settingPowerOfAdministrativeCoercionMeasuresEstablished = .established ↔ (setByLaw = .established ∧ settingPowerOfAdministrativeCoercionMeasuresEstablished = .established) := by
  cases setByLaw <;> cases settingPowerOfAdministrativeCoercionMeasuresEstablished <;> decide

theorem art10_setting_of_measures_by_law_negated_iff (setByLaw : FactStatus) (settingPowerOfAdministrativeCoercionMeasuresEstablished : FactStatus) :
    art10SettingOfMeasuresByLaw.expected setByLaw settingPowerOfAdministrativeCoercionMeasuresEstablished = .negated ↔ (setByLaw = .established ∧ settingPowerOfAdministrativeCoercionMeasuresEstablished = .negated) := by
  cases setByLaw <;> cases settingPowerOfAdministrativeCoercionMeasuresEstablished <;> decide

theorem art10_setting_of_measures_by_law_gate_undetermined_witness :
    art10SettingOfMeasuresByLaw.expected .undetermined .established = .undetermined := by decide

theorem art10_setting_of_measures_by_law_provision_article : art10SettingOfMeasuresByLaw.provision.article = .ordinary 10 := by decide

theorem art10_administrative_regulation_setting_power_states :
    art10AdministrativeRegulationSettingPower.expected .established .established .established .established = .established ∧
    art10AdministrativeRegulationSettingPower.expected .established .established .established .negated = .negated ∧
    art10AdministrativeRegulationSettingPower.expected .established .established .established .undetermined = .undetermined := by decide

theorem art10_administrative_regulation_setting_power_established_iff (noLawEnacted : FactStatus) (matterWithinStateCouncilAdministrativeAuthority : FactStatus) (excludesItemsOneFourAndThoseReservedByLaw : FactStatus) (maySetOtherCoercionMeasures : FactStatus) :
    art10AdministrativeRegulationSettingPower.expected noLawEnacted matterWithinStateCouncilAdministrativeAuthority excludesItemsOneFourAndThoseReservedByLaw maySetOtherCoercionMeasures = .established ↔ (((noLawEnacted = .established ∧ matterWithinStateCouncilAdministrativeAuthority = .established) ∧ excludesItemsOneFourAndThoseReservedByLaw = .established) ∧ maySetOtherCoercionMeasures = .established) := by
  cases noLawEnacted <;> cases matterWithinStateCouncilAdministrativeAuthority <;> cases excludesItemsOneFourAndThoseReservedByLaw <;> cases maySetOtherCoercionMeasures <;> decide

theorem art10_administrative_regulation_setting_power_gate_undetermined_witness :
    art10AdministrativeRegulationSettingPower.expected .established .established .undetermined .established = .undetermined ∧
    art10AdministrativeRegulationSettingPower.expected .established .undetermined .established .established = .undetermined ∧
    art10AdministrativeRegulationSettingPower.expected .undetermined .established .established .established = .undetermined ∧
    art10AdministrativeRegulationSettingPower.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art10_administrative_regulation_setting_power_provision_article : art10AdministrativeRegulationSettingPower.provision.article = .ordinary 10 := by decide

theorem art10_local_regulation_setting_power_states :
    art10LocalRegulationSettingPower.expected .established .established .established = .established ∧
    art10LocalRegulationSettingPower.expected .established .established .negated = .negated ∧
    art10LocalRegulationSettingPower.expected .established .established .undetermined = .undetermined := by decide

theorem art10_local_regulation_setting_power_established_iff (noLawOrAdministrativeRegulation : FactStatus) (matterOfLocalNature : FactStatus) (maySetItemsTwoAndThree : FactStatus) :
    art10LocalRegulationSettingPower.expected noLawOrAdministrativeRegulation matterOfLocalNature maySetItemsTwoAndThree = .established ↔ ((noLawOrAdministrativeRegulation = .established ∧ matterOfLocalNature = .established) ∧ maySetItemsTwoAndThree = .established) := by
  cases noLawOrAdministrativeRegulation <;> cases matterOfLocalNature <;> cases maySetItemsTwoAndThree <;> decide

theorem art10_local_regulation_setting_power_negated_iff (noLawOrAdministrativeRegulation : FactStatus) (matterOfLocalNature : FactStatus) (maySetItemsTwoAndThree : FactStatus) :
    art10LocalRegulationSettingPower.expected noLawOrAdministrativeRegulation matterOfLocalNature maySetItemsTwoAndThree = .negated ↔ ((noLawOrAdministrativeRegulation = .established ∧ matterOfLocalNature = .established) ∧ maySetItemsTwoAndThree = .negated) := by
  cases noLawOrAdministrativeRegulation <;> cases matterOfLocalNature <;> cases maySetItemsTwoAndThree <;> decide

theorem art10_local_regulation_setting_power_gate_undetermined_witness :
    art10LocalRegulationSettingPower.expected .established .undetermined .established = .undetermined ∧
    art10LocalRegulationSettingPower.expected .undetermined .established .established = .undetermined ∧
    art10LocalRegulationSettingPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art10_local_regulation_setting_power_provision_article : art10LocalRegulationSettingPower.provision.article = .ordinary 10 := by decide

theorem art10_prohibition_on_other_normative_documents_states :
    art10ProhibitionOnOtherNormativeDocuments.expected .established .established = .established ∧
    art10ProhibitionOnOtherNormativeDocuments.expected .established .negated = .negated ∧
    art10ProhibitionOnOtherNormativeDocuments.expected .established .undetermined = .undetermined := by decide

theorem art10_prohibition_on_other_normative_documents_established_iff (normativeDocumentOtherThanLawsAndRegulations : FactStatus) (prohibitionOnSettingMeasuresEstablished : FactStatus) :
    art10ProhibitionOnOtherNormativeDocuments.expected normativeDocumentOtherThanLawsAndRegulations prohibitionOnSettingMeasuresEstablished = .established ↔ (normativeDocumentOtherThanLawsAndRegulations = .established ∧ prohibitionOnSettingMeasuresEstablished = .established) := by
  cases normativeDocumentOtherThanLawsAndRegulations <;> cases prohibitionOnSettingMeasuresEstablished <;> decide

theorem art10_prohibition_on_other_normative_documents_negated_iff (normativeDocumentOtherThanLawsAndRegulations : FactStatus) (prohibitionOnSettingMeasuresEstablished : FactStatus) :
    art10ProhibitionOnOtherNormativeDocuments.expected normativeDocumentOtherThanLawsAndRegulations prohibitionOnSettingMeasuresEstablished = .negated ↔ (normativeDocumentOtherThanLawsAndRegulations = .established ∧ prohibitionOnSettingMeasuresEstablished = .negated) := by
  cases normativeDocumentOtherThanLawsAndRegulations <;> cases prohibitionOnSettingMeasuresEstablished <;> decide

theorem art10_prohibition_on_other_normative_documents_gate_undetermined_witness :
    art10ProhibitionOnOtherNormativeDocuments.expected .undetermined .established = .undetermined := by decide

theorem art10_prohibition_on_other_normative_documents_provision_article : art10ProhibitionOnOtherNormativeDocuments.provision.article = .ordinary 10 := by decide

theorem art11_prohibition_on_expansion_by_regulations_states :
    art11ProhibitionOnExpansionByRegulations.expected .established .established .established = .established ∧
    art11ProhibitionOnExpansionByRegulations.expected .established .established .negated = .negated ∧
    art11ProhibitionOnExpansionByRegulations.expected .established .established .undetermined = .undetermined := by decide

theorem art11_prohibition_on_expansion_by_regulations_established_iff (lawPrescribesObjectConditionAndKind : FactStatus) (administrativeOrLocalRegulation : FactStatus) (prohibitionOnExpandingProvisionsEstablished : FactStatus) :
    art11ProhibitionOnExpansionByRegulations.expected lawPrescribesObjectConditionAndKind administrativeOrLocalRegulation prohibitionOnExpandingProvisionsEstablished = .established ↔ ((lawPrescribesObjectConditionAndKind = .established ∧ administrativeOrLocalRegulation = .established) ∧ prohibitionOnExpandingProvisionsEstablished = .established) := by
  cases lawPrescribesObjectConditionAndKind <;> cases administrativeOrLocalRegulation <;> cases prohibitionOnExpandingProvisionsEstablished <;> decide

theorem art11_prohibition_on_expansion_by_regulations_negated_iff (lawPrescribesObjectConditionAndKind : FactStatus) (administrativeOrLocalRegulation : FactStatus) (prohibitionOnExpandingProvisionsEstablished : FactStatus) :
    art11ProhibitionOnExpansionByRegulations.expected lawPrescribesObjectConditionAndKind administrativeOrLocalRegulation prohibitionOnExpandingProvisionsEstablished = .negated ↔ ((lawPrescribesObjectConditionAndKind = .established ∧ administrativeOrLocalRegulation = .established) ∧ prohibitionOnExpandingProvisionsEstablished = .negated) := by
  cases lawPrescribesObjectConditionAndKind <;> cases administrativeOrLocalRegulation <;> cases prohibitionOnExpandingProvisionsEstablished <;> decide

theorem art11_prohibition_on_expansion_by_regulations_gate_undetermined_witness :
    art11ProhibitionOnExpansionByRegulations.expected .established .undetermined .established = .undetermined ∧
    art11ProhibitionOnExpansionByRegulations.expected .undetermined .established .established = .undetermined ∧
    art11ProhibitionOnExpansionByRegulations.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art11_prohibition_on_expansion_by_regulations_provision_article : art11ProhibitionOnExpansionByRegulations.provision.article = .ordinary 11 := by decide

theorem art11_no_setting_without_law_and_but_sentence_states :
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .established).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .established).2 = .established ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .negated .established).1 = .negated ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .negated .established).2 = .established ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .undetermined .established).2 = .established ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .undetermined).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art11_no_setting_without_law_and_but_sentence_components_distinct :
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .negated).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art11_no_setting_without_law_and_but_sentence_gate_undetermined_witness :
    (art11NoSettingWithoutLawAndButSentence.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art11NoSettingWithoutLawAndButSentence.expected .undetermined .established .established .established .established).2 = .established ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .established .undetermined .established .established).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .undetermined .established .established .established).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .undetermined .established .established .established).2 = .undetermined ∧
    (art11NoSettingWithoutLawAndButSentence.expected .established .undetermined .undetermined .established .established).1 = .established ∧ (art11NoSettingWithoutLawAndButSentence.expected .established .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art11_no_setting_without_law_and_but_sentence_provision_article : art11NoSettingWithoutLawAndButSentence.provision.article = .ordinary 11 := by decide

theorem art12_modes_of_coercion_execution_states :
    art12ModesOfCoercionExecution.expected .established .established .established .established .established .established = .established ∧
    art12ModesOfCoercionExecution.expected .negated .negated .negated .negated .negated .negated = .negated ∧
    art12ModesOfCoercionExecution.expected .negated .negated .negated .negated .negated .undetermined = .undetermined ∧
    art12ModesOfCoercionExecution.expected .established .established .established .established .established .undetermined = .established := by decide

theorem art12_modes_of_coercion_execution_provision_article : art12ModesOfCoercionExecution.provision.article = .ordinary 12 := by decide

theorem art13_setting_of_execution_by_law_states :
    art13SettingOfExecutionByLaw.expected .established .established = .established ∧
    art13SettingOfExecutionByLaw.expected .established .negated = .negated ∧
    art13SettingOfExecutionByLaw.expected .established .undetermined = .undetermined := by decide

theorem art13_setting_of_execution_by_law_established_iff (setByLaw : FactStatus) (settingPowerOfAdministrativeCoercionExecutionEstablished : FactStatus) :
    art13SettingOfExecutionByLaw.expected setByLaw settingPowerOfAdministrativeCoercionExecutionEstablished = .established ↔ (setByLaw = .established ∧ settingPowerOfAdministrativeCoercionExecutionEstablished = .established) := by
  cases setByLaw <;> cases settingPowerOfAdministrativeCoercionExecutionEstablished <;> decide

theorem art13_setting_of_execution_by_law_negated_iff (setByLaw : FactStatus) (settingPowerOfAdministrativeCoercionExecutionEstablished : FactStatus) :
    art13SettingOfExecutionByLaw.expected setByLaw settingPowerOfAdministrativeCoercionExecutionEstablished = .negated ↔ (setByLaw = .established ∧ settingPowerOfAdministrativeCoercionExecutionEstablished = .negated) := by
  cases setByLaw <;> cases settingPowerOfAdministrativeCoercionExecutionEstablished <;> decide

theorem art13_setting_of_execution_by_law_gate_undetermined_witness :
    art13SettingOfExecutionByLaw.expected .undetermined .established = .undetermined := by decide

theorem art13_setting_of_execution_by_law_provision_article : art13SettingOfExecutionByLaw.provision.article = .ordinary 13 := by decide

theorem art13_application_to_court_when_agency_lacks_enforcement_power_states :
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .established .established .established = .established ∧
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .established .established .negated = .negated ∧
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .established .established .undetermined = .undetermined := by decide

theorem art13_application_to_court_when_agency_lacks_enforcement_power_established_iff (lawDoesNotGrantAgencyEnforcement : FactStatus) (agencyMakingAdministrativeDecision : FactStatus) (shallApplyToPeoplesCourtForEnforcement : FactStatus) :
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected lawDoesNotGrantAgencyEnforcement agencyMakingAdministrativeDecision shallApplyToPeoplesCourtForEnforcement = .established ↔ ((lawDoesNotGrantAgencyEnforcement = .established ∧ agencyMakingAdministrativeDecision = .established) ∧ shallApplyToPeoplesCourtForEnforcement = .established) := by
  cases lawDoesNotGrantAgencyEnforcement <;> cases agencyMakingAdministrativeDecision <;> cases shallApplyToPeoplesCourtForEnforcement <;> decide

theorem art13_application_to_court_when_agency_lacks_enforcement_power_negated_iff (lawDoesNotGrantAgencyEnforcement : FactStatus) (agencyMakingAdministrativeDecision : FactStatus) (shallApplyToPeoplesCourtForEnforcement : FactStatus) :
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected lawDoesNotGrantAgencyEnforcement agencyMakingAdministrativeDecision shallApplyToPeoplesCourtForEnforcement = .negated ↔ ((lawDoesNotGrantAgencyEnforcement = .established ∧ agencyMakingAdministrativeDecision = .established) ∧ shallApplyToPeoplesCourtForEnforcement = .negated) := by
  cases lawDoesNotGrantAgencyEnforcement <;> cases agencyMakingAdministrativeDecision <;> cases shallApplyToPeoplesCourtForEnforcement <;> decide

theorem art13_application_to_court_when_agency_lacks_enforcement_power_gate_undetermined_witness :
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .established .undetermined .established = .undetermined ∧
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .undetermined .established .established = .undetermined ∧
    art13ApplicationToCourtWhenAgencyLacksEnforcementPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_application_to_court_when_agency_lacks_enforcement_power_provision_article : art13ApplicationToCourtWhenAgencyLacksEnforcementPower.provision.article = .ordinary 13 := by decide

theorem art14_drafting_hearing_and_explanation_duty_states :
    art14DraftingHearingAndExplanationDuty.expected .established .established .established = .established ∧
    art14DraftingHearingAndExplanationDuty.expected .established .established .negated = .negated ∧
    art14DraftingHearingAndExplanationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art14_drafting_hearing_and_explanation_duty_established_iff (draftingLawOrRegulationWithIntendedCoercion : FactStatus) (hearingOrDeliberationFormsToCollectOpinions : FactStatus) (explainsNecessityImpactAndOpinionsToEnactingAuthority : FactStatus) :
    art14DraftingHearingAndExplanationDuty.expected draftingLawOrRegulationWithIntendedCoercion hearingOrDeliberationFormsToCollectOpinions explainsNecessityImpactAndOpinionsToEnactingAuthority = .established ↔ (draftingLawOrRegulationWithIntendedCoercion = .established ∧ (hearingOrDeliberationFormsToCollectOpinions = .established ∧ explainsNecessityImpactAndOpinionsToEnactingAuthority = .established)) := by
  cases draftingLawOrRegulationWithIntendedCoercion <;> cases hearingOrDeliberationFormsToCollectOpinions <;> cases explainsNecessityImpactAndOpinionsToEnactingAuthority <;> decide

theorem art14_drafting_hearing_and_explanation_duty_negated_iff (draftingLawOrRegulationWithIntendedCoercion : FactStatus) (hearingOrDeliberationFormsToCollectOpinions : FactStatus) (explainsNecessityImpactAndOpinionsToEnactingAuthority : FactStatus) :
    art14DraftingHearingAndExplanationDuty.expected draftingLawOrRegulationWithIntendedCoercion hearingOrDeliberationFormsToCollectOpinions explainsNecessityImpactAndOpinionsToEnactingAuthority = .negated ↔ (draftingLawOrRegulationWithIntendedCoercion = .established ∧ (hearingOrDeliberationFormsToCollectOpinions = .negated ∨ explainsNecessityImpactAndOpinionsToEnactingAuthority = .negated)) := by
  cases draftingLawOrRegulationWithIntendedCoercion <;> cases hearingOrDeliberationFormsToCollectOpinions <;> cases explainsNecessityImpactAndOpinionsToEnactingAuthority <;> decide

theorem art14_drafting_hearing_and_explanation_duty_gate_undetermined_witness :
    art14DraftingHearingAndExplanationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art14_drafting_hearing_and_explanation_duty_provision_article : art14DraftingHearingAndExplanationDuty.provision.article = .ordinary 14 := by decide

theorem art15_setting_authority_evaluation_duty_states :
    art15SettingAuthorityEvaluationDuty.expected .established .established .established = .established ∧
    art15SettingAuthorityEvaluationDuty.expected .established .established .negated = .negated ∧
    art15SettingAuthorityEvaluationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art15_setting_authority_evaluation_duty_established_iff (settingAuthorityOfCoercion : FactStatus) (periodicallyEvaluatesItsSetCoercion : FactStatus) (timelyAmendsOrRepealsInappropriateCoercion : FactStatus) :
    art15SettingAuthorityEvaluationDuty.expected settingAuthorityOfCoercion periodicallyEvaluatesItsSetCoercion timelyAmendsOrRepealsInappropriateCoercion = .established ↔ (settingAuthorityOfCoercion = .established ∧ (periodicallyEvaluatesItsSetCoercion = .established ∧ timelyAmendsOrRepealsInappropriateCoercion = .established)) := by
  cases settingAuthorityOfCoercion <;> cases periodicallyEvaluatesItsSetCoercion <;> cases timelyAmendsOrRepealsInappropriateCoercion <;> decide

theorem art15_setting_authority_evaluation_duty_negated_iff (settingAuthorityOfCoercion : FactStatus) (periodicallyEvaluatesItsSetCoercion : FactStatus) (timelyAmendsOrRepealsInappropriateCoercion : FactStatus) :
    art15SettingAuthorityEvaluationDuty.expected settingAuthorityOfCoercion periodicallyEvaluatesItsSetCoercion timelyAmendsOrRepealsInappropriateCoercion = .negated ↔ (settingAuthorityOfCoercion = .established ∧ (periodicallyEvaluatesItsSetCoercion = .negated ∨ timelyAmendsOrRepealsInappropriateCoercion = .negated)) := by
  cases settingAuthorityOfCoercion <;> cases periodicallyEvaluatesItsSetCoercion <;> cases timelyAmendsOrRepealsInappropriateCoercion <;> decide

theorem art15_setting_authority_evaluation_duty_gate_undetermined_witness :
    art15SettingAuthorityEvaluationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art15_setting_authority_evaluation_duty_provision_article : art15SettingAuthorityEvaluationDuty.provision.article = .ordinary 15 := by decide

theorem art15_implementing_authority_may_evaluate_states :
    art15ImplementingAuthorityMayEvaluate.expected .established .established .established = .established ∧
    art15ImplementingAuthorityMayEvaluate.expected .established .established .negated = .negated ∧
    art15ImplementingAuthorityMayEvaluate.expected .established .established .undetermined = .undetermined := by decide

theorem art15_implementing_authority_may_evaluate_established_iff (implementingAuthorityOfCoercion : FactStatus) (mayEvaluateImplementationAndNecessityInDueTime : FactStatus) (reportsOpinionsToSettingAuthority : FactStatus) :
    art15ImplementingAuthorityMayEvaluate.expected implementingAuthorityOfCoercion mayEvaluateImplementationAndNecessityInDueTime reportsOpinionsToSettingAuthority = .established ↔ (implementingAuthorityOfCoercion = .established ∧ (mayEvaluateImplementationAndNecessityInDueTime = .established ∧ reportsOpinionsToSettingAuthority = .established)) := by
  cases implementingAuthorityOfCoercion <;> cases mayEvaluateImplementationAndNecessityInDueTime <;> cases reportsOpinionsToSettingAuthority <;> decide

theorem art15_implementing_authority_may_evaluate_negated_iff (implementingAuthorityOfCoercion : FactStatus) (mayEvaluateImplementationAndNecessityInDueTime : FactStatus) (reportsOpinionsToSettingAuthority : FactStatus) :
    art15ImplementingAuthorityMayEvaluate.expected implementingAuthorityOfCoercion mayEvaluateImplementationAndNecessityInDueTime reportsOpinionsToSettingAuthority = .negated ↔ (implementingAuthorityOfCoercion = .established ∧ (mayEvaluateImplementationAndNecessityInDueTime = .negated ∨ reportsOpinionsToSettingAuthority = .negated)) := by
  cases implementingAuthorityOfCoercion <;> cases mayEvaluateImplementationAndNecessityInDueTime <;> cases reportsOpinionsToSettingAuthority <;> decide

theorem art15_implementing_authority_may_evaluate_gate_undetermined_witness :
    art15ImplementingAuthorityMayEvaluate.expected .undetermined .established .established = .undetermined := by decide

theorem art15_implementing_authority_may_evaluate_provision_article : art15ImplementingAuthorityMayEvaluate.provision.article = .ordinary 15 := by decide

theorem art15_right_to_submit_opinions_and_suggestions_states :
    art15RightToSubmitOpinionsAndSuggestions.expected .established .established = .established ∧
    art15RightToSubmitOpinionsAndSuggestions.expected .established .negated = .negated ∧
    art15RightToSubmitOpinionsAndSuggestions.expected .established .undetermined = .undetermined := by decide

theorem art15_right_to_submit_opinions_and_suggestions_established_iff (citizenLegalPersonOrOtherOrganization : FactStatus) (maySubmitOpinionsAndSuggestionsOnSettingAndImplementation : FactStatus) :
    art15RightToSubmitOpinionsAndSuggestions.expected citizenLegalPersonOrOtherOrganization maySubmitOpinionsAndSuggestionsOnSettingAndImplementation = .established ↔ (citizenLegalPersonOrOtherOrganization = .established ∧ maySubmitOpinionsAndSuggestionsOnSettingAndImplementation = .established) := by
  cases citizenLegalPersonOrOtherOrganization <;> cases maySubmitOpinionsAndSuggestionsOnSettingAndImplementation <;> decide

theorem art15_right_to_submit_opinions_and_suggestions_negated_iff (citizenLegalPersonOrOtherOrganization : FactStatus) (maySubmitOpinionsAndSuggestionsOnSettingAndImplementation : FactStatus) :
    art15RightToSubmitOpinionsAndSuggestions.expected citizenLegalPersonOrOtherOrganization maySubmitOpinionsAndSuggestionsOnSettingAndImplementation = .negated ↔ (citizenLegalPersonOrOtherOrganization = .established ∧ maySubmitOpinionsAndSuggestionsOnSettingAndImplementation = .negated) := by
  cases citizenLegalPersonOrOtherOrganization <;> cases maySubmitOpinionsAndSuggestionsOnSettingAndImplementation <;> decide

theorem art15_right_to_submit_opinions_and_suggestions_gate_undetermined_witness :
    art15RightToSubmitOpinionsAndSuggestions.expected .undetermined .established = .undetermined := by decide

theorem art15_right_to_submit_opinions_and_suggestions_provision_article : art15RightToSubmitOpinionsAndSuggestions.provision.article = .ordinary 15 := by decide

theorem art15_authority_duty_to_study_and_give_feedback_states :
    art15AuthorityDutyToStudyAndGiveFeedback.expected .established .established .established = .established ∧
    art15AuthorityDutyToStudyAndGiveFeedback.expected .established .established .negated = .negated ∧
    art15AuthorityDutyToStudyAndGiveFeedback.expected .established .established .undetermined = .undetermined := by decide

theorem art15_authority_duty_to_study_and_give_feedback_established_iff (opinionsAndSuggestionsSubmitted : FactStatus) (relevantAuthorityStudiesAndDemonstrates : FactStatus) (feedbackInAppropriateManner : FactStatus) :
    art15AuthorityDutyToStudyAndGiveFeedback.expected opinionsAndSuggestionsSubmitted relevantAuthorityStudiesAndDemonstrates feedbackInAppropriateManner = .established ↔ (opinionsAndSuggestionsSubmitted = .established ∧ (relevantAuthorityStudiesAndDemonstrates = .established ∧ feedbackInAppropriateManner = .established)) := by
  cases opinionsAndSuggestionsSubmitted <;> cases relevantAuthorityStudiesAndDemonstrates <;> cases feedbackInAppropriateManner <;> decide

theorem art15_authority_duty_to_study_and_give_feedback_negated_iff (opinionsAndSuggestionsSubmitted : FactStatus) (relevantAuthorityStudiesAndDemonstrates : FactStatus) (feedbackInAppropriateManner : FactStatus) :
    art15AuthorityDutyToStudyAndGiveFeedback.expected opinionsAndSuggestionsSubmitted relevantAuthorityStudiesAndDemonstrates feedbackInAppropriateManner = .negated ↔ (opinionsAndSuggestionsSubmitted = .established ∧ (relevantAuthorityStudiesAndDemonstrates = .negated ∨ feedbackInAppropriateManner = .negated)) := by
  cases opinionsAndSuggestionsSubmitted <;> cases relevantAuthorityStudiesAndDemonstrates <;> cases feedbackInAppropriateManner <;> decide

theorem art15_authority_duty_to_study_and_give_feedback_gate_undetermined_witness :
    art15AuthorityDutyToStudyAndGiveFeedback.expected .undetermined .established .established = .undetermined := by decide

theorem art15_authority_duty_to_study_and_give_feedback_provision_article : art15AuthorityDutyToStudyAndGiveFeedback.provision.article = .ordinary 15 := by decide

theorem art16_implementation_according_to_law_states :
    art16ImplementationAccordingToLaw.expected .established .established .established = .established ∧
    art16ImplementationAccordingToLaw.expected .established .established .negated = .negated ∧
    art16ImplementationAccordingToLaw.expected .established .established .undetermined = .undetermined := by decide

theorem art16_implementation_according_to_law_established_iff (performsAdministrativeManagementDuties : FactStatus) (accordingToLawsAndRegulations : FactStatus) (implementsAdministrativeCoercionMeasures : FactStatus) :
    art16ImplementationAccordingToLaw.expected performsAdministrativeManagementDuties accordingToLawsAndRegulations implementsAdministrativeCoercionMeasures = .established ↔ ((performsAdministrativeManagementDuties = .established ∧ accordingToLawsAndRegulations = .established) ∧ implementsAdministrativeCoercionMeasures = .established) := by
  cases performsAdministrativeManagementDuties <;> cases accordingToLawsAndRegulations <;> cases implementsAdministrativeCoercionMeasures <;> decide

theorem art16_implementation_according_to_law_negated_iff (performsAdministrativeManagementDuties : FactStatus) (accordingToLawsAndRegulations : FactStatus) (implementsAdministrativeCoercionMeasures : FactStatus) :
    art16ImplementationAccordingToLaw.expected performsAdministrativeManagementDuties accordingToLawsAndRegulations implementsAdministrativeCoercionMeasures = .negated ↔ ((performsAdministrativeManagementDuties = .established ∧ accordingToLawsAndRegulations = .established) ∧ implementsAdministrativeCoercionMeasures = .negated) := by
  cases performsAdministrativeManagementDuties <;> cases accordingToLawsAndRegulations <;> cases implementsAdministrativeCoercionMeasures <;> decide

theorem art16_implementation_according_to_law_gate_undetermined_witness :
    art16ImplementationAccordingToLaw.expected .established .undetermined .established = .undetermined ∧
    art16ImplementationAccordingToLaw.expected .undetermined .established .established = .undetermined ∧
    art16ImplementationAccordingToLaw.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_implementation_according_to_law_provision_article : art16ImplementationAccordingToLaw.provision.article = .ordinary 16 := by decide

theorem art16_may_refrain_for_minor_violations_states :
    art16MayRefrainForMinorViolations.expected .established .established .established = .established ∧
    art16MayRefrainForMinorViolations.expected .established .established .negated = .negated ∧
    art16MayRefrainForMinorViolations.expected .established .established .undetermined = .undetermined := by decide

theorem art16_may_refrain_for_minor_violations_established_iff (circumstancesObviouslyMinor : FactStatus) (noObviousSocialHarm : FactStatus) (mayRefrainFromCoercionMeasures : FactStatus) :
    art16MayRefrainForMinorViolations.expected circumstancesObviouslyMinor noObviousSocialHarm mayRefrainFromCoercionMeasures = .established ↔ ((circumstancesObviouslyMinor = .established ∨ noObviousSocialHarm = .established) ∧ mayRefrainFromCoercionMeasures = .established) := by
  cases circumstancesObviouslyMinor <;> cases noObviousSocialHarm <;> cases mayRefrainFromCoercionMeasures <;> decide

theorem art16_may_refrain_for_minor_violations_negated_iff (circumstancesObviouslyMinor : FactStatus) (noObviousSocialHarm : FactStatus) (mayRefrainFromCoercionMeasures : FactStatus) :
    art16MayRefrainForMinorViolations.expected circumstancesObviouslyMinor noObviousSocialHarm mayRefrainFromCoercionMeasures = .negated ↔ ((circumstancesObviouslyMinor = .established ∨ noObviousSocialHarm = .established) ∧ mayRefrainFromCoercionMeasures = .negated) := by
  cases circumstancesObviouslyMinor <;> cases noObviousSocialHarm <;> cases mayRefrainFromCoercionMeasures <;> decide

theorem art16_may_refrain_for_minor_violations_gate_undetermined_witness :
    art16MayRefrainForMinorViolations.expected .undetermined .established .established = .established ∧
    art16MayRefrainForMinorViolations.expected .established .undetermined .established = .established ∧
    art16MayRefrainForMinorViolations.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_may_refrain_for_minor_violations_provision_article : art16MayRefrainForMinorViolations.provision.article = .ordinary 16 := by decide

theorem art17_implementation_by_statutory_agency_states :
    art17ImplementationByStatutoryAgency.expected .established .established .established = .established ∧
    art17ImplementationByStatutoryAgency.expected .established .established .negated = .negated ∧
    art17ImplementationByStatutoryAgency.expected .established .established .undetermined = .undetermined := by decide

theorem art17_implementation_by_statutory_agency_established_iff (agencyPrescribedByLawsOrRegulations : FactStatus) (withinStatutoryAuthority : FactStatus) (implementsCoercionMeasures : FactStatus) :
    art17ImplementationByStatutoryAgency.expected agencyPrescribedByLawsOrRegulations withinStatutoryAuthority implementsCoercionMeasures = .established ↔ ((agencyPrescribedByLawsOrRegulations = .established ∧ withinStatutoryAuthority = .established) ∧ implementsCoercionMeasures = .established) := by
  cases agencyPrescribedByLawsOrRegulations <;> cases withinStatutoryAuthority <;> cases implementsCoercionMeasures <;> decide

theorem art17_implementation_by_statutory_agency_negated_iff (agencyPrescribedByLawsOrRegulations : FactStatus) (withinStatutoryAuthority : FactStatus) (implementsCoercionMeasures : FactStatus) :
    art17ImplementationByStatutoryAgency.expected agencyPrescribedByLawsOrRegulations withinStatutoryAuthority implementsCoercionMeasures = .negated ↔ ((agencyPrescribedByLawsOrRegulations = .established ∧ withinStatutoryAuthority = .established) ∧ implementsCoercionMeasures = .negated) := by
  cases agencyPrescribedByLawsOrRegulations <;> cases withinStatutoryAuthority <;> cases implementsCoercionMeasures <;> decide

theorem art17_implementation_by_statutory_agency_gate_undetermined_witness :
    art17ImplementationByStatutoryAgency.expected .undetermined .established .established = .undetermined ∧
    art17ImplementationByStatutoryAgency.expected .established .undetermined .established = .undetermined ∧
    art17ImplementationByStatutoryAgency.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_implementation_by_statutory_agency_provision_article : art17ImplementationByStatutoryAgency.provision.article = .ordinary 17 := by decide

theorem art17_prohibition_on_delegation_of_measure_power_states :
    art17ProhibitionOnDelegationOfMeasurePower.expected .established .established = .established ∧
    art17ProhibitionOnDelegationOfMeasurePower.expected .established .negated = .negated ∧
    art17ProhibitionOnDelegationOfMeasurePower.expected .established .undetermined = .undetermined := by decide

theorem art17_prohibition_on_delegation_of_measure_power_established_iff (delegationOfAdministrativeCoercionMeasurePower : FactStatus) (prohibitionOnDelegationEstablished : FactStatus) :
    art17ProhibitionOnDelegationOfMeasurePower.expected delegationOfAdministrativeCoercionMeasurePower prohibitionOnDelegationEstablished = .established ↔ (delegationOfAdministrativeCoercionMeasurePower = .established ∧ prohibitionOnDelegationEstablished = .established) := by
  cases delegationOfAdministrativeCoercionMeasurePower <;> cases prohibitionOnDelegationEstablished <;> decide

theorem art17_prohibition_on_delegation_of_measure_power_negated_iff (delegationOfAdministrativeCoercionMeasurePower : FactStatus) (prohibitionOnDelegationEstablished : FactStatus) :
    art17ProhibitionOnDelegationOfMeasurePower.expected delegationOfAdministrativeCoercionMeasurePower prohibitionOnDelegationEstablished = .negated ↔ (delegationOfAdministrativeCoercionMeasurePower = .established ∧ prohibitionOnDelegationEstablished = .negated) := by
  cases delegationOfAdministrativeCoercionMeasurePower <;> cases prohibitionOnDelegationEstablished <;> decide

theorem art17_prohibition_on_delegation_of_measure_power_gate_undetermined_witness :
    art17ProhibitionOnDelegationOfMeasurePower.expected .undetermined .established = .undetermined := by decide

theorem art17_prohibition_on_delegation_of_measure_power_provision_article : art17ProhibitionOnDelegationOfMeasurePower.provision.article = .ordinary 17 := by decide

theorem art17_concentrated_penalty_authority_may_implement_states :
    art17ConcentratedPenaltyAuthorityMayImplement.expected .established .established .established = .established ∧
    art17ConcentratedPenaltyAuthorityMayImplement.expected .established .established .negated = .negated ∧
    art17ConcentratedPenaltyAuthorityMayImplement.expected .established .established .undetermined = .undetermined := by decide

theorem art17_concentrated_penalty_authority_may_implement_established_iff (exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw : FactStatus) (measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations : FactStatus) (mayImplementRelatedCoercionMeasures : FactStatus) :
    art17ConcentratedPenaltyAuthorityMayImplement.expected exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations mayImplementRelatedCoercionMeasures = .established ↔ ((exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw = .established ∧ measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations = .established) ∧ mayImplementRelatedCoercionMeasures = .established) := by
  cases exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw <;> cases measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations <;> cases mayImplementRelatedCoercionMeasures <;> decide

theorem art17_concentrated_penalty_authority_may_implement_negated_iff (exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw : FactStatus) (measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations : FactStatus) (mayImplementRelatedCoercionMeasures : FactStatus) :
    art17ConcentratedPenaltyAuthorityMayImplement.expected exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations mayImplementRelatedCoercionMeasures = .negated ↔ ((exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw = .established ∧ measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations = .established) ∧ mayImplementRelatedCoercionMeasures = .negated) := by
  cases exercisesRelativelyConcentratedPenaltyPowerUnderPenaltyLaw <;> cases measuresRelatedToPenaltyPowerPrescribedByLawsOrRegulations <;> cases mayImplementRelatedCoercionMeasures <;> decide

theorem art17_concentrated_penalty_authority_may_implement_gate_undetermined_witness :
    art17ConcentratedPenaltyAuthorityMayImplement.expected .undetermined .established .established = .undetermined ∧
    art17ConcentratedPenaltyAuthorityMayImplement.expected .established .undetermined .established = .undetermined ∧
    art17ConcentratedPenaltyAuthorityMayImplement.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_concentrated_penalty_authority_may_implement_provision_article : art17ConcentratedPenaltyAuthorityMayImplement.provision.article = .ordinary 17 := by decide

theorem art17_qualified_officers_and_other_personnel_bar_states :
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .established).1 = .established ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .negated .established .established).1 = .negated ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .negated .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .undetermined .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .undetermined).1 = .established ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art17_qualified_officers_and_other_personnel_bar_components_distinct :
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .negated).1 = .established ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art17_qualified_officers_and_other_personnel_bar_gate_undetermined_witness :
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .undetermined .established .established .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .undetermined .established .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .undetermined .undetermined .established .established .established).2 = .established ∧
    (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .undetermined .established).1 = .established ∧ (art17QualifiedOfficersAndOtherPersonnelBar.expected .established .established .established .undetermined .established).2 = .undetermined := by decide

theorem art17_qualified_officers_and_other_personnel_bar_provision_article : art17QualifiedOfficersAndOtherPersonnelBar.provision.article = .ordinary 17 := by decide

theorem art17_prohibition_on_other_personnel_states :
    art17ProhibitionOnOtherPersonnel.expected .established .established = .established ∧
    art17ProhibitionOnOtherPersonnel.expected .established .negated = .negated ∧
    art17ProhibitionOnOtherPersonnel.expected .established .undetermined = .undetermined := by decide

theorem art17_prohibition_on_other_personnel_established_iff (otherPersonnelThanQualifiedOfficers : FactStatus) (prohibitionOnImplementationEstablished : FactStatus) :
    art17ProhibitionOnOtherPersonnel.expected otherPersonnelThanQualifiedOfficers prohibitionOnImplementationEstablished = .established ↔ (otherPersonnelThanQualifiedOfficers = .established ∧ prohibitionOnImplementationEstablished = .established) := by
  cases otherPersonnelThanQualifiedOfficers <;> cases prohibitionOnImplementationEstablished <;> decide

theorem art17_prohibition_on_other_personnel_negated_iff (otherPersonnelThanQualifiedOfficers : FactStatus) (prohibitionOnImplementationEstablished : FactStatus) :
    art17ProhibitionOnOtherPersonnel.expected otherPersonnelThanQualifiedOfficers prohibitionOnImplementationEstablished = .negated ↔ (otherPersonnelThanQualifiedOfficers = .established ∧ prohibitionOnImplementationEstablished = .negated) := by
  cases otherPersonnelThanQualifiedOfficers <;> cases prohibitionOnImplementationEstablished <;> decide

theorem art17_prohibition_on_other_personnel_gate_undetermined_witness :
    art17ProhibitionOnOtherPersonnel.expected .undetermined .established = .undetermined := by decide

theorem art17_prohibition_on_other_personnel_provision_article : art17ProhibitionOnOtherPersonnel.provision.article = .ordinary 17 := by decide

end CnLaw.Semantics.Administrative.Enforcement.SettingAndGeneralProvisions
