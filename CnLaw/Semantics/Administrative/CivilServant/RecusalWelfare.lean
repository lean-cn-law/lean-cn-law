import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第74至84条 · 回避与工资福利保险

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款、第65条及本法第57至61、
66至73、106至110条专题不触碰；本专题接续其未覆盖
的第74至84条回避与工资福利保险。

本专题只核第74至84条：第74条任职回避与变通执行；
第75条地域回避；第76条公务回避；第77条回避申请
与机关决定；第78条另有规定从其规定；第79条工资
制度；第80条工资构成、津贴补贴、年终奖金与发放；
第81条工资水平与工资调查；第82条福利、工时休假
与加班补休补助；第83条社会保险与抚恤优待；第84条
工资福利保险政策与工资扣减拖欠禁止。第76条镜像
规范层仅存引言句，三项情形以带第七十四条第一款
限定的外部事实入参并在此披露，不补造项文引文。
并列主体、对象与处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。结论字段依次为
第一至第四项义务、权利、许可、禁止或者触发状态，
未设该项者记为否定；否定只表示本条该项未触发，
不表示其他条文无相应义务或者权利，见各模型
范围说明。金额与天数本专题不建模数值，只核触发。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.RecusalWelfare
open CnLaw CnLaw.Organization

/-- 回避与工资福利保险结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure RecusalWelfareOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article74Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 74, "1"⟩, "公务员之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的，不得在同一机关双方直接隶属于同一领导人员的职位或者有直接上下级领导关系的职位工作，也不得在其中一方担任领导职务的机关从事组织、人事、纪检、监察、审计和财务工作。"⟩
     methods := [.literal]
     conclusion := "公务员之间有夫妻关系、直系血亲关系、三代以内旁系血亲关系以及近姻亲关系的，不得在同一机关双方直接隶属于同一领导人员的职位或者有直接上下级领导关系的职位工作，也不得在其中一方担任领导职务的机关从事组织、人事、纪检、监察、审计和财务工作。"
     scopeNote := "只核第74条第1款任职回避两项禁止：夫妻、直系血亲、三代以内旁系血亲、近姻亲四类关系并列独立入参，任一确立时第一项为不得在同一机关双方直接隶属于同一领导人员的职位或者有直接上下级领导关系的职位工作、第二项为不得在其中一方担任领导职务的机关从事组织、人事、纪检、监察、审计和财务工作；一类关系未定而另一类确立时两项禁止仍确立，未定不污染已确立析取。"
     externalFacts := ["公务员之间是否有夫妻关系", "公务员之间是否有直系血亲关系", "公务员之间是否有三代以内旁系血亲关系", "公务员之间是否有近姻亲关系"] },
   fun spouseRelation directBloodRelation collateralRelationWithinThreeGenerations closeInLawRelation => ⟨(((spouseRelation.or directBloodRelation).or collateralRelationWithinThreeGenerations).or closeInLawRelation), (((spouseRelation.or directBloodRelation).or collateralRelationWithinThreeGenerations).or closeInLawRelation), .negated, .negated⟩⟩

theorem article74Paragraph1_established :
    article74Paragraph1.expected .established .undetermined .undetermined .undetermined = ⟨.established, .established, .negated, .negated⟩ ∧
    article74Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article74Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article74Paragraph1_gates :
    (article74Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article74Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article74Paragraph1_characterization (spouseRelation : FactStatus) (directBloodRelation : FactStatus) (collateralRelationWithinThreeGenerations : FactStatus) (closeInLawRelation : FactStatus) :
    (article74Paragraph1.expected spouseRelation directBloodRelation collateralRelationWithinThreeGenerations closeInLawRelation).first = (((spouseRelation.or directBloodRelation).or collateralRelationWithinThreeGenerations).or closeInLawRelation) :=
  rfl

@[legal_model] def article74Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 74, "2"⟩, "公务员不得在其配偶、子女及其配偶经营的企业、营利性组织的行业监管或者主管部门担任领导成员。"⟩
     methods := [.literal]
     conclusion := "公务员不得在其配偶、子女及其配偶经营的企业、营利性组织的行业监管或者主管部门担任领导成员。"
     scopeNote := "只核第74条第2款行业监管回避：配偶经营、子女经营、子女的配偶经营三类并列独立入参，任一确立时第一项为不得在该企业、营利性组织的行业监管或者主管部门担任领导成员之禁止触发；经营主体与监管部门对应关系系带本条限定的外部事实。"
     externalFacts := ["配偶是否经营企业、营利性组织", "子女是否经营企业、营利性组织", "子女的配偶是否经营企业、营利性组织"] },
   fun spouseOperatesEnterprise childOperatesEnterprise childSpouseOperatesEnterprise => ⟨((spouseOperatesEnterprise.or childOperatesEnterprise).or childSpouseOperatesEnterprise), .negated, .negated, .negated⟩⟩

theorem article74Paragraph2_established :
    article74Paragraph2.expected .undetermined .established .undetermined = ⟨.established, .negated, .negated, .negated⟩ ∧
    article74Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article74Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article74Paragraph2_gates :
    (article74Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article74Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article74Paragraph2_characterization (spouseOperatesEnterprise : FactStatus) (childOperatesEnterprise : FactStatus) (childSpouseOperatesEnterprise : FactStatus) :
    (article74Paragraph2.expected spouseOperatesEnterprise childOperatesEnterprise childSpouseOperatesEnterprise).first = ((spouseOperatesEnterprise.or childOperatesEnterprise).or childSpouseOperatesEnterprise) :=
  rfl

@[legal_model] def article74Paragraph3 :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 74, "3"⟩, "因地域或者工作性质特殊，需要变通执行任职回避的，由省级以上公务员主管部门规定。"⟩
     methods := [.literal]
     conclusion := "因地域或者工作性质特殊，需要变通执行任职回避的，由省级以上公务员主管部门规定。"
     scopeNote := "只核第74条第3款变通执行：因地域或者工作性质特殊需要变通执行任职回避、且主体为省级以上公务员主管部门时第一项为由其规定变通执行触发；地域特殊与工作性质特殊合并为带本条限定的需要事实，变通内容不在本条结论内。"
     externalFacts := ["是否因地域或者工作性质特殊需要变通执行任职回避", "主体是否为省级以上公务员主管部门"] },
   fun variationNeedArticle74 subjectIsProvincialOrAboveCompetentDepartment => ⟨(variationNeedArticle74.and subjectIsProvincialOrAboveCompetentDepartment), .negated, .negated, .negated⟩⟩

theorem article74Paragraph3_established :
    article74Paragraph3.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article74Paragraph3.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article74Paragraph3.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article74Paragraph3_gates :
    (article74Paragraph3.expected .undetermined .undetermined).first = .undetermined ∧
    (article74Paragraph3.expected .negated .negated).first = .negated := by
  decide

theorem article74Paragraph3_characterization (variationNeedArticle74 : FactStatus) (subjectIsProvincialOrAboveCompetentDepartment : FactStatus) :
    (article74Paragraph3.expected variationNeedArticle74 subjectIsProvincialOrAboveCompetentDepartment).first = (variationNeedArticle74.and subjectIsProvincialOrAboveCompetentDepartment) :=
  rfl

@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 75, "1"⟩, "公务员担任乡级机关、县级机关、设区的市级机关及其有关部门主要领导职务的，应当按照有关规定实行地域回避。"⟩
     methods := [.literal]
     conclusion := "公务员担任乡级机关、县级机关、设区的市级机关及其有关部门主要领导职务的，应当按照有关规定实行地域回避。"
     scopeNote := "只核第75条地域回避：担任乡级机关、县级机关、设区的市级机关、其有关部门主要领导职务四类并列独立入参，任一确立时第一项为应当按照有关规定实行地域回避触发；地域回避的具体地域范围由有关规定确定、不在本条结论内。"
     externalFacts := ["是否担任乡级机关主要领导职务", "是否担任县级机关主要领导职务", "是否担任设区的市级机关主要领导职务", "是否担任设区的市级机关有关部门主要领导职务"] },
   fun townshipOrganMainLeader countyOrganMainLeader prefectureCityOrganMainLeader relevantDepartmentMainLeader => ⟨(((townshipOrganMainLeader.or countyOrganMainLeader).or prefectureCityOrganMainLeader).or relevantDepartmentMainLeader), .negated, .negated, .negated⟩⟩

theorem article75_established :
    article75.expected .negated .negated .established .undetermined = ⟨.established, .negated, .negated, .negated⟩ ∧
    article75.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article75.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article75_gates :
    (article75.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article75.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article75_characterization (townshipOrganMainLeader : FactStatus) (countyOrganMainLeader : FactStatus) (prefectureCityOrganMainLeader : FactStatus) (relevantDepartmentMainLeader : FactStatus) :
    (article75.expected townshipOrganMainLeader countyOrganMainLeader prefectureCityOrganMainLeader relevantDepartmentMainLeader).first = (((townshipOrganMainLeader.or countyOrganMainLeader).or prefectureCityOrganMainLeader).or relevantDepartmentMainLeader) :=
  rfl

@[legal_model] def article76 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 76, "1"⟩, "公务员执行公务时，有下列情形之一的，应当回避："⟩
     methods := [.literal]
     conclusion := "公务员执行公务时，有下列情形之一的，应当回避："
     scopeNote := "只核第76条公务回避触发：执行公务时涉及本人利害关系、涉及与本人有第七十四条第一款所列亲属关系人员的利害关系、其他可能影响公正执行公务三种情形并列独立入参，任一确立且正在执行公务时第一项为应当回避触发；镜像规范层仅存引言句、三项情形以带第七十四条第一款限定的外部事实入参，不补造项文引文。"
     externalFacts := ["是否正在执行公务", "是否涉及本人利害关系", "是否涉及与本人有本法第七十四条第一款所列亲属关系人员的利害关系", "是否有其他可能影响公正执行公务的情形"] },
   fun performingOfficialDuty ownInterestInvolved kinInterestArticle74Involved otherMayAffectFairness => ⟨(performingOfficialDuty.and ((ownInterestInvolved.or kinInterestArticle74Involved).or otherMayAffectFairness)), .negated, .negated, .negated⟩⟩

theorem article76_established :
    article76.expected .established .undetermined .established .undetermined = ⟨.established, .negated, .negated, .negated⟩ ∧
    article76.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article76.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article76_gates :
    (article76.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article76.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article76_characterization (performingOfficialDuty : FactStatus) (ownInterestInvolved : FactStatus) (kinInterestArticle74Involved : FactStatus) (otherMayAffectFairness : FactStatus) :
    (article76.expected performingOfficialDuty ownInterestInvolved kinInterestArticle74Involved otherMayAffectFairness).first = (performingOfficialDuty.and ((ownInterestInvolved.or kinInterestArticle74Involved).or otherMayAffectFairness)) :=
  rfl

@[legal_model] def article77Paragraph1Own :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 77, "1"⟩, "公务员有应当回避情形的，本人应当申请回避；"⟩
     methods := [.literal]
     conclusion := "公务员有应当回避情形的，本人应当申请回避；"
     scopeNote := "只核第77条第1款前句本人申请：有应当回避情形时第一项为本人应当申请回避触发；引文句末分号系镜像原文。"
     externalFacts := ["公务员是否有应当回避情形"] },
   fun recusalCircumstanceExists => ⟨recusalCircumstanceExists, .negated, .negated, .negated⟩⟩

theorem article77Paragraph1Own_established :
    article77Paragraph1Own.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Own.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Own.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article77Paragraph1Own_gates :
    (article77Paragraph1Own.expected .undetermined).first = .undetermined ∧
    (article77Paragraph1Own.expected .negated).first = .negated := by
  decide

theorem article77Paragraph1Own_characterization (recusalCircumstanceExists : FactStatus) :
    (article77Paragraph1Own.expected recusalCircumstanceExists).first = recusalCircumstanceExists :=
  rfl

@[legal_model] def article77Paragraph1Interested :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 77, "1"⟩, "利害关系人有权申请公务员回避。"⟩
     methods := [.literal]
     conclusion := "利害关系人有权申请公务员回避。"
     scopeNote := "只核第77条第1款中句利害关系人权利：主体为利害关系人时第一项为有权申请公务员回避触发；与本人申请义务独立。"
     externalFacts := ["主体是否为利害关系人"] },
   fun subjectIsInterestedPerson => ⟨subjectIsInterestedPerson, .negated, .negated, .negated⟩⟩

theorem article77Paragraph1Interested_established :
    article77Paragraph1Interested.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Interested.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Interested.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article77Paragraph1Interested_gates :
    (article77Paragraph1Interested.expected .undetermined).first = .undetermined ∧
    (article77Paragraph1Interested.expected .negated).first = .negated := by
  decide

theorem article77Paragraph1Interested_characterization (subjectIsInterestedPerson : FactStatus) :
    (article77Paragraph1Interested.expected subjectIsInterestedPerson).first = subjectIsInterestedPerson :=
  rfl

@[legal_model] def article77Paragraph1Other :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 77, "1"⟩, "其他人员可以向机关提供公务员需要回避的情况。"⟩
     methods := [.literal]
     conclusion := "其他人员可以向机关提供公务员需要回避的情况。"
     scopeNote := "只核第77条第1款后句其他人员许可：主体为其他人员时第一项为可以向机关提供公务员需要回避的情况之许可触发，可以系许可不建模为必然。"
     externalFacts := ["主体是否为其他人员"] },
   fun subjectIsOtherPerson => ⟨subjectIsOtherPerson, .negated, .negated, .negated⟩⟩

theorem article77Paragraph1Other_established :
    article77Paragraph1Other.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Other.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article77Paragraph1Other.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article77Paragraph1Other_gates :
    (article77Paragraph1Other.expected .undetermined).first = .undetermined ∧
    (article77Paragraph1Other.expected .negated).first = .negated := by
  decide

theorem article77Paragraph1Other_characterization (subjectIsOtherPerson : FactStatus) :
    (article77Paragraph1Other.expected subjectIsOtherPerson).first = subjectIsOtherPerson :=
  rfl

@[legal_model] def article77Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 77, "2"⟩, "机关根据公务员本人或者利害关系人的申请，经审查后作出是否回避的决定，也可以不经申请直接作出回避决定。"⟩
     methods := [.literal]
     conclusion := "机关根据公务员本人或者利害关系人的申请，经审查后作出是否回避的决定，也可以不经申请直接作出回避决定。"
     scopeNote := "只核第77条第2款机关决定两路径：机关根据公务员本人或者利害关系人申请并经审查时第一项为作出是否回避的决定触发，机关不经申请时第二项为可以直接作出回避决定之许可；本人申请与利害关系人申请并列独立，任一确立且经审查时第一项仍确立。"
     externalFacts := ["主体是否为机关", "是否有公务员本人申请", "是否有利害关系人申请", "是否经审查", "是否不经申请直接作出回避决定"] },
   fun subjectIsOrgan ownApplication interestedPersonApplication reviewConducted directDecisionWithoutApplication => ⟨((subjectIsOrgan.and (ownApplication.or interestedPersonApplication)).and reviewConducted), (subjectIsOrgan.and directDecisionWithoutApplication), .negated, .negated⟩⟩

theorem article77Paragraph2_established :
    article77Paragraph2.expected .established .undetermined .established .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article77Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article77Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article77Paragraph2_gates :
    (article77Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article77Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article77Paragraph2_characterization (subjectIsOrgan : FactStatus) (ownApplication : FactStatus) (interestedPersonApplication : FactStatus) (reviewConducted : FactStatus) (directDecisionWithoutApplication : FactStatus) :
    (article77Paragraph2.expected subjectIsOrgan ownApplication interestedPersonApplication reviewConducted directDecisionWithoutApplication).first = ((subjectIsOrgan.and (ownApplication.or interestedPersonApplication)).and reviewConducted) :=
  rfl

@[legal_model] def article78 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 78, "1"⟩, "法律对公务员回避另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "法律对公务员回避另有规定的，从其规定。"
     scopeNote := "只核第78条另有规定从其规定：法律对公务员回避另有规定确立时第一项为从其规定触发；另有规定否定只表示本条转致未触发、不表示无回避义务，其他法律的具体规定不在本条结论内。"
     externalFacts := ["法律是否对公务员回避另有规定"] },
   fun otherLawProvidesOtherwiseOnRecusal => ⟨otherLawProvidesOtherwiseOnRecusal, .negated, .negated, .negated⟩⟩

theorem article78_established :
    article78.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article78.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article78.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article78_gates :
    (article78.expected .undetermined).first = .undetermined ∧
    (article78.expected .negated).first = .negated := by
  decide

theorem article78_characterization (otherLawProvidesOtherwiseOnRecusal : FactStatus) :
    (article78.expected otherLawProvidesOtherwiseOnRecusal).first = otherLawProvidesOtherwiseOnRecusal :=
  rfl

@[legal_model] def article79Paragraph1 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 79, "1"⟩, "公务员实行国家统一规定的工资制度。"⟩
     methods := [.literal]
     conclusion := "公务员实行国家统一规定的工资制度。"
     scopeNote := "只核第79条第1款统一工资制度：主体为公务员时第一项为实行国家统一规定的工资制度触发；统一规定的具体标准不在本条结论内。"
     externalFacts := ["主体是否为公务员"] },
   fun subjectIsCivilServant => ⟨subjectIsCivilServant, .negated, .negated, .negated⟩⟩

theorem article79Paragraph1_established :
    article79Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article79Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article79Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article79Paragraph1_gates :
    (article79Paragraph1.expected .undetermined).first = .undetermined ∧
    (article79Paragraph1.expected .negated).first = .negated := by
  decide

theorem article79Paragraph1_characterization (subjectIsCivilServant : FactStatus) :
    (article79Paragraph1.expected subjectIsCivilServant).first = subjectIsCivilServant :=
  rfl

@[legal_model] def article79Paragraph2 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 79, "2"⟩, "公务员工资制度贯彻按劳分配的原则，体现工作职责、工作能力、工作实绩、资历等因素，保持不同领导职务、职级、级别之间的合理工资差距。"⟩
     methods := [.literal]
     conclusion := "公务员工资制度贯彻按劳分配的原则，体现工作职责、工作能力、工作实绩、资历等因素，保持不同领导职务、职级、级别之间的合理工资差距。"
     scopeNote := "只核第79条第2款工资制度三项要求：主体为公务员工资制度时第一项为贯彻按劳分配的原则、第二项为体现工作职责、工作能力、工作实绩、资历等因素、第三项为保持不同领导职务、职级、级别之间的合理工资差距；合理差距的数值标准不在本条结论内。"
     externalFacts := ["主体是否为公务员工资制度"] },
   fun subjectIsCivilServantWageSystem => ⟨subjectIsCivilServantWageSystem, subjectIsCivilServantWageSystem, subjectIsCivilServantWageSystem, .negated⟩⟩

theorem article79Paragraph2_established :
    article79Paragraph2.expected .established = ⟨.established, .established, .established, .negated⟩ ∧
    article79Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article79Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article79Paragraph2_gates :
    (article79Paragraph2.expected .undetermined).first = .undetermined ∧
    (article79Paragraph2.expected .negated).first = .negated := by
  decide

theorem article79Paragraph2_characterization (subjectIsCivilServantWageSystem : FactStatus) :
    (article79Paragraph2.expected subjectIsCivilServantWageSystem).first = subjectIsCivilServantWageSystem :=
  rfl

@[legal_model] def article79Paragraph3 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 79, "3"⟩, "国家建立公务员工资的正常增长机制。"⟩
     methods := [.literal]
     conclusion := "国家建立公务员工资的正常增长机制。"
     scopeNote := "只核第79条第3款正常增长机制：主体为国家时第一项为建立公务员工资的正常增长机制触发；增长幅度与周期不在本条结论内。"
     externalFacts := ["主体是否为国家"] },
   fun subjectIsState => ⟨subjectIsState, .negated, .negated, .negated⟩⟩

theorem article79Paragraph3_established :
    article79Paragraph3.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article79Paragraph3.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article79Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article79Paragraph3_gates :
    (article79Paragraph3.expected .undetermined).first = .undetermined ∧
    (article79Paragraph3.expected .negated).first = .negated := by
  decide

theorem article79Paragraph3_characterization (subjectIsState : FactStatus) :
    (article79Paragraph3.expected subjectIsState).first = subjectIsState :=
  rfl

@[legal_model] def article80Paragraph1 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 80, "1"⟩, "公务员工资包括基本工资、津贴、补贴和奖金。"⟩
     methods := [.literal]
     conclusion := "公务员工资包括基本工资、津贴、补贴和奖金。"
     scopeNote := "只核第80条第1款工资构成四项：主体为公务员工资时第一至第四项依次为包括基本工资、津贴、补贴、奖金；四项构成并列分列，各构成的具体金额不在本条结论内。"
     externalFacts := ["主体是否为公务员工资"] },
   fun subjectIsCivilServantWage => ⟨subjectIsCivilServantWage, subjectIsCivilServantWage, subjectIsCivilServantWage, subjectIsCivilServantWage⟩⟩

theorem article80Paragraph1_established :
    article80Paragraph1.expected .established = ⟨.established, .established, .established, .established⟩ ∧
    article80Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article80Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph1_gates :
    (article80Paragraph1.expected .undetermined).first = .undetermined ∧
    (article80Paragraph1.expected .negated).first = .negated := by
  decide

theorem article80Paragraph1_characterization (subjectIsCivilServantWage : FactStatus) :
    (article80Paragraph1.expected subjectIsCivilServantWage).first = subjectIsCivilServantWage :=
  rfl

@[legal_model] def article80Paragraph2 :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 80, "2"⟩, "公务员按照国家规定享受地区附加津贴、艰苦边远地区津贴、岗位津贴等津贴。"⟩
     methods := [.literal]
     conclusion := "公务员按照国家规定享受地区附加津贴、艰苦边远地区津贴、岗位津贴等津贴。"
     scopeNote := "只核第80条第2款津贴三类：公务员按照国家规定时第一至第三项依次为享受地区附加津贴、艰苦边远地区津贴、岗位津贴；等津贴的其他类别与各津贴金额不在本条结论内。"
     externalFacts := ["主体是否为公务员", "是否按照国家规定"] },
   fun subjectIsCivilServant perStateProvisions => ⟨(subjectIsCivilServant.and perStateProvisions), (subjectIsCivilServant.and perStateProvisions), (subjectIsCivilServant.and perStateProvisions), .negated⟩⟩

theorem article80Paragraph2_established :
    article80Paragraph2.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article80Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article80Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph2_gates :
    (article80Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article80Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article80Paragraph2_characterization (subjectIsCivilServant : FactStatus) (perStateProvisions : FactStatus) :
    (article80Paragraph2.expected subjectIsCivilServant perStateProvisions).first = (subjectIsCivilServant.and perStateProvisions) :=
  rfl

@[legal_model] def article80Paragraph3 :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 80, "3"⟩, "公务员按照国家规定享受住房、医疗等补贴、补助。"⟩
     methods := [.literal]
     conclusion := "公务员按照国家规定享受住房、医疗等补贴、补助。"
     scopeNote := "只核第80条第3款补贴补助两类：公务员按照国家规定时第一项为享受住房补贴、补助、第二项为享受医疗补贴、补助；等补贴补助的其他类别与金额不在本条结论内。"
     externalFacts := ["主体是否为公务员", "是否按照国家规定"] },
   fun subjectIsCivilServant perStateProvisions => ⟨(subjectIsCivilServant.and perStateProvisions), (subjectIsCivilServant.and perStateProvisions), .negated, .negated⟩⟩

theorem article80Paragraph3_established :
    article80Paragraph3.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article80Paragraph3.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article80Paragraph3.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph3_gates :
    (article80Paragraph3.expected .undetermined .undetermined).first = .undetermined ∧
    (article80Paragraph3.expected .negated .negated).first = .negated := by
  decide

theorem article80Paragraph3_characterization (subjectIsCivilServant : FactStatus) (perStateProvisions : FactStatus) :
    (article80Paragraph3.expected subjectIsCivilServant perStateProvisions).first = (subjectIsCivilServant.and perStateProvisions) :=
  rfl

@[legal_model] def article80Paragraph4 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 80, "4"⟩, "公务员在定期考核中被确定为优秀、称职的，按照国家规定享受年终奖金。"⟩
     methods := [.literal]
     conclusion := "公务员在定期考核中被确定为优秀、称职的，按照国家规定享受年终奖金。"
     scopeNote := "只核第80条第4款年终奖金：公务员在定期考核中被确定为优秀或者称职并按照国家规定时第一项为享受年终奖金触发；优秀与称职并列独立入参，任一确立时奖金触发仍确立，奖金金额不在本条结论内。"
     externalFacts := ["主体是否为公务员", "定期考核是否被确定为优秀", "定期考核是否被确定为称职", "是否按照国家规定"] },
   fun subjectIsCivilServant assessmentExcellent assessmentCompetent perStateProvisions => ⟨((subjectIsCivilServant.and (assessmentExcellent.or assessmentCompetent)).and perStateProvisions), .negated, .negated, .negated⟩⟩

theorem article80Paragraph4_established :
    article80Paragraph4.expected .established .undetermined .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article80Paragraph4.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article80Paragraph4.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph4_gates :
    (article80Paragraph4.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article80Paragraph4.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article80Paragraph4_characterization (subjectIsCivilServant : FactStatus) (assessmentExcellent : FactStatus) (assessmentCompetent : FactStatus) (perStateProvisions : FactStatus) :
    (article80Paragraph4.expected subjectIsCivilServant assessmentExcellent assessmentCompetent perStateProvisions).first = ((subjectIsCivilServant.and (assessmentExcellent.or assessmentCompetent)).and perStateProvisions) :=
  rfl

@[legal_model] def article80Paragraph5 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 80, "5"⟩, "公务员工资应当按时足额发放。"⟩
     methods := [.literal]
     conclusion := "公务员工资应当按时足额发放。"
     scopeNote := "只核第80条第5款工资发放两项：主体为公务员工资时第一项为应当按时发放、第二项为应当足额发放；发放日期与足额的核定金额不在本条结论内。"
     externalFacts := ["主体是否为公务员工资"] },
   fun subjectIsCivilServantWage => ⟨subjectIsCivilServantWage, subjectIsCivilServantWage, .negated, .negated⟩⟩

theorem article80Paragraph5_established :
    article80Paragraph5.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article80Paragraph5.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article80Paragraph5.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph5_gates :
    (article80Paragraph5.expected .undetermined).first = .undetermined ∧
    (article80Paragraph5.expected .negated).first = .negated := by
  decide

theorem article80Paragraph5_characterization (subjectIsCivilServantWage : FactStatus) :
    (article80Paragraph5.expected subjectIsCivilServantWage).first = subjectIsCivilServantWage :=
  rfl

@[legal_model] def article81Paragraph1 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 81, "1"⟩, "公务员的工资水平应当与国民经济发展相协调、与社会进步相适应。"⟩
     methods := [.literal]
     conclusion := "公务员的工资水平应当与国民经济发展相协调、与社会进步相适应。"
     scopeNote := "只核第81条第1款工资水平两项要求：主体为公务员的工资水平时第一项为应当与国民经济发展相协调、第二项为应当与社会进步相适应；协调与适应的量化标准不在本条结论内。"
     externalFacts := ["主体是否为公务员的工资水平"] },
   fun subjectIsCivilServantWageLevel => ⟨subjectIsCivilServantWageLevel, subjectIsCivilServantWageLevel, .negated, .negated⟩⟩

theorem article81Paragraph1_established :
    article81Paragraph1.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article81Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article81Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article81Paragraph1_gates :
    (article81Paragraph1.expected .undetermined).first = .undetermined ∧
    (article81Paragraph1.expected .negated).first = .negated := by
  decide

theorem article81Paragraph1_characterization (subjectIsCivilServantWageLevel : FactStatus) :
    (article81Paragraph1.expected subjectIsCivilServantWageLevel).first = subjectIsCivilServantWageLevel :=
  rfl

@[legal_model] def article81Paragraph2 :
    LegalModel (FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 81, "2"⟩, "国家实行工资调查制度，定期进行公务员和企业相当人员工资水平的调查比较，并将工资调查比较结果作为调整公务员工资水平的依据。"⟩
     methods := [.literal]
     conclusion := "国家实行工资调查制度，定期进行公务员和企业相当人员工资水平的调查比较，并将工资调查比较结果作为调整公务员工资水平的依据。"
     scopeNote := "只核第81条第2款工资调查三项：主体为国家时第一项为实行工资调查制度、第二项为定期进行公务员和企业相当人员工资水平的调查比较、第三项为将调查比较结果作为调整公务员工资水平的依据；调查周期与相当人员范围不在本条结论内。"
     externalFacts := ["主体是否为国家"] },
   fun subjectIsState => ⟨subjectIsState, subjectIsState, subjectIsState, .negated⟩⟩

theorem article81Paragraph2_established :
    article81Paragraph2.expected .established = ⟨.established, .established, .established, .negated⟩ ∧
    article81Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article81Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article81Paragraph2_gates :
    (article81Paragraph2.expected .undetermined).first = .undetermined ∧
    (article81Paragraph2.expected .negated).first = .negated := by
  decide

theorem article81Paragraph2_characterization (subjectIsState : FactStatus) :
    (article81Paragraph2.expected subjectIsState).first = subjectIsState :=
  rfl

@[legal_model] def article82Paragraph1Welfare :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 82, "1"⟩, "公务员按照国家规定享受福利待遇。"⟩
     methods := [.literal]
     conclusion := "公务员按照国家规定享受福利待遇。"
     scopeNote := "只核第82条第1款前句福利待遇：公务员按照国家规定时第一项为享受福利待遇触发；福利项目与金额不在本条结论内。"
     externalFacts := ["主体是否为公务员", "是否按照国家规定"] },
   fun subjectIsCivilServant perStateProvisions => ⟨(subjectIsCivilServant.and perStateProvisions), .negated, .negated, .negated⟩⟩

theorem article82Paragraph1Welfare_established :
    article82Paragraph1Welfare.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article82Paragraph1Welfare.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article82Paragraph1Welfare.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article82Paragraph1Welfare_gates :
    (article82Paragraph1Welfare.expected .undetermined .undetermined).first = .undetermined ∧
    (article82Paragraph1Welfare.expected .negated .negated).first = .negated := by
  decide

theorem article82Paragraph1Welfare_characterization (subjectIsCivilServant : FactStatus) (perStateProvisions : FactStatus) :
    (article82Paragraph1Welfare.expected subjectIsCivilServant perStateProvisions).first = (subjectIsCivilServant.and perStateProvisions) :=
  rfl

@[legal_model] def article82Paragraph1Raise :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 82, "1"⟩, "国家根据经济社会发展水平提高公务员的福利待遇。"⟩
     methods := [.literal]
     conclusion := "国家根据经济社会发展水平提高公务员的福利待遇。"
     scopeNote := "只核第82条第1款后句提高福利：国家根据经济社会发展水平时第一项为提高公务员的福利待遇触发；提高幅度不在本条结论内。"
     externalFacts := ["主体是否为国家", "是否根据经济社会发展水平"] },
   fun subjectIsState perEconomicSocialDevelopmentLevel => ⟨(subjectIsState.and perEconomicSocialDevelopmentLevel), .negated, .negated, .negated⟩⟩

theorem article82Paragraph1Raise_established :
    article82Paragraph1Raise.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article82Paragraph1Raise.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article82Paragraph1Raise.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article82Paragraph1Raise_gates :
    (article82Paragraph1Raise.expected .undetermined .undetermined).first = .undetermined ∧
    (article82Paragraph1Raise.expected .negated .negated).first = .negated := by
  decide

theorem article82Paragraph1Raise_characterization (subjectIsState : FactStatus) (perEconomicSocialDevelopmentLevel : FactStatus) :
    (article82Paragraph1Raise.expected subjectIsState perEconomicSocialDevelopmentLevel).first = (subjectIsState.and perEconomicSocialDevelopmentLevel) :=
  rfl

@[legal_model] def article82Paragraph2HoursLeave :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 82, "2"⟩, "公务员执行国家规定的工时制度，按照国家规定享受休假。"⟩
     methods := [.literal]
     conclusion := "公务员执行国家规定的工时制度，按照国家规定享受休假。"
     scopeNote := "只核第82条第2款前句工时与休假：主体为公务员时第一项为执行国家规定的工时制度，公务员按照国家规定时第二项为享受休假；工时与休假的具体天数不在本条结论内。"
     externalFacts := ["主体是否为公务员", "是否按照国家规定"] },
   fun subjectIsCivilServant perStateProvisions => ⟨subjectIsCivilServant, (subjectIsCivilServant.and perStateProvisions), .negated, .negated⟩⟩

theorem article82Paragraph2HoursLeave_established :
    article82Paragraph2HoursLeave.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article82Paragraph2HoursLeave.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article82Paragraph2HoursLeave.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article82Paragraph2HoursLeave_gates :
    (article82Paragraph2HoursLeave.expected .undetermined .undetermined).first = .undetermined ∧
    (article82Paragraph2HoursLeave.expected .negated .negated).first = .negated := by
  decide

theorem article82Paragraph2HoursLeave_characterization (subjectIsCivilServant : FactStatus) (perStateProvisions : FactStatus) :
    (article82Paragraph2HoursLeave.expected subjectIsCivilServant perStateProvisions).first = subjectIsCivilServant :=
  rfl

@[legal_model] def article82Paragraph2Overtime :
    LegalModel (FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 82, "2"⟩, "公务员在法定工作日之外加班的，应当给予相应的补休，不能补休的按照国家规定给予补助。"⟩
     methods := [.literal]
     conclusion := "公务员在法定工作日之外加班的，应当给予相应的补休，不能补休的按照国家规定给予补助。"
     scopeNote := "只核第82条第2款后句加班补休与补助分流：法定工作日之外加班且能够补休时第一项为应当给予相应的补休，加班且不能补休并按照国家规定时第二项为给予补助；不能补休未定时两项均保留未定、不塌陷为任一确定处置，补休时长与补助金额不在本条结论内。"
     externalFacts := ["是否在法定工作日之外加班", "是否不能补休", "是否按照国家规定"] },
   fun overtimeOutsideStatutoryWorkday cannotTakeCompensatoryRest perStateProvisions => ⟨(overtimeOutsideStatutoryWorkday.and cannotTakeCompensatoryRest.not), ((overtimeOutsideStatutoryWorkday.and cannotTakeCompensatoryRest).and perStateProvisions), .negated, .negated⟩⟩

theorem article82Paragraph2Overtime_established :
    article82Paragraph2Overtime.expected .established .negated .undetermined = ⟨.established, .negated, .negated, .negated⟩ ∧
    article82Paragraph2Overtime.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article82Paragraph2Overtime.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article82Paragraph2Overtime_gates :
    (article82Paragraph2Overtime.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article82Paragraph2Overtime.expected .negated .negated .negated).first = .negated := by
  decide

theorem article82Paragraph2Overtime_characterization (overtimeOutsideStatutoryWorkday : FactStatus) (cannotTakeCompensatoryRest : FactStatus) (perStateProvisions : FactStatus) :
    (article82Paragraph2Overtime.expected overtimeOutsideStatutoryWorkday cannotTakeCompensatoryRest perStateProvisions).first = (overtimeOutsideStatutoryWorkday.and cannotTakeCompensatoryRest.not) :=
  rfl

@[legal_model] def article83Paragraph1 :
    LegalModel (FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 83, "1"⟩, "公务员依法参加社会保险，按照国家规定享受保险待遇。"⟩
     methods := [.literal]
     conclusion := "公务员依法参加社会保险，按照国家规定享受保险待遇。"
     scopeNote := "只核第83条第1款社会保险两项：主体为公务员时第一项为依法参加社会保险，公务员按照国家规定时第二项为享受保险待遇；险种与待遇金额不在本条结论内。"
     externalFacts := ["主体是否为公务员", "是否按照国家规定"] },
   fun subjectIsCivilServant perStateProvisions => ⟨subjectIsCivilServant, (subjectIsCivilServant.and perStateProvisions), .negated, .negated⟩⟩

theorem article83Paragraph1_established :
    article83Paragraph1.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article83Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article83Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article83Paragraph1_gates :
    (article83Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article83Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article83Paragraph1_characterization (subjectIsCivilServant : FactStatus) (perStateProvisions : FactStatus) :
    (article83Paragraph1.expected subjectIsCivilServant perStateProvisions).first = subjectIsCivilServant :=
  rfl

@[legal_model] def article83Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 83, "2"⟩, "公务员因公牺牲或者病故的，其亲属享受国家规定的抚恤和优待。"⟩
     methods := [.literal]
     conclusion := "公务员因公牺牲或者病故的，其亲属享受国家规定的抚恤和优待。"
     scopeNote := "只核第83条第2款抚恤优待：公务员因公牺牲或者病故且主体为其亲属时第一项为享受国家规定的抚恤、第二项为享受国家规定的优待；因公牺牲与病故并列独立入参，任一确立时两项仍确立，抚恤优待金额不在本条结论内。"
     externalFacts := ["公务员是否因公牺牲", "公务员是否病故", "主体是否为公务员的亲属"] },
   fun diedInLineOfDuty diedOfIllness subjectIsRelative => ⟨((diedInLineOfDuty.or diedOfIllness).and subjectIsRelative), ((diedInLineOfDuty.or diedOfIllness).and subjectIsRelative), .negated, .negated⟩⟩

theorem article83Paragraph2_established :
    article83Paragraph2.expected .undetermined .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article83Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article83Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article83Paragraph2_gates :
    (article83Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article83Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article83Paragraph2_characterization (diedInLineOfDuty : FactStatus) (diedOfIllness : FactStatus) (subjectIsRelative : FactStatus) :
    (article83Paragraph2.expected diedInLineOfDuty diedOfIllness subjectIsRelative).first = ((diedInLineOfDuty.or diedOfIllness).and subjectIsRelative) :=
  rfl

@[legal_model] def article84Policy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 84, "1"⟩, "任何机关不得违反国家规定自行更改公务员工资、福利、保险政策，擅自提高或者降低公务员的工资、福利、保险待遇。"⟩
     methods := [.literal]
     conclusion := "任何机关不得违反国家规定自行更改公务员工资、福利、保险政策，擅自提高或者降低公务员的工资、福利、保险待遇。"
     scopeNote := "只核第84条前句两项禁止：任何机关违反国家规定自行更改公务员工资、福利、保险政策时第一项为该更改禁止触发，擅自提高或者降低工资、福利、保险待遇时第二项为该擅自调整禁止触发；提高与降低并列独立入参，任一确立时第二项仍确立。"
     externalFacts := ["主体是否为机关", "是否违反国家规定自行更改公务员工资、福利、保险政策", "是否擅自提高公务员的工资、福利、保险待遇", "是否擅自降低公务员的工资、福利、保险待遇"] },
   fun subjectIsOrgan changesPolicyViolatingStateProvisions unauthorizedRaise unauthorizedLower => ⟨(subjectIsOrgan.and changesPolicyViolatingStateProvisions), (subjectIsOrgan.and (unauthorizedRaise.or unauthorizedLower)), .negated, .negated⟩⟩

theorem article84Policy_established :
    article84Policy.expected .established .established .undetermined .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article84Policy.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article84Policy.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article84Policy_gates :
    (article84Policy.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article84Policy.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article84Policy_characterization (subjectIsOrgan : FactStatus) (changesPolicyViolatingStateProvisions : FactStatus) (unauthorizedRaise : FactStatus) (unauthorizedLower : FactStatus) :
    (article84Policy.expected subjectIsOrgan changesPolicyViolatingStateProvisions unauthorizedRaise unauthorizedLower).first = (subjectIsOrgan.and changesPolicyViolatingStateProvisions) :=
  rfl

@[legal_model] def article84Wage :
    LegalModel (FactStatus → FactStatus → FactStatus → RecusalWelfareOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 84, "1"⟩, "任何机关不得扣减或者拖欠公务员的工资。"⟩
     methods := [.literal]
     conclusion := "任何机关不得扣减或者拖欠公务员的工资。"
     scopeNote := "只核第84条后句工资禁止：任何机关扣减或者拖欠公务员的工资时第一项为该扣减拖欠禁止触发；扣减与拖欠并列独立入参，任一确立时禁止仍确立。"
     externalFacts := ["主体是否为机关", "是否扣减公务员的工资", "是否拖欠公务员的工资"] },
   fun subjectIsOrgan deductsWage delaysWage => ⟨(subjectIsOrgan.and (deductsWage.or delaysWage)), .negated, .negated, .negated⟩⟩

theorem article84Wage_established :
    article84Wage.expected .established .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article84Wage.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article84Wage.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article84Wage_gates :
    (article84Wage.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article84Wage.expected .negated .negated .negated).first = .negated := by
  decide

theorem article84Wage_characterization (subjectIsOrgan : FactStatus) (deductsWage : FactStatus) (delaysWage : FactStatus) :
    (article84Wage.expected subjectIsOrgan deductsWage delaysWage).first = (subjectIsOrgan.and (deductsWage.or delaysWage)) :=
  rfl

end CnLaw.Semantics.Administrative.CivilServant.RecusalWelfare
