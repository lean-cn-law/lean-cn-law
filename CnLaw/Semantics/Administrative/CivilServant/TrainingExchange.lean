import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第66至73条 · 培训与交流

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款及第65条不触碰；本专题
接续其未覆盖的第66至73条培训与交流。

本专题只核第66至73条：第66条分类分级培训与培训
机构；第67条初任、任职、专门业务与在职培训及
优秀年轻公务员培训；第68条培训登记管理、时间
确定与考核任职晋升依据；第69条交流制度与交流
方式；第70条调入许可与调任人选条件、考察审批；
第71条转任条件与跨地区跨部门、机关内转任及
公开遴选；第72条挂职选派与人事关系；第73条
服从交流决定与本人申请交流审批。第69条第2款
镜像规范层原文含损坏字符，未建模并在此披露，
不补造引文；第70条第1款引文半角逗号系镜像原文
照录。并列主体、对象与处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为
否定、也不污染无关结论。或者关系不建模为同时
必然发生，可以系裁量许可、不建模为必然。结论
字段依次为第一至第四项义务、许可或者触发状态，
未设该项者记为否定；否定只表示本条该项未触发，
不表示其他条文无相应义务或者权利，见各模型
范围说明。第67条第1款任职培训以任职后完整月数
入参，恰满十二个月按一年内编码，含周年日口径
待法学复核。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.TrainingExchange
open CnLaw CnLaw.Organization

/-- 培训与交流结论：第一至第四项义务、许可或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure TrainingExchangeOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article66Paragraph1 :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 66, "1"⟩, "机关根据公务员工作职责的要求和提高公务员素质的需要，对公务员进行分类分级培训。"⟩
     methods := [.literal]
     conclusion := "机关根据公务员工作职责的要求和提高公务员素质的需要，对公务员进行分类分级培训。"
     scopeNote := "只核第66条第1款分类分级培训义务：机关根据公务员工作职责的要求和提高公务员素质的需要时第一项为对公务员进行分类分级培训触发；工作职责要求与素质提高需要系培训依据、合并为带本条限定的外部事实，分类分级之具体类别不在本条结论内。"
     externalFacts := ["主体是否为机关", "是否根据公务员工作职责的要求和提高公务员素质的需要"] },
   fun subjectIsOrgan trainingBasisArticle66 => ⟨(subjectIsOrgan.and trainingBasisArticle66), .negated, .negated, .negated⟩⟩

theorem article66Paragraph1_established :
    article66Paragraph1.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article66Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article66Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article66Paragraph1_gates :
    (article66Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article66Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article66Paragraph1_characterization (subjectIsOrgan : FactStatus) (trainingBasisArticle66 : FactStatus) :
    (article66Paragraph1.expected subjectIsOrgan trainingBasisArticle66).first = (subjectIsOrgan.and trainingBasisArticle66) :=
  rfl


@[legal_model] def article66Paragraph2StateInstitutions :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 66, "2"⟩, "国家建立专门的公务员培训机构。"⟩
     methods := [.literal]
     conclusion := "国家建立专门的公务员培训机构。"
     scopeNote := "只核第66条第2款前句国家建立专门培训机构：主体为国家时第一项为建立专门的公务员培训机构触发；机构设置层级与数量不在本条结论内。"
     externalFacts := ["主体是否为国家"] },
   fun subjectIsState => ⟨subjectIsState, .negated, .negated, .negated⟩⟩

theorem article66Paragraph2StateInstitutions_established :
    article66Paragraph2StateInstitutions.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article66Paragraph2StateInstitutions.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article66Paragraph2StateInstitutions.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article66Paragraph2StateInstitutions_gates :
    (article66Paragraph2StateInstitutions.expected .undetermined).first = .undetermined ∧
    (article66Paragraph2StateInstitutions.expected .negated).first = .negated := by
  decide

theorem article66Paragraph2StateInstitutions_characterization (subjectIsState : FactStatus) :
    (article66Paragraph2StateInstitutions.expected subjectIsState).first = subjectIsState :=
  rfl


@[legal_model] def article66Paragraph2Delegation :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 66, "2"⟩, "机关根据需要也可以委托其他培训机构承担公务员培训任务。"⟩
     methods := [.literal]
     conclusion := "机关根据需要也可以委托其他培训机构承担公务员培训任务。"
     scopeNote := "只核第66条第2款后句委托培训许可：机关根据需要时第一项为可以委托其他培训机构承担公务员培训任务之许可触发，可以系裁量许可、不建模为必然委托；其他培训机构之资质不在本条结论内。"
     externalFacts := ["主体是否为机关", "是否根据需要委托其他培训机构"] },
   fun subjectIsOrgan delegationNeed => ⟨(subjectIsOrgan.and delegationNeed), .negated, .negated, .negated⟩⟩

theorem article66Paragraph2Delegation_established :
    article66Paragraph2Delegation.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article66Paragraph2Delegation.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article66Paragraph2Delegation.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article66Paragraph2Delegation_gates :
    (article66Paragraph2Delegation.expected .undetermined .undetermined).first = .undetermined ∧
    (article66Paragraph2Delegation.expected .negated .negated).first = .negated := by
  decide

theorem article66Paragraph2Delegation_characterization (subjectIsOrgan : FactStatus) (delegationNeed : FactStatus) :
    (article66Paragraph2Delegation.expected subjectIsOrgan delegationNeed).first = (subjectIsOrgan.and delegationNeed) :=
  rfl


@[legal_model] def article67Paragraph1NewRecruit :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 67, "1"⟩, "机关对新录用人员应当在试用期内进行初任培训；"⟩
     methods := [.literal]
     conclusion := "机关对新录用人员应当在试用期内进行初任培训；"
     scopeNote := "只核第67条第1款初任培训：新录用人员在试用期内时第一项为机关进行初任培训触发；试用期起止认定不在本条结论内，引文句末分号系镜像原文。"
     externalFacts := ["是否为新录用人员", "是否在试用期内"] },
   fun newlyRecruited withinProbation => ⟨(newlyRecruited.and withinProbation), .negated, .negated, .negated⟩⟩

theorem article67Paragraph1NewRecruit_established :
    article67Paragraph1NewRecruit.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article67Paragraph1NewRecruit.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article67Paragraph1NewRecruit.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph1NewRecruit_gates :
    (article67Paragraph1NewRecruit.expected .undetermined .undetermined).first = .undetermined ∧
    (article67Paragraph1NewRecruit.expected .negated .negated).first = .negated := by
  decide

theorem article67Paragraph1NewRecruit_characterization (newlyRecruited : FactStatus) (withinProbation : FactStatus) :
    (article67Paragraph1NewRecruit.expected newlyRecruited withinProbation).first = (newlyRecruited.and withinProbation) :=
  rfl


@[legal_model] def article67Paragraph1LeadershipPromotion :
    LegalModel (FactStatus → FactStatus → Nat → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 67, "1"⟩, "对晋升领导职务的公务员应当在任职前或者任职后一年内进行任职培训；"⟩
     methods := [.literal]
     conclusion := "对晋升领导职务的公务员应当在任职前或者任职后一年内进行任职培训；"
     scopeNote := "只核第67条第1款任职培训时限：晋升领导职务的公务员在任职前或者任职后完整月数不超过十二个月时第一项为任职培训触发；任职后恰满十二个月按一年内编码，含周年日口径待法学复核，任职前未定但任职后未满一年时时限仍确立。"
     externalFacts := ["是否为晋升领导职务的公务员", "是否在任职前", "任职后完整月数"] },
   fun promotedToLeadership beforeTakingOffice monthsAfterTakingOffice => ⟨(promotedToLeadership.and (beforeTakingOffice.or (if monthsAfterTakingOffice ≤ 12 then .established else .negated))), .negated, .negated, .negated⟩⟩

theorem article67Paragraph1LeadershipPromotion_established :
    article67Paragraph1LeadershipPromotion.expected .established .undetermined 12 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article67Paragraph1LeadershipPromotion.expected .established .negated 13 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article67Paragraph1LeadershipPromotion.expected .established .established 99 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article67Paragraph1LeadershipPromotion.expected .undetermined .undetermined 0 = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph1LeadershipPromotion_gates :
    (article67Paragraph1LeadershipPromotion.expected .undetermined .undetermined 0).first = .undetermined ∧
    (article67Paragraph1LeadershipPromotion.expected .negated .negated 0).first = .negated := by
  decide

theorem article67Paragraph1LeadershipPromotion_characterization (promotedToLeadership : FactStatus) (beforeTakingOffice : FactStatus) (monthsAfterTakingOffice : Nat) :
    (article67Paragraph1LeadershipPromotion.expected promotedToLeadership beforeTakingOffice monthsAfterTakingOffice).first = (promotedToLeadership.and (beforeTakingOffice.or (if monthsAfterTakingOffice ≤ 12 then .established else .negated))) :=
  rfl


@[legal_model] def article67Paragraph1SpecialWork :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 67, "1"⟩, "对从事专项工作的公务员应当进行专门业务培训；"⟩
     methods := [.literal]
     conclusion := "对从事专项工作的公务员应当进行专门业务培训；"
     scopeNote := "只核第67条第1款专门业务培训：从事专项工作的公务员时第一项为专门业务培训触发；专项工作之范围认定不在本条结论内，引文句末分号系镜像原文。"
     externalFacts := ["是否为从事专项工作的公务员"] },
   fun engagedInSpecialWork => ⟨engagedInSpecialWork, .negated, .negated, .negated⟩⟩

theorem article67Paragraph1SpecialWork_established :
    article67Paragraph1SpecialWork.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article67Paragraph1SpecialWork.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article67Paragraph1SpecialWork.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph1SpecialWork_gates :
    (article67Paragraph1SpecialWork.expected .undetermined).first = .undetermined ∧
    (article67Paragraph1SpecialWork.expected .negated).first = .negated := by
  decide

theorem article67Paragraph1SpecialWork_characterization (engagedInSpecialWork : FactStatus) :
    (article67Paragraph1SpecialWork.expected engagedInSpecialWork).first = engagedInSpecialWork :=
  rfl


@[legal_model] def article67Paragraph1InService :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 67, "1"⟩, "对全体公务员应当进行提高政治素质和工作能力、更新知识的在职培训，其中对专业技术类公务员应当进行专业技术培训。"⟩
     methods := [.literal]
     conclusion := "对全体公务员应当进行提高政治素质和工作能力、更新知识的在职培训，其中对专业技术类公务员应当进行专业技术培训。"
     scopeNote := "只核第67条第1款在职培训两项：全体公务员第一项为提高政治素质和工作能力、更新知识的在职培训触发，专业技术类公务员第二项为专业技术培训触发；两项并列独立，专业技术类身份未定不污染第一项。"
     externalFacts := ["主体是否为公务员", "是否为专业技术类公务员"] },
   fun subjectIsCivilServant professionalTechnicalCategory => ⟨subjectIsCivilServant, (subjectIsCivilServant.and professionalTechnicalCategory), .negated, .negated⟩⟩

theorem article67Paragraph1InService_established :
    article67Paragraph1InService.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article67Paragraph1InService.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article67Paragraph1InService.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph1InService_gates :
    (article67Paragraph1InService.expected .undetermined .undetermined).first = .undetermined ∧
    (article67Paragraph1InService.expected .negated .negated).first = .negated := by
  decide

theorem article67Paragraph1InService_characterization (subjectIsCivilServant : FactStatus) (professionalTechnicalCategory : FactStatus) :
    (article67Paragraph1InService.expected subjectIsCivilServant professionalTechnicalCategory).first = subjectIsCivilServant ∧
    (article67Paragraph1InService.expected subjectIsCivilServant professionalTechnicalCategory).second = (subjectIsCivilServant.and professionalTechnicalCategory) :=
  ⟨rfl, rfl⟩


@[legal_model] def article67Paragraph2 :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 67, "2"⟩, "国家有计划地加强对优秀年轻公务员的培训。"⟩
     methods := [.literal]
     conclusion := "国家有计划地加强对优秀年轻公务员的培训。"
     scopeNote := "只核第67条第2款优秀年轻公务员培训：主体为国家且对象为优秀年轻公务员时第一项为有计划地加强培训触发；优秀与年轻之认定标准不在本条结论内。"
     externalFacts := ["主体是否为国家", "对象是否为优秀年轻公务员"] },
   fun subjectIsState outstandingYoungCivilServant => ⟨(subjectIsState.and outstandingYoungCivilServant), .negated, .negated, .negated⟩⟩

theorem article67Paragraph2_established :
    article67Paragraph2.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article67Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article67Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph2_gates :
    (article67Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article67Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article67Paragraph2_characterization (subjectIsState : FactStatus) (outstandingYoungCivilServant : FactStatus) :
    (article67Paragraph2.expected subjectIsState outstandingYoungCivilServant).first = (subjectIsState.and outstandingYoungCivilServant) :=
  rfl


@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 68, "1"⟩, "公务员的培训实行登记管理。"⟩
     methods := [.literal]
     conclusion := "公务员的培训实行登记管理。"
     scopeNote := "只核第68条第1款培训登记管理：公务员培训时第一项为实行登记管理触发；登记内容与程序不在本条结论内。"
     externalFacts := ["是否为公务员的培训"] },
   fun civilServantTraining => ⟨civilServantTraining, .negated, .negated, .negated⟩⟩

theorem article68Paragraph1_established :
    article68Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article68Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article68Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article68Paragraph1_gates :
    (article68Paragraph1.expected .undetermined).first = .undetermined ∧
    (article68Paragraph1.expected .negated).first = .negated := by
  decide

theorem article68Paragraph1_characterization (civilServantTraining : FactStatus) :
    (article68Paragraph1.expected civilServantTraining).first = civilServantTraining :=
  rfl


@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 68, "2"⟩, "公务员参加培训的时间由公务员主管部门按照本法第六十七条规定的培训要求予以确定。"⟩
     methods := [.literal]
     conclusion := "公务员参加培训的时间由公务员主管部门按照本法第六十七条规定的培训要求予以确定。"
     scopeNote := "只核第68条第2款培训时间确定：第一项为由公务员主管部门按照本法第六十七条规定的培训要求确定公务员参加培训的时间触发；第六十七条培训要求以带该条限定的外部事实入参，具体时间数值不在本条结论内。"
     externalFacts := ["是否按照本法第六十七条规定的培训要求"] },
   fun trainingRequirementArticle67 => ⟨trainingRequirementArticle67, .negated, .negated, .negated⟩⟩

theorem article68Paragraph2_established :
    article68Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article68Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article68Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article68Paragraph2_gates :
    (article68Paragraph2.expected .undetermined).first = .undetermined ∧
    (article68Paragraph2.expected .negated).first = .negated := by
  decide

theorem article68Paragraph2_characterization (trainingRequirementArticle67 : FactStatus) :
    (article68Paragraph2.expected trainingRequirementArticle67).first = trainingRequirementArticle67 :=
  rfl


@[legal_model] def article68Paragraph3 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 68, "3"⟩, "公务员培训情况、学习成绩作为公务员考核的内容和任职、晋升的依据之一。"⟩
     methods := [.literal]
     conclusion := "公务员培训情况、学习成绩作为公务员考核的内容和任职、晋升的依据之一。"
     scopeNote := "只核第68条第3款培训情况与学习成绩用途两项：第一项为作为公务员考核的内容触发，第二项为作为任职、晋升的依据之一触发；依据之一不建模为唯一依据，权重不在本条结论内。"
     externalFacts := ["是否为公务员培训情况、学习成绩"] },
   fun trainingRecordAndResults => ⟨trainingRecordAndResults, trainingRecordAndResults, .negated, .negated⟩⟩

theorem article68Paragraph3_established :
    article68Paragraph3.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article68Paragraph3.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article68Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article68Paragraph3_gates :
    (article68Paragraph3.expected .undetermined).first = .undetermined ∧
    (article68Paragraph3.expected .negated).first = .negated := by
  decide

theorem article68Paragraph3_characterization (trainingRecordAndResults : FactStatus) :
    (article68Paragraph3.expected trainingRecordAndResults).first = trainingRecordAndResults ∧
    (article68Paragraph3.expected trainingRecordAndResults).second = trainingRecordAndResults :=
  ⟨rfl, rfl⟩


@[legal_model] def article69Paragraph1 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 69, "1"⟩, "国家实行公务员交流制度。"⟩
     methods := [.literal]
     conclusion := "国家实行公务员交流制度。"
     scopeNote := "只核第69条第1款交流制度：主体为国家时第一项为实行公务员交流制度触发；制度具体内容由本法后续条文规定、不在本条结论内。"
     externalFacts := ["主体是否为国家"] },
   fun subjectIsState => ⟨subjectIsState, .negated, .negated, .negated⟩⟩

theorem article69Paragraph1_established :
    article69Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article69Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article69Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article69Paragraph1_gates :
    (article69Paragraph1.expected .undetermined).first = .undetermined ∧
    (article69Paragraph1.expected .negated).first = .negated := by
  decide

theorem article69Paragraph1_characterization (subjectIsState : FactStatus) :
    (article69Paragraph1.expected subjectIsState).first = subjectIsState :=
  rfl


@[legal_model] def article69Paragraph3 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 69, "3"⟩, "交流的方式包括调任、转任。"⟩
     methods := [.literal]
     conclusion := "交流的方式包括调任、转任。"
     scopeNote := "只核第69条第3款交流方式两项：第一项为调任系交流方式、第二项为转任系交流方式，均以本条所称交流为门控；包括字样是否穷尽其他方式待法学复核，不建模为穷尽。"
     externalFacts := ["是否为本法第六十九条所称交流"] },
   fun exchangeUnderArticle69 => ⟨exchangeUnderArticle69, exchangeUnderArticle69, .negated, .negated⟩⟩

theorem article69Paragraph3_established :
    article69Paragraph3.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article69Paragraph3.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article69Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article69Paragraph3_gates :
    (article69Paragraph3.expected .undetermined).first = .undetermined ∧
    (article69Paragraph3.expected .negated).first = .negated := by
  decide

theorem article69Paragraph3_characterization (exchangeUnderArticle69 : FactStatus) :
    (article69Paragraph3.expected exchangeUnderArticle69).first = exchangeUnderArticle69 ∧
    (article69Paragraph3.expected exchangeUnderArticle69).second = exchangeUnderArticle69 :=
  ⟨rfl, rfl⟩


@[legal_model] def article70Paragraph1 :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 70, "1"⟩, "国有企业、高等院校和科研院所以及其他不参照本法管理的事业单位中从事公务的人员,可以调入机关担任领导职务或者四级调研员以上及其他相当层次的职级。"⟩
     methods := [.literal]
     conclusion := "国有企业、高等院校和科研院所以及其他不参照本法管理的事业单位中从事公务的人员,可以调入机关担任领导职务或者四级调研员以上及其他相当层次的职级。"
     scopeNote := "只核第70条第1款调入许可：国有企业、高等院校和科研院所以及其他不参照本法管理的事业单位中从事公务的人员，拟任领导职务或者四级调研员以上及其他相当层次的职级时第一项为可以调入机关之许可触发，可以系裁量许可；引文中半角逗号系镜像原文照录，相当层次之认定不在本条结论内。"
     externalFacts := ["是否为国有企业、高等院校和科研院所以及其他不参照本法管理的事业单位中从事公务的人员", "拟任是否为领导职务或者四级调研员以上及其他相当层次的职级"] },
   fun eligibleSourcePersonnel qualifyingPosition => ⟨(eligibleSourcePersonnel.and qualifyingPosition), .negated, .negated, .negated⟩⟩

theorem article70Paragraph1_established :
    article70Paragraph1.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article70Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article70Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article70Paragraph1_gates :
    (article70Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article70Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article70Paragraph1_characterization (eligibleSourcePersonnel : FactStatus) (qualifyingPosition : FactStatus) :
    (article70Paragraph1.expected eligibleSourcePersonnel qualifyingPosition).first = (eligibleSourcePersonnel.and qualifyingPosition) :=
  rfl


@[legal_model] def article70Paragraph2Candidate :
    LegalModel (FactStatus → FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 70, "2"⟩, "调任人选应当具备本法第十三条规定的条件和拟任职位所要求的资格条件，并不得有本法第二十六条规定的情形。"⟩
     methods := [.literal]
     conclusion := "调任人选应当具备本法第十三条规定的条件和拟任职位所要求的资格条件，并不得有本法第二十六条规定的情形。"
     scopeNote := "只核第70条第2款前句调任人选条件三项合取：具备本法第十三条规定的条件、具备拟任职位所要求的资格条件、且没有本法第二十六条规定的情形时第一项为调任人选条件满足触发；第十三条与第二十六条内容以带该条限定的外部事实入参、未在本专题重证。"
     externalFacts := ["是否具备本法第十三条规定的条件", "是否具备拟任职位所要求的资格条件", "是否有本法第二十六条规定的情形"] },
   fun article13Conditions positionQualifications article26Circumstance => ⟨((article13Conditions.and positionQualifications).and article26Circumstance.not), .negated, .negated, .negated⟩⟩

theorem article70Paragraph2Candidate_established :
    article70Paragraph2Candidate.expected .established .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article70Paragraph2Candidate.expected .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article70Paragraph2Candidate.expected .established .undetermined .negated = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article70Paragraph2Candidate_gates :
    (article70Paragraph2Candidate.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article70Paragraph2Candidate.expected .negated .negated .negated).first = .negated := by
  decide

theorem article70Paragraph2Candidate_characterization (article13Conditions : FactStatus) (positionQualifications : FactStatus) (article26Circumstance : FactStatus) :
    (article70Paragraph2Candidate.expected article13Conditions positionQualifications article26Circumstance).first = ((article13Conditions.and positionQualifications).and article26Circumstance.not) :=
  rfl


@[legal_model] def article70Paragraph2Examination :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 70, "2"⟩, "调任机关应当根据上述规定，对调任人选进行严格考察，并按照管理权限审批，必要时可以对调任人选进行考试。"⟩
     methods := [.literal]
     conclusion := "调任机关应当根据上述规定，对调任人选进行严格考察，并按照管理权限审批，必要时可以对调任人选进行考试。"
     scopeNote := "只核第70条第2款后句调任机关程序两项：第一项为对调任人选进行严格考察并按照管理权限审批触发，第二项为必要时可以对调任人选进行考试之许可触发；考试许可不建模为必然考试，考察标准不在本条结论内。"
     externalFacts := ["是否为调任人选", "是否必要时对调任人选进行考试"] },
   fun transferInCandidate examinationNecessary => ⟨transferInCandidate, (transferInCandidate.and examinationNecessary), .negated, .negated⟩⟩

theorem article70Paragraph2Examination_established :
    article70Paragraph2Examination.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article70Paragraph2Examination.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article70Paragraph2Examination.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article70Paragraph2Examination_gates :
    (article70Paragraph2Examination.expected .undetermined .undetermined).first = .undetermined ∧
    (article70Paragraph2Examination.expected .negated .negated).first = .negated := by
  decide

theorem article70Paragraph2Examination_characterization (transferInCandidate : FactStatus) (examinationNecessary : FactStatus) :
    (article70Paragraph2Examination.expected transferInCandidate examinationNecessary).first = transferInCandidate ∧
    (article70Paragraph2Examination.expected transferInCandidate examinationNecessary).second = (transferInCandidate.and examinationNecessary) :=
  ⟨rfl, rfl⟩


@[legal_model] def article71Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 71, "1"⟩, "公务员在不同职位之间转任应当具备拟任职位所要求的资格条件，在规定的编制限额和职数内进行。"⟩
     methods := [.literal]
     conclusion := "公务员在不同职位之间转任应当具备拟任职位所要求的资格条件，在规定的编制限额和职数内进行。"
     scopeNote := "只核第71条第1款转任条件三项合取：公务员在不同职位之间转任、具备拟任职位所要求的资格条件、且在规定的编制限额和职数内进行时第一项为转任条件满足触发；编制限额与职数数值不在本条结论内。"
     externalFacts := ["是否为公务员在不同职位之间转任", "是否具备拟任职位所要求的资格条件", "是否在规定的编制限额和职数内进行"] },
   fun rotationBetweenPositions positionQualifications withinEstablishmentAndPosts => ⟨((rotationBetweenPositions.and positionQualifications).and withinEstablishmentAndPosts), .negated, .negated, .negated⟩⟩

theorem article71Paragraph1_established :
    article71Paragraph1.expected .established .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article71Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article71Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article71Paragraph1_gates :
    (article71Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article71Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article71Paragraph1_characterization (rotationBetweenPositions : FactStatus) (positionQualifications : FactStatus) (withinEstablishmentAndPosts : FactStatus) :
    (article71Paragraph1.expected rotationBetweenPositions positionQualifications withinEstablishmentAndPosts).first = ((rotationBetweenPositions.and positionQualifications).and withinEstablishmentAndPosts) :=
  rfl


@[legal_model] def article71Paragraph2 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 71, "2"⟩, "对省部级正职以下的领导成员应当有计划、有重点地实行跨地区、跨部门转任。"⟩
     methods := [.literal]
     conclusion := "对省部级正职以下的领导成员应当有计划、有重点地实行跨地区、跨部门转任。"
     scopeNote := "只核第71条第2款领导成员跨地区跨部门转任：对象为省部级正职以下的领导成员时第一项为应当有计划、有重点地实行跨地区、跨部门转任触发；计划与重点之具体安排不在本条结论内。"
     externalFacts := ["对象是否为省部级正职以下的领导成员"] },
   fun leaderBelowProvincialMinisterialHead => ⟨leaderBelowProvincialMinisterialHead, .negated, .negated, .negated⟩⟩

theorem article71Paragraph2_established :
    article71Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article71Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article71Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article71Paragraph2_gates :
    (article71Paragraph2.expected .undetermined).first = .undetermined ∧
    (article71Paragraph2.expected .negated).first = .negated := by
  decide

theorem article71Paragraph2_characterization (leaderBelowProvincialMinisterialHead : FactStatus) :
    (article71Paragraph2.expected leaderBelowProvincialMinisterialHead).first = leaderBelowProvincialMinisterialHead :=
  rfl


@[legal_model] def article71Paragraph3 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 71, "3"⟩, "对担任机关内设机构领导职务和其他工作性质特殊的公务员，应当有计划地在本机关内转任。"⟩
     methods := [.literal]
     conclusion := "对担任机关内设机构领导职务和其他工作性质特殊的公务员，应当有计划地在本机关内转任。"
     scopeNote := "只核第71条第3款机关内转任：担任机关内设机构领导职务和其他工作性质特殊的公务员时第一项为应当有计划地在本机关内转任触发；工作性质特殊之认定不在本条结论内。"
     externalFacts := ["是否为担任机关内设机构领导职务和其他工作性质特殊的公务员"] },
   fun internalLeadershipOrSpecialWork => ⟨internalLeadershipOrSpecialWork, .negated, .negated, .negated⟩⟩

theorem article71Paragraph3_established :
    article71Paragraph3.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article71Paragraph3.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article71Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article71Paragraph3_gates :
    (article71Paragraph3.expected .undetermined).first = .undetermined ∧
    (article71Paragraph3.expected .negated).first = .negated := by
  decide

theorem article71Paragraph3_characterization (internalLeadershipOrSpecialWork : FactStatus) :
    (article71Paragraph3.expected internalLeadershipOrSpecialWork).first = internalLeadershipOrSpecialWork :=
  rfl


@[legal_model] def article71Paragraph4 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 71, "4"⟩, "上级机关应当注重从基层机关公开遴选公务员。"⟩
     methods := [.literal]
     conclusion := "上级机关应当注重从基层机关公开遴选公务员。"
     scopeNote := "只核第71条第4款公开遴选：主体为上级机关时第一项为应当注重从基层机关公开遴选公务员触发；注重之程度与遴选程序不在本条结论内。"
     externalFacts := ["主体是否为上级机关"] },
   fun subjectIsHigherOrgan => ⟨subjectIsHigherOrgan, .negated, .negated, .negated⟩⟩

theorem article71Paragraph4_established :
    article71Paragraph4.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article71Paragraph4.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article71Paragraph4.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article71Paragraph4_gates :
    (article71Paragraph4.expected .undetermined).first = .undetermined ∧
    (article71Paragraph4.expected .negated).first = .negated := by
  decide

theorem article71Paragraph4_characterization (subjectIsHigherOrgan : FactStatus) :
    (article71Paragraph4.expected subjectIsHigherOrgan).first = subjectIsHigherOrgan :=
  rfl


@[legal_model] def article72Paragraph1 :
    LegalModel (FactStatus → FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 72, "1"⟩, "根据工作需要，机关可以采取挂职方式选派公务员承担重大工程、重大项目、重点任务或者其他专项工作。"⟩
     methods := [.literal]
     conclusion := "根据工作需要，机关可以采取挂职方式选派公务员承担重大工程、重大项目、重点任务或者其他专项工作。"
     scopeNote := "只核第72条第1款挂职选派许可：根据工作需要时第一项为机关可以采取挂职方式选派公务员承担重大工程、重大项目、重点任务或者其他专项工作之许可触发，可以系裁量许可；四类工作系或者关系、不建模为同时承担。"
     externalFacts := ["是否根据工作需要", "是否承担重大工程、重大项目、重点任务或者其他专项工作"] },
   fun workNeed secondmentTaskArticle72 => ⟨(workNeed.and secondmentTaskArticle72), .negated, .negated, .negated⟩⟩

theorem article72Paragraph1_established :
    article72Paragraph1.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article72Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article72Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article72Paragraph1_gates :
    (article72Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article72Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article72Paragraph1_characterization (workNeed : FactStatus) (secondmentTaskArticle72 : FactStatus) :
    (article72Paragraph1.expected workNeed secondmentTaskArticle72).first = (workNeed.and secondmentTaskArticle72) :=
  rfl


@[legal_model] def article72Paragraph2 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 72, "2"⟩, "公务员在挂职期间，不改变与原机关的人事关系。"⟩
     methods := [.literal]
     conclusion := "公务员在挂职期间，不改变与原机关的人事关系。"
     scopeNote := "只核第72条第2款挂职期间人事关系：公务员在挂职期间时第一项为不改变与原机关的人事关系触发；挂职期间起止认定不在本条结论内。"
     externalFacts := ["是否为公务员在挂职期间"] },
   fun duringSecondment => ⟨duringSecondment, .negated, .negated, .negated⟩⟩

theorem article72Paragraph2_established :
    article72Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article72Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article72Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article72Paragraph2_gates :
    (article72Paragraph2.expected .undetermined).first = .undetermined ∧
    (article72Paragraph2.expected .negated).first = .negated := by
  decide

theorem article72Paragraph2_characterization (duringSecondment : FactStatus) :
    (article72Paragraph2.expected duringSecondment).first = duringSecondment :=
  rfl


@[legal_model] def article73Paragraph1 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 73, "1"⟩, "公务员应当服从机关的交流决定。"⟩
     methods := [.literal]
     conclusion := "公务员应当服从机关的交流决定。"
     scopeNote := "只核第73条第1款服从交流决定：机关作出交流决定时第一项为公务员应当服从触发；交流决定合法性审查不在本条结论内。"
     externalFacts := ["机关是否作出交流决定"] },
   fun exchangeDecisionMade => ⟨exchangeDecisionMade, .negated, .negated, .negated⟩⟩

theorem article73Paragraph1_established :
    article73Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article73Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article73Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article73Paragraph1_gates :
    (article73Paragraph1.expected .undetermined).first = .undetermined ∧
    (article73Paragraph1.expected .negated).first = .negated := by
  decide

theorem article73Paragraph1_characterization (exchangeDecisionMade : FactStatus) :
    (article73Paragraph1.expected exchangeDecisionMade).first = exchangeDecisionMade :=
  rfl


@[legal_model] def article73Paragraph2 :
    LegalModel (FactStatus → TrainingExchangeOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 73, "2"⟩, "公务员本人申请交流的，按照管理权限审批。"⟩
     methods := [.literal]
     conclusion := "公务员本人申请交流的，按照管理权限审批。"
     scopeNote := "只核第73条第2款本人申请交流审批：公务员本人申请交流时第一项为按照管理权限审批触发；审批结果不在本条结论内，不建模为必然批准。"
     externalFacts := ["是否为公务员本人申请交流"] },
   fun ownExchangeApplication => ⟨ownExchangeApplication, .negated, .negated, .negated⟩⟩

theorem article73Paragraph2_established :
    article73Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article73Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article73Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article73Paragraph2_gates :
    (article73Paragraph2.expected .undetermined).first = .undetermined ∧
    (article73Paragraph2.expected .negated).first = .negated := by
  decide

theorem article73Paragraph2_characterization (ownExchangeApplication : FactStatus) :
    (article73Paragraph2.expected ownExchangeApplication).first = ownExchangeApplication :=
  rfl

end CnLaw.Semantics.Administrative.CivilServant.TrainingExchange
