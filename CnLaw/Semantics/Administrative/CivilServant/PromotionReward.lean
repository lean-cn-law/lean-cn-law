import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第47至56条 · 职级晋升、调整降级与奖励

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款、第65条及第57至61、
66至84、91、92、94、97至110条专题不触碰；本专题
接续其未覆盖的第47至56条。

本专题只核上述十条：第47条面向社会选拔任职人选；
第48条任职前公示与任职试用期；第49条职级逐级
晋升与确定人选、公示审批；第50条不适宜不胜任
调整与年度考核不称职降级；第51条奖励条件与集体
奖励适用范围；第52条列举情形给予奖励（引言句，
列举项镜像未逐项给出）；第53条奖励五类与表彰、
一次性奖金或者其他待遇；第54条奖励决定或者
审批的权限程序；第55条纪念证书或者纪念章；
第56条列举情形撤销奖励（引言句，列举项镜像未
逐项给出）。第52、56条列举项以单一外部事实入参
并披露收窄，不编造列举项。第53条奖励种类序号
系模型编码而非法定编号。
并列主体、对象与处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。结论字段依次为
第一至第四项义务、权利、许可、禁止或者触发状态，
未设该项者记为否定；否定只表示本条该项未触发，
不表示其他条文无相应义务或者权利，见各模型
范围说明。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.PromotionReward
open CnLaw CnLaw.Organization

/-- 职级晋升、调整降级与奖励结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure PromotionRewardOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article47 :
    LegalModel (FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 47, "1"⟩, "厅局级正职以下领导职务出现空缺且本机关没有合适人选的，可以通过适当方式面向社会选拔任职人选。"⟩
     methods := [.literal]
     conclusion := "厅局级正职以下领导职务出现空缺且本机关没有合适人选的，可以通过适当方式面向社会选拔任职人选。"
     scopeNote := "只核第47条面向社会选拔许可：空缺与本机关没有合适人选合取，任一未定且另一确立时第一项为未定；可以系裁量许可、不建模为必然选拔，适当方式不在本条结论内。"
     externalFacts := ["厅局级正职以下领导职务是否出现空缺", "本机关是否没有合适人选"] },
   fun vacancyBelowBureauChief noSuitableCandidateInAgency => ⟨(vacancyBelowBureauChief.and noSuitableCandidateInAgency), .negated, .negated, .negated⟩⟩


theorem article47_established :
    article47.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article47.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article47.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article47_gates :
    (article47.expected .undetermined .undetermined).first = .undetermined ∧
    (article47.expected .negated .negated).first = .negated := by
  decide

theorem article47_characterization (vacancyBelowBureauChief : FactStatus) (noSuitableCandidateInAgency : FactStatus) :
    (article47.expected vacancyBelowBureauChief noSuitableCandidateInAgency).first = (vacancyBelowBureauChief.and noSuitableCandidateInAgency) :=
  rfl


@[legal_model] def article48 :
    LegalModel (FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 48, "1"⟩, "公务员晋升领导职务的，应当按照有关规定实行任职前公示制度和任职试用期制度。"⟩
     methods := [.literal]
     conclusion := "公务员晋升领导职务的，应当按照有关规定实行任职前公示制度和任职试用期制度。"
     scopeNote := "只核第48条：晋升领导职务确立时第一项为任职前公示制度触发、第二项为任职试用期制度触发，两项分列；公示与试用期的具体期限由有关规定确定、不在本条结论内。"
     externalFacts := ["公务员是否晋升领导职务"] },
   fun promotedToLeadershipPost => ⟨promotedToLeadershipPost, promotedToLeadershipPost, .negated, .negated⟩⟩


theorem article48_established :
    article48.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article48.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article48.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article48_gates :
    (article48.expected .undetermined).first = .undetermined ∧
    (article48.expected .negated).first = .negated := by
  decide

theorem article48_characterization (promotedToLeadershipPost : FactStatus) :
    (article48.expected promotedToLeadershipPost).first = promotedToLeadershipPost :=
  rfl


@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 49, "1"⟩, "公务员职级应当逐级晋升，根据个人德才表现、工作实绩和任职资历，参考民主推荐或者民主测评结果确定人选，经公示后，按照管理权限审批。"⟩
     methods := [.literal]
     conclusion := "公务员职级应当逐级晋升，根据个人德才表现、工作实绩和任职资历，参考民主推荐或者民主测评结果确定人选，经公示后，按照管理权限审批。"
     scopeNote := "只核第49条职级晋升：第一项为逐级晋升要求触发，第二项为确定人选须德才表现、工作实绩、任职资历合取且民主推荐与民主测评并列任一参考，第三项为经公示后按照管理权限审批触发；各因素的具体标准不在本条结论内。"
     externalFacts := ["是否办理公务员职级晋升", "个人德才表现是否符合", "工作实绩是否符合", "任职资历是否符合", "是否参考民主推荐结果", "是否参考民主测评结果", "是否已经公示"] },
   fun rankPromotion virtueAndAbility workPerformance seniority democraticRecommendation democraticEvaluation publicityCompleted => ⟨rankPromotion, (rankPromotion.and ((virtueAndAbility.and workPerformance).and (seniority.and (democraticRecommendation.or democraticEvaluation)))), ((rankPromotion.and ((virtueAndAbility.and workPerformance).and (seniority.and (democraticRecommendation.or democraticEvaluation)))).and publicityCompleted), .negated⟩⟩


theorem article49_established :
    article49.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article49.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article49.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article49_gates :
    (article49.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article49.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article49_characterization (rankPromotion : FactStatus) (virtueAndAbility : FactStatus) (workPerformance : FactStatus) (seniority : FactStatus) (democraticRecommendation : FactStatus) (democraticEvaluation : FactStatus) (publicityCompleted : FactStatus) :
    (article49.expected rankPromotion virtueAndAbility workPerformance seniority democraticRecommendation democraticEvaluation publicityCompleted).first = rankPromotion :=
  rfl


@[legal_model] def article50Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 50, "1"⟩, "对不适宜或者不胜任现任职务、职级的，应当进行调整。"⟩
     methods := [.literal]
     conclusion := "对不适宜或者不胜任现任职务、职级的，应当进行调整。"
     scopeNote := "只核第50条第1款调整：不适宜与不胜任、现任职务与现任职级四项并列独立入参，任一确立时第一项为应当进行调整触发；调整的具体方式不在本条结论内。"
     externalFacts := ["是否不适宜现任职务", "是否不适宜现任职级", "是否不胜任现任职务", "是否不胜任现任职级"] },
   fun unsuitableForPost unsuitableForRank incompetentForPost incompetentForRank => ⟨((unsuitableForPost.or unsuitableForRank).or (incompetentForPost.or incompetentForRank)), .negated, .negated, .negated⟩⟩


theorem article50Paragraph1_established :
    article50Paragraph1.expected .established .established .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article50Paragraph1_gates :
    (article50Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article50Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article50Paragraph1_characterization (unsuitableForPost : FactStatus) (unsuitableForRank : FactStatus) (incompetentForPost : FactStatus) (incompetentForRank : FactStatus) :
    (article50Paragraph1.expected unsuitableForPost unsuitableForRank incompetentForPost incompetentForRank).first = ((unsuitableForPost.or unsuitableForRank).or (incompetentForPost.or incompetentForRank)) :=
  rfl


@[legal_model] def article50Paragraph2 :
    LegalModel (FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 50, "2"⟩, "公务员在年度考核中被确定为不称职的，按照规定程序降低一个职务或者职级层次任职。"⟩
     methods := [.literal]
     conclusion := "公务员在年度考核中被确定为不称职的，按照规定程序降低一个职务或者职级层次任职。"
     scopeNote := "只核第50条第2款降级任职：年度考核不称职确立时第一项为降低一个职务或者职级层次任职触发，第二项为按照规定程序办理的合取状态，程序未定不污染降级触发本身；降低职务抑或职级的选择不在本条结论内。"
     externalFacts := ["公务员在年度考核中是否被确定为不称职", "是否按照规定程序办理"] },
   fun annualAssessmentUnqualified prescribedProcedureFollowed => ⟨annualAssessmentUnqualified, (annualAssessmentUnqualified.and prescribedProcedureFollowed), .negated, .negated⟩⟩


theorem article50Paragraph2_established :
    article50Paragraph2.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article50Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article50Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article50Paragraph2_gates :
    (article50Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article50Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article50Paragraph2_characterization (annualAssessmentUnqualified : FactStatus) (prescribedProcedureFollowed : FactStatus) :
    (article50Paragraph2.expected annualAssessmentUnqualified prescribedProcedureFollowed).first = annualAssessmentUnqualified :=
  rfl


@[legal_model] def article51Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 51, "1"⟩, "对工作表现突出，有显著成绩和贡献，或者有其他突出事迹的公务员或者公务员集体，给予奖励。"⟩
     methods := [.literal]
     conclusion := "对工作表现突出，有显著成绩和贡献，或者有其他突出事迹的公务员或者公务员集体，给予奖励。"
     scopeNote := "只核第51条第1款奖励：工作表现突出须与显著成绩和贡献或者其他突出事迹合取，公务员与公务员集体并列独立入参分别对应第一、二项；奖励种类与数额不在本条结论内。"
     externalFacts := ["工作表现是否突出", "是否有显著成绩和贡献", "是否有其他突出事迹", "对象是否为公务员", "对象是否为公务员集体"] },
   fun outstandingPerformance remarkableAchievement otherOutstandingDeed isCivilServant isCollective => ⟨((outstandingPerformance.and (remarkableAchievement.or otherOutstandingDeed)).and isCivilServant), ((outstandingPerformance.and (remarkableAchievement.or otherOutstandingDeed)).and isCollective), .negated, .negated⟩⟩


theorem article51Paragraph1_established :
    article51Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article51Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article51Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article51Paragraph1_gates :
    (article51Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article51Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article51Paragraph1_characterization (outstandingPerformance : FactStatus) (remarkableAchievement : FactStatus) (otherOutstandingDeed : FactStatus) (isCivilServant : FactStatus) (isCollective : FactStatus) :
    (article51Paragraph1.expected outstandingPerformance remarkableAchievement otherOutstandingDeed isCivilServant isCollective).first = ((outstandingPerformance.and (remarkableAchievement.or otherOutstandingDeed)).and isCivilServant) :=
  rfl


@[legal_model] def article51Paragraph2 :
    LegalModel (FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 51, "2"⟩, "公务员集体的奖励适用于按照编制序列设置的机构或者为完成专项任务组成的工作集体。"⟩
     methods := [.literal]
     conclusion := "公务员集体的奖励适用于按照编制序列设置的机构或者为完成专项任务组成的工作集体。"
     scopeNote := "只核第51条第2款集体奖励适用范围：按照编制序列设置的机构与为完成专项任务组成的工作集体并列独立入参，任一确立时第一项为集体奖励适用触发。"
     externalFacts := ["是否为按照编制序列设置的机构", "是否为为完成专项任务组成的工作集体"] },
   fun establishmentSequenceInstitution specialTaskCollective => ⟨(establishmentSequenceInstitution.or specialTaskCollective), .negated, .negated, .negated⟩⟩


theorem article51Paragraph2_established :
    article51Paragraph2.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article51Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article51Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article51Paragraph2_gates :
    (article51Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article51Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article51Paragraph2_characterization (establishmentSequenceInstitution : FactStatus) (specialTaskCollective : FactStatus) :
    (article51Paragraph2.expected establishmentSequenceInstitution specialTaskCollective).first = (establishmentSequenceInstitution.or specialTaskCollective) :=
  rfl


@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 52, "1"⟩, "公务员或者公务员集体有下列情形之一的，给予奖励："⟩
     methods := [.literal]
     conclusion := "公务员或者公务员集体有下列情形之一的，给予奖励："
     scopeNote := "只核第52条引言句：列举情形镜像未逐项给出，以单一外部事实入参并如实披露收窄，不编造列举项；公务员与公务员集体并列独立入参分别对应第一、二项给予奖励触发。"
     externalFacts := ["公务员或者公务员集体是否有本条下列情形之一（列举项镜像未逐项给出）", "对象是否为公务员", "对象是否为公务员集体"] },
   fun listedRewardCircumstance isCivilServant isCollective => ⟨(listedRewardCircumstance.and isCivilServant), (listedRewardCircumstance.and isCollective), .negated, .negated⟩⟩


theorem article52_established :
    article52.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article52.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article52.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article52_gates :
    (article52.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article52.expected .negated .negated .negated).first = .negated := by
  decide

theorem article52_characterization (listedRewardCircumstance : FactStatus) (isCivilServant : FactStatus) (isCollective : FactStatus) :
    (article52.expected listedRewardCircumstance isCivilServant isCollective).first = (listedRewardCircumstance.and isCivilServant) :=
  rfl


@[legal_model] def article53Paragraph1 :
    LegalModel (Nat → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 53, "1"⟩, "奖励分为：嘉奖、记三等功、记二等功、记一等功、授予称号。"⟩
     methods := [.literal]
     conclusion := "奖励分为：嘉奖、记三等功、记二等功、记一等功、授予称号。"
     scopeNote := "只核第53条第1款奖励五类：以模型编码序号0至4依次对应嘉奖、记三等功、记二等功、记一等功、授予称号，序号恰为4在内、5在外；该序号系模型编码而非法定编号，分类穷尽故无未定结果。"
     externalFacts := ["奖励种类序号（0嘉奖、1记三等功、2记二等功、3记一等功、4授予称号）"] },
   fun rewardKind => ⟨(if rewardKind ≤ 4 then .established else .negated), .negated, .negated, .negated⟩⟩


theorem article53Paragraph1_established :
    article53Paragraph1.expected 4 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article53Paragraph1.expected 0 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article53Paragraph1.expected 5 = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53Paragraph1_gates :
    (article53Paragraph1.expected 4).first = .established ∧
    (article53Paragraph1.expected 5).first = .negated := by
  decide

theorem article53Paragraph1_characterization (rewardKind : Nat) :
    (article53Paragraph1.expected rewardKind).first = (if rewardKind ≤ 4 then .established else .negated) :=
  rfl


@[legal_model] def article53Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 53, "2"⟩, "对受奖励的公务员或者公务员集体予以表彰，并对受奖励的个人给予一次性奖金或者其他待遇。"⟩
     methods := [.literal]
     conclusion := "对受奖励的公务员或者公务员集体予以表彰，并对受奖励的个人给予一次性奖金或者其他待遇。"
     scopeNote := "只核第53条第2款：第一项为对受奖励公务员或者集体予以表彰，第二、三项为对受奖励个人给予一次性奖金或者其他待遇的并列许可；或者关系不建模为同时必然发生，奖金数额不在本条结论内。"
     externalFacts := ["是否为受奖励的公务员", "是否为受奖励的公务员集体", "受奖励者是否为个人"] },
   fun rewardedCivilServant rewardedCollective isIndividual => ⟨(rewardedCivilServant.or rewardedCollective), ((rewardedCivilServant.or rewardedCollective).and isIndividual), ((rewardedCivilServant.or rewardedCollective).and isIndividual), .negated⟩⟩


theorem article53Paragraph2_established :
    article53Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article53Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article53Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article53Paragraph2_gates :
    (article53Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article53Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article53Paragraph2_characterization (rewardedCivilServant : FactStatus) (rewardedCollective : FactStatus) (isIndividual : FactStatus) :
    (article53Paragraph2.expected rewardedCivilServant rewardedCollective isIndividual).first = (rewardedCivilServant.or rewardedCollective) :=
  rfl


@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 54, "1"⟩, "给予公务员或者公务员集体奖励，按照规定的权限和程序决定或者审批。"⟩
     methods := [.literal]
     conclusion := "给予公务员或者公务员集体奖励，按照规定的权限和程序决定或者审批。"
     scopeNote := "只核第54条奖励决定审批：给予奖励须与规定的权限和规定的程序合取，第一、二项分别为决定与审批的并列触发；或者关系不建模为同时必然发生。"
     externalFacts := ["是否给予公务员或者公务员集体奖励", "是否按照规定的权限", "是否按照规定的程序"] },
   fun givingReward prescribedAuthority prescribedProcedure => ⟨((givingReward.and prescribedAuthority).and prescribedProcedure), ((givingReward.and prescribedAuthority).and prescribedProcedure), .negated, .negated⟩⟩


theorem article54_established :
    article54.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article54.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article54.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article54_gates :
    (article54.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article54.expected .negated .negated .negated).first = .negated := by
  decide

theorem article54_characterization (givingReward : FactStatus) (prescribedAuthority : FactStatus) (prescribedProcedure : FactStatus) :
    (article54.expected givingReward prescribedAuthority prescribedProcedure).first = ((givingReward.and prescribedAuthority).and prescribedProcedure) :=
  rfl


@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 55, "1"⟩, "按照国家规定，可以向参与特定时期、特定领域重大工作的公务员颁发纪念证书或者纪念章。"⟩
     methods := [.literal]
     conclusion := "按照国家规定，可以向参与特定时期、特定领域重大工作的公务员颁发纪念证书或者纪念章。"
     scopeNote := "只核第55条纪念证书或者纪念章：按照国家规定须与参与特定时期或者特定领域重大工作合取，特定时期与特定领域并列独立入参，第一、二项分别为颁发纪念证书与纪念章的并列许可；可以系裁量许可、不建模为必然颁发。"
     externalFacts := ["是否按照国家规定", "是否参与特定时期重大工作", "是否参与特定领域重大工作"] },
   fun perStateRegulations specificPeriodMajorWork specificFieldMajorWork => ⟨(perStateRegulations.and (specificPeriodMajorWork.or specificFieldMajorWork)), (perStateRegulations.and (specificPeriodMajorWork.or specificFieldMajorWork)), .negated, .negated⟩⟩


theorem article55_established :
    article55.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article55.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article55.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article55_gates :
    (article55.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article55.expected .negated .negated .negated).first = .negated := by
  decide

theorem article55_characterization (perStateRegulations : FactStatus) (specificPeriodMajorWork : FactStatus) (specificFieldMajorWork : FactStatus) :
    (article55.expected perStateRegulations specificPeriodMajorWork specificFieldMajorWork).first = (perStateRegulations.and (specificPeriodMajorWork.or specificFieldMajorWork)) :=
  rfl


@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → PromotionRewardOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 56, "1"⟩, "公务员或者公务员集体有下列情形之一的，撤销奖励："⟩
     methods := [.literal]
     conclusion := "公务员或者公务员集体有下列情形之一的，撤销奖励："
     scopeNote := "只核第56条引言句：列举情形镜像未逐项给出，以单一外部事实入参并如实披露收窄，不编造列举项；公务员与公务员集体并列独立入参分别对应第一、二项撤销奖励触发。"
     externalFacts := ["公务员或者公务员集体是否有本条下列情形之一（列举项镜像未逐项给出）", "对象是否为公务员", "对象是否为公务员集体"] },
   fun listedRevocationCircumstance isCivilServant isCollective => ⟨(listedRevocationCircumstance.and isCivilServant), (listedRevocationCircumstance.and isCollective), .negated, .negated⟩⟩


theorem article56_established :
    article56.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article56.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article56.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article56_gates :
    (article56.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article56.expected .negated .negated .negated).first = .negated := by
  decide

theorem article56_characterization (listedRevocationCircumstance : FactStatus) (isCivilServant : FactStatus) (isCollective : FactStatus) :
    (article56.expected listedRevocationCircumstance isCivilServant isCollective).first = (listedRevocationCircumstance.and isCivilServant) :=
  rfl
