import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第35至37、40至46条 · 考核与职务任免晋升

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款、第65条及第47至61、
66至84、91、92、94、97至110条专题不触碰；本专题
接续其未覆盖的第35至37、40至46条。

本专题只核上述十条：第35条考核内容与指标设置；
第36条考核方式与基础关系；第37条非领导成员定期
考核程序与领导成员考核办理；第40条领导职务与
职级任用制度及领导成员任期制；第41条选任制任职
与职务终止；第42条委任制任免；第43条任职编制
限额、职数与职位空缺；第44条机关外兼职批准与
不得领取兼职报酬；第45条晋升领导职务条件、逐级
晋升与破格越级许可；第46条晋升领导职务五步程序。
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

namespace CnLaw.Semantics.Administrative.CivilServant.AssessmentAppointment
open CnLaw CnLaw.Organization

/-- 考核与职务任免晋升结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure AssessmentAppointmentOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 35, "1"⟩, "公务员的考核应当按照管理权限，全面考核公务员的德、能、勤、绩、廉，重点考核政治素质和工作实绩。考核指标根据不同职位类别、不同层级机关分别设置。"⟩
     methods := [.literal]
     conclusion := "公务员的考核应当按照管理权限，全面考核公务员的德、能、勤、绩、廉，重点考核政治素质和工作实绩。考核指标根据不同职位类别、不同层级机关分别设置。"
     scopeNote := "只核第35条考核内容与指标设置：第一项为按照管理权限全面考核德、能、勤、绩、廉五项合取，第二项为重点考核政治素质和工作实绩合取，第三项为考核指标根据不同职位类别、不同层级机关分别设置；各方面具体评价标准不在本条结论内。"
     externalFacts := ["考核是否按照管理权限进行", "是否考核德", "是否考核能", "是否考核勤", "是否考核绩", "是否考核廉", "是否重点考核政治素质", "是否重点考核工作实绩", "考核指标是否根据不同职位类别分别设置", "考核指标是否根据不同层级机关分别设置"] },
   fun withinManagementAuthority virtueAssessed abilityAssessed diligenceAssessed achievementAssessed integrityAssessed politicalQualityAssessed workPerformanceAssessed indicatorByPositionCategory indicatorByAgencyLevel => ⟨(((((withinManagementAuthority.and virtueAssessed).and abilityAssessed).and diligenceAssessed).and achievementAssessed).and integrityAssessed), ((withinManagementAuthority.and politicalQualityAssessed).and workPerformanceAssessed), (indicatorByPositionCategory.and indicatorByAgencyLevel), .negated⟩⟩


theorem article35_established :
    article35.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article35.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article35.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article35_gates :
    (article35.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article35.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article35_characterization (withinManagementAuthority : FactStatus) (virtueAssessed : FactStatus) (abilityAssessed : FactStatus) (diligenceAssessed : FactStatus) (achievementAssessed : FactStatus) (integrityAssessed : FactStatus) (politicalQualityAssessed : FactStatus) (workPerformanceAssessed : FactStatus) (indicatorByPositionCategory : FactStatus) (indicatorByAgencyLevel : FactStatus) :
    (article35.expected withinManagementAuthority virtueAssessed abilityAssessed diligenceAssessed achievementAssessed integrityAssessed politicalQualityAssessed workPerformanceAssessed indicatorByPositionCategory indicatorByAgencyLevel).first = (((((withinManagementAuthority.and virtueAssessed).and abilityAssessed).and diligenceAssessed).and achievementAssessed).and integrityAssessed) :=
  rfl


@[legal_model] def article36 :
    LegalModel (FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 36, "1"⟩, "公务员的考核分为平时考核、专项考核和定期考核等方式。定期考核以平时考核、专项考核为基础。"⟩
     methods := [.literal]
     conclusion := "公务员的考核分为平时考核、专项考核和定期考核等方式。定期考核以平时考核、专项考核为基础。"
     scopeNote := "只核第36条考核方式与基础关系：平时考核、专项考核、定期考核并列独立入参，第一项为任一方式触发，第二项为定期考核以平时考核和专项考核为基础的合取状态；等方式的开放列举不在本条结论内穷尽。"
     externalFacts := ["是否进行平时考核", "是否进行专项考核", "是否进行定期考核"] },
   fun routineAssessment specialAssessment regularAssessment => ⟨((routineAssessment.or specialAssessment).or regularAssessment), ((regularAssessment.and routineAssessment).and specialAssessment), .negated, .negated⟩⟩


theorem article36_established :
    article36.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article36.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article36.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article36_gates :
    (article36.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article36.expected .negated .negated .negated).first = .negated := by
  decide

theorem article36_characterization (routineAssessment : FactStatus) (specialAssessment : FactStatus) (regularAssessment : FactStatus) :
    (article36.expected routineAssessment specialAssessment regularAssessment).first = ((routineAssessment.or specialAssessment).or regularAssessment) :=
  rfl


@[legal_model] def article37Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 37, "1"⟩, "非领导成员公务员的定期考核采取年度考核的方式。先由个人按照职位职责和有关要求进行总结，主管领导在听取群众意见后，提出考核等次建议，由本机关负责人或者授权的考核委员会确定考核等次。"⟩
     methods := [.literal]
     conclusion := "非领导成员公务员的定期考核采取年度考核的方式。先由个人按照职位职责和有关要求进行总结，主管领导在听取群众意见后，提出考核等次建议，由本机关负责人或者授权的考核委员会确定考核等次。"
     scopeNote := "只核第37条第1款非领导成员定期考核：第一项为采取年度考核方式触发，第二项为个人总结、听取群众意见、主管领导提出考核等次建议与本机关负责人或者授权的考核委员会确定考核等次的程序合取；考核等次本身不在本条结论内。"
     externalFacts := ["是否为非领导成员公务员的定期考核", "个人是否按照职位职责和有关要求进行总结", "主管领导是否听取群众意见", "主管领导是否提出考核等次建议", "是否由本机关负责人确定考核等次", "是否由授权的考核委员会确定考核等次"] },
   fun nonLeadershipRegularAssessment personalSummary massOpinionsHeard supervisorRatingSuggestion determinedByAgencyHead determinedByAuthorizedCommittee => ⟨nonLeadershipRegularAssessment, ((((nonLeadershipRegularAssessment.and personalSummary).and massOpinionsHeard).and supervisorRatingSuggestion).and (determinedByAgencyHead.or determinedByAuthorizedCommittee)), .negated, .negated⟩⟩


theorem article37Paragraph1_established :
    article37Paragraph1.expected .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article37Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article37Paragraph1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37Paragraph1_gates :
    (article37Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article37Paragraph1.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article37Paragraph1_characterization (nonLeadershipRegularAssessment : FactStatus) (personalSummary : FactStatus) (massOpinionsHeard : FactStatus) (supervisorRatingSuggestion : FactStatus) (determinedByAgencyHead : FactStatus) (determinedByAuthorizedCommittee : FactStatus) :
    (article37Paragraph1.expected nonLeadershipRegularAssessment personalSummary massOpinionsHeard supervisorRatingSuggestion determinedByAgencyHead determinedByAuthorizedCommittee).first = nonLeadershipRegularAssessment :=
  rfl


@[legal_model] def article37Paragraph2 :
    LegalModel (FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 37, "2"⟩, "领导成员的考核由主管机关按照有关规定办理。"⟩
     methods := [.literal]
     conclusion := "领导成员的考核由主管机关按照有关规定办理。"
     scopeNote := "只核第37条第2款领导成员考核：第一项为领导成员考核触发，第二项为由主管机关按照有关规定办理的合取状态；有关规定内容不在本条结论内。"
     externalFacts := ["是否为领导成员的考核", "是否由主管机关按照有关规定办理"] },
   fun leadershipMemberAssessment handledByCompetentAuthorityPerRegulations => ⟨leadershipMemberAssessment, (leadershipMemberAssessment.and handledByCompetentAuthorityPerRegulations), .negated, .negated⟩⟩


theorem article37Paragraph2_established :
    article37Paragraph2.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article37Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article37Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37Paragraph2_gates :
    (article37Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article37Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article37Paragraph2_characterization (leadershipMemberAssessment : FactStatus) (handledByCompetentAuthorityPerRegulations : FactStatus) :
    (article37Paragraph2.expected leadershipMemberAssessment handledByCompetentAuthorityPerRegulations).first = leadershipMemberAssessment :=
  rfl


@[legal_model] def article40Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 40, "1"⟩, "公务员领导职务实行选任制、委任制和聘任制。公务员职级实行委任制和聘任制。"⟩
     methods := [.literal]
     conclusion := "公务员领导职务实行选任制、委任制和聘任制。公务员职级实行委任制和聘任制。"
     scopeNote := "只核第40条第1款任用制度：第一项为领导职务实行选任制、委任制或者聘任制，第二项为职级实行委任制或者聘任制，选任制不进入职级结论；各制度具体适用职位不在本条结论内。"
     externalFacts := ["是否为公务员领导职务", "是否为公务员职级", "是否实行选任制", "是否实行委任制", "是否实行聘任制"] },
   fun isLeadershipPost isRank electiveSystem appointiveSystem contractSystem => ⟨(isLeadershipPost.and ((electiveSystem.or appointiveSystem).or contractSystem)), (isRank.and (appointiveSystem.or contractSystem)), .negated, .negated⟩⟩


theorem article40Paragraph1_established :
    article40Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article40Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article40Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40Paragraph1_gates :
    (article40Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article40Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article40Paragraph1_characterization (isLeadershipPost : FactStatus) (isRank : FactStatus) (electiveSystem : FactStatus) (appointiveSystem : FactStatus) (contractSystem : FactStatus) :
    (article40Paragraph1.expected isLeadershipPost isRank electiveSystem appointiveSystem contractSystem).first = (isLeadershipPost.and ((electiveSystem.or appointiveSystem).or contractSystem)) :=
  rfl


@[legal_model] def article40Paragraph2 :
    LegalModel (FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 40, "2"⟩, "领导成员职务按照国家规定实行任期制。"⟩
     methods := [.literal]
     conclusion := "领导成员职务按照国家规定实行任期制。"
     scopeNote := "只核第40条第2款任期制：第一项为领导成员职务触发，第二项为按照国家规定实行任期制的合取状态；任期年限不在本条结论内。"
     externalFacts := ["是否为领导成员职务", "是否按照国家规定实行任期制"] },
   fun isLeadershipMemberPost termSystemPerStateRegulations => ⟨isLeadershipMemberPost, (isLeadershipMemberPost.and termSystemPerStateRegulations), .negated, .negated⟩⟩


theorem article40Paragraph2_established :
    article40Paragraph2.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article40Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article40Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40Paragraph2_gates :
    (article40Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article40Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article40Paragraph2_characterization (isLeadershipMemberPost : FactStatus) (termSystemPerStateRegulations : FactStatus) :
    (article40Paragraph2.expected isLeadershipMemberPost termSystemPerStateRegulations).first = isLeadershipMemberPost :=
  rfl


@[legal_model] def article41 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 41, "1"⟩, "选任制公务员在选举结果生效时即任当选职务；任期届满不再连任或者任期内辞职、被罢免、被撤职的，其所任职务即终止。"⟩
     methods := [.literal]
     conclusion := "选任制公务员在选举结果生效时即任当选职务；任期届满不再连任或者任期内辞职、被罢免、被撤职的，其所任职务即终止。"
     scopeNote := "只核第41条选任制任职与终止：第一项为选举结果生效时即任当选职务，第二项为任期届满不再连任、任期内辞职、被罢免、被撤职四项并列独立入参任一确立时所任职务即终止。"
     externalFacts := ["选举结果是否生效", "是否任期届满不再连任", "是否任期内辞职", "是否任期内被罢免", "是否任期内被撤职"] },
   fun electionResultEffective termExpiredWithoutReelection resignedDuringTerm recalledDuringTerm removedDuringTerm => ⟨electionResultEffective, (((termExpiredWithoutReelection.or resignedDuringTerm).or recalledDuringTerm).or removedDuringTerm), .negated, .negated⟩⟩


theorem article41_established :
    article41.expected .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article41.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article41.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article41_gates :
    (article41.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article41.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article41_characterization (electionResultEffective : FactStatus) (termExpiredWithoutReelection : FactStatus) (resignedDuringTerm : FactStatus) (recalledDuringTerm : FactStatus) (removedDuringTerm : FactStatus) :
    (article41.expected electionResultEffective termExpiredWithoutReelection resignedDuringTerm recalledDuringTerm removedDuringTerm).first = electionResultEffective :=
  rfl


@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 42, "1"⟩, "委任制公务员试用期满考核合格，职务、职级发生变化，以及其他情形需要任免职务、职级的，应当按照管理权限和规定的程序任免。"⟩
     methods := [.literal]
     conclusion := "委任制公务员试用期满考核合格，职务、职级发生变化，以及其他情形需要任免职务、职级的，应当按照管理权限和规定的程序任免。"
     scopeNote := "只核第42条委任制任免：试用期满考核合格、职务职级发生变化、其他情形需要任免三项并列独立入参，第一项为任免触发，第二项为按照管理权限和规定的程序任免的合取状态。"
     externalFacts := ["是否为委任制公务员", "是否试用期满考核合格", "职务、职级是否发生变化", "是否有其他情形需要任免职务、职级", "是否按照管理权限任免", "是否按照规定的程序任免"] },
   fun isAppointiveCivilServant probationPassedAssessment postOrRankChanged otherAppointmentCircumstance withinManagementAuthority prescribedProcedureFollowed => ⟨(isAppointiveCivilServant.and ((probationPassedAssessment.or postOrRankChanged).or otherAppointmentCircumstance)), (((isAppointiveCivilServant.and ((probationPassedAssessment.or postOrRankChanged).or otherAppointmentCircumstance)).and withinManagementAuthority).and prescribedProcedureFollowed), .negated, .negated⟩⟩


theorem article42_established :
    article42.expected .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article42.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article42.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article42_characterization (isAppointiveCivilServant : FactStatus) (probationPassedAssessment : FactStatus) (postOrRankChanged : FactStatus) (otherAppointmentCircumstance : FactStatus) (withinManagementAuthority : FactStatus) (prescribedProcedureFollowed : FactStatus) :
    (article42.expected isAppointiveCivilServant probationPassedAssessment postOrRankChanged otherAppointmentCircumstance withinManagementAuthority prescribedProcedureFollowed).first = (isAppointiveCivilServant.and ((probationPassedAssessment.or postOrRankChanged).or otherAppointmentCircumstance)) :=
  rfl


@[legal_model] def article43 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 43, "1"⟩, "公务员任职应当在规定的编制限额和职数内进行，并有相应的职位空缺。"⟩
     methods := [.literal]
     conclusion := "公务员任职应当在规定的编制限额和职数内进行，并有相应的职位空缺。"
     scopeNote := "只核第43条任职限额：第一项为公务员任职触发，第二项为在规定的编制限额和职数内进行并有相应的职位空缺三项合取；编制限额、职数与空缺的具体数额不在本条结论内。"
     externalFacts := ["是否进行公务员任职", "是否在规定的编制限额内", "是否在规定的职数内", "是否有相应的职位空缺"] },
   fun appointmentMade withinEstablishmentLimit withinPostQuota correspondingVacancy => ⟨appointmentMade, (((appointmentMade.and withinEstablishmentLimit).and withinPostQuota).and correspondingVacancy), .negated, .negated⟩⟩


theorem article43_established :
    article43.expected .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article43.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article43.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article43_gates :
    (article43.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article43.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article43_characterization (appointmentMade : FactStatus) (withinEstablishmentLimit : FactStatus) (withinPostQuota : FactStatus) (correspondingVacancy : FactStatus) :
    (article43.expected appointmentMade withinEstablishmentLimit withinPostQuota correspondingVacancy).first = appointmentMade :=
  rfl


@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 44, "1"⟩, "公务员因工作需要在机关外兼职，应当经有关机关批准，并不得领取兼职报酬。"⟩
     methods := [.literal]
     conclusion := "公务员因工作需要在机关外兼职，应当经有关机关批准，并不得领取兼职报酬。"
     scopeNote := "只核第44条机关外兼职：第一项为因工作需要在机关外兼职触发经有关机关批准要求，第二项为已经有关机关批准的合取状态，第三项为兼职并领取兼职报酬时不得领取的禁止触发；批准机关的具体层级不在本条结论内。"
     externalFacts := ["是否因工作需要", "是否在机关外兼职", "是否经有关机关批准", "是否领取兼职报酬"] },
   fun workNeed partTimeOutsideAgency approvedByRelevantAgency receivesPartTimeRemuneration => ⟨(workNeed.and partTimeOutsideAgency), ((workNeed.and partTimeOutsideAgency).and approvedByRelevantAgency), ((workNeed.and partTimeOutsideAgency).and receivesPartTimeRemuneration), .negated⟩⟩


theorem article44_established :
    article44.expected .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article44.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article44.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article44_gates :
    (article44.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article44.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article44_characterization (workNeed : FactStatus) (partTimeOutsideAgency : FactStatus) (approvedByRelevantAgency : FactStatus) (receivesPartTimeRemuneration : FactStatus) :
    (article44.expected workNeed partTimeOutsideAgency approvedByRelevantAgency receivesPartTimeRemuneration).first = (workNeed.and partTimeOutsideAgency) :=
  rfl


@[legal_model] def article45Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 45, "1"⟩, "公务员晋升领导职务，应当具备拟任职务所要求的政治素质、工作能力、文化程度和任职经历等方面的条件和资格。"⟩
     methods := [.literal]
     conclusion := "公务员晋升领导职务，应当具备拟任职务所要求的政治素质、工作能力、文化程度和任职经历等方面的条件和资格。"
     scopeNote := "只核第45条第1款晋升领导职务条件：第一项为晋升领导职务触发，第二项为具备拟任职务所要求的政治素质、工作能力、文化程度和任职经历等方面条件和资格的合取；等方面的开放列举不在本条结论内穷尽。"
     externalFacts := ["是否晋升领导职务", "是否具备拟任职务所要求的政治素质", "是否具备拟任职务所要求的工作能力", "是否具备拟任职务所要求的文化程度", "是否具备拟任职务所要求的任职经历"] },
   fun promotionToLeadershipPost politicalQualityMet workAbilityMet educationMet experienceMet => ⟨promotionToLeadershipPost, ((((promotionToLeadershipPost.and politicalQualityMet).and workAbilityMet).and educationMet).and experienceMet), .negated, .negated⟩⟩


theorem article45Paragraph1_established :
    article45Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article45Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article45Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article45Paragraph1_gates :
    (article45Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article45Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article45Paragraph1_characterization (promotionToLeadershipPost : FactStatus) (politicalQualityMet : FactStatus) (workAbilityMet : FactStatus) (educationMet : FactStatus) (experienceMet : FactStatus) :
    (article45Paragraph1.expected promotionToLeadershipPost politicalQualityMet workAbilityMet educationMet experienceMet).first = promotionToLeadershipPost :=
  rfl


@[legal_model] def article45Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 45, "2"⟩, "公务员领导职务应当逐级晋升。特别优秀的或者工作特殊需要的，可以按照规定破格或者越级晋升。"⟩
     methods := [.literal]
     conclusion := "公务员领导职务应当逐级晋升。特别优秀的或者工作特殊需要的，可以按照规定破格或者越级晋升。"
     scopeNote := "只核第45条第2款逐级晋升与破格越级：第一项为领导职务逐级晋升触发，第二、三项分别为特别优秀或者工作特殊需要时按照规定破格晋升、越级晋升的并列许可；可以系裁量许可、不建模为必然晋升，破格与越级不建模为同时必然发生。"
     externalFacts := ["是否为公务员领导职务晋升", "是否逐级晋升", "是否特别优秀", "是否工作特殊需要", "是否按照规定办理"] },
   fun leadershipPromotion stepwisePromotion particularlyExcellent specialWorkNeed perRegulations => ⟨(leadershipPromotion.and stepwisePromotion), ((leadershipPromotion.and (particularlyExcellent.or specialWorkNeed)).and perRegulations), ((leadershipPromotion.and (particularlyExcellent.or specialWorkNeed)).and perRegulations), .negated⟩⟩


theorem article45Paragraph2_established :
    article45Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article45Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article45Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article45Paragraph2_gates :
    (article45Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article45Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article45Paragraph2_characterization (leadershipPromotion : FactStatus) (stepwisePromotion : FactStatus) (particularlyExcellent : FactStatus) (specialWorkNeed : FactStatus) (perRegulations : FactStatus) :
    (article45Paragraph2.expected leadershipPromotion stepwisePromotion particularlyExcellent specialWorkNeed perRegulations).first = (leadershipPromotion.and stepwisePromotion) :=
  rfl


@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → AssessmentAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 46, "1"⟩, "公务员晋升领导职务，按照下列程序办理：（一）动议；（二）民主推荐；（三）确定考察对象，组织考察；（四）按照管理权限讨论决定；（五）履行任职手续。"⟩
     methods := [.literal]
     conclusion := "公务员晋升领导职务，按照下列程序办理：（一）动议；（二）民主推荐；（三）确定考察对象，组织考察；（四）按照管理权限讨论决定；（五）履行任职手续。"
     scopeNote := "只核第46条晋升领导职务程序：第一项为晋升领导职务触发，第二项为动议、民主推荐、确定考察对象并组织考察、按照管理权限讨论决定、履行任职手续五步合取，确定考察对象与组织考察分列入参。"
     externalFacts := ["是否晋升领导职务", "是否动议", "是否民主推荐", "是否确定考察对象", "是否组织考察", "是否按照管理权限讨论决定", "是否履行任职手续"] },
   fun promotionToLeadershipPost motionMade democraticRecommendation inspectionCandidateDetermined inspectionOrganized discussedAndDecidedWithinAuthority appointmentFormalitiesCompleted => ⟨promotionToLeadershipPost, ((((((promotionToLeadershipPost.and motionMade).and democraticRecommendation).and inspectionCandidateDetermined).and inspectionOrganized).and discussedAndDecidedWithinAuthority).and appointmentFormalitiesCompleted), .negated, .negated⟩⟩


theorem article46_established :
    article46.expected .established .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article46.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article46.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46_gates :
    (article46.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article46.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article46_characterization (promotionToLeadershipPost : FactStatus) (motionMade : FactStatus) (democraticRecommendation : FactStatus) (inspectionCandidateDetermined : FactStatus) (inspectionOrganized : FactStatus) (discussedAndDecidedWithinAuthority : FactStatus) (appointmentFormalitiesCompleted : FactStatus) :
    (article46.expected promotionToLeadershipPost motionMade democraticRecommendation inspectionCandidateDetermined inspectionOrganized discussedAndDecidedWithinAuthority appointmentFormalitiesCompleted).first = promotionToLeadershipPost :=
  rfl
