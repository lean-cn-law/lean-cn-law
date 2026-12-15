import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政复议法》第2、19条：行政行为定义与复议适用范围

2024年1月1日起施行（2023年修订现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第2条第1款：公民、法人或者其他组织认为行政机关的行政行为侵犯其合法
  权益，向行政复议机关提出行政复议申请，行政复议机关办理行政复议案件，
  适用本法；
- 第2条第2款：前款所称行政行为，包括法律、法规、规章授权的组织的行政
  行为；
- 第19条第1、3款：作出行政行为的行政机关或者法律、法规、规章授权的组织
  是被申请人；行政机关委托的组织作出行政行为的，委托的行政机关是被申请人。
  第19条第2、4款作为共同作出与机关撤销、职权变更的配套规则一并建模。

建模边界：
- “认为侵犯其合法权益”仅表示申请人的主观认识，不等于实际侵权已成立；
  申请人资格、申请与办理事实保留为外部核定。
- 第2条第2款“包括”是否仅为封闭列举，或可扩张至受委托组织及其他行使
  公共职能的组织，存在两项并列候选解释；均标 `unverified`，不进入现行
  规则集，不擅自认定立法瑕疵、解释空白或有意留白。
- 本任务文本未提供《中华人民共和国行政诉讼法》第2条第2款原文，本文件不
  伪造跨法引文或直接判定两法定义是否分歧，跨法适用边界留待法学复核。
-/

namespace CnLaw.Semantics.ReconsiderationDefinitions
open CnLaw CnLaw.Organization

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 2, "1"⟩
  quotation := "公民、法人或者其他组织认为行政机关的行政行为侵犯其合法权益，向行政复议机关提出行政复议申请，行政复议机关办理行政复议案件，适用本法。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 2, "2"⟩
  quotation := "前款所称行政行为，包括法律、法规、规章授权的组织的行政行为。"

@[legal_source] def art19p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 19, "1"⟩
  quotation := "公民、法人或者其他组织对行政行为不服申请行政复议的，作出行政行为的行政机关或者法律、法规、规章授权的组织是被申请人。"

@[legal_source] def art19p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 19, "2"⟩
  quotation := "两个以上行政机关以共同的名义作出同一行政行为的，共同作出行政行为的行政机关是被申请人。"

@[legal_source] def art19p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 19, "3"⟩
  quotation := "行政机关委托的组织作出行政行为的，委托的行政机关是被申请人。"

@[legal_source] def art19p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_036", "2024-01-01", 19, "4"⟩
  quotation := "作出行政行为的行政机关被撤销或者职权变更的，继续行使其职权的行政机关是被申请人。"

/-- 作出行为的组织类型与授权依据。受委托组织事实单列，供候选解释比较，
不预先并入第2条第2款的字面定义。 -/
@[legal_model] structure ActFacts where
  byAdministrativeOrgan : FactStatus
  byAuthorizedOrganization : FactStatus
  authorizationInLawRegulationRule : FactStatus
  byEntrustedOrganization : FactStatus

/-- 第2条第2款字面定义：行政机关的行为，或者法律、法规、规章授权组织
在具备授权依据时的行为。 -/
@[legal_model] def administrativeAct2 (a : ActFacts) : FactStatus :=
  a.byAdministrativeOrgan.or
    (a.byAuthorizedOrganization.and a.authorizationInLawRegulationRule)

/-- 第2条第1款适用范围事实。 -/
@[legal_model] structure ScopeFacts where
  applicantQualified : FactStatus
  rightsInfringementBelief : FactStatus
  applicationFiled : FactStatus
  handledByReconsiderationOrgan : FactStatus
  act : ActFacts

@[legal_model] def scope2 (s : ScopeFacts) : FactStatus :=
  FactStatus.all [s.applicantQualified, administrativeAct2 s.act,
    s.rightsInfringementBelief, s.applicationFiled, s.handledByReconsiderationOrgan]

@[legal_model] def art2Model :
    LegalModel (ScopeFacts → FactStatus × FactStatus) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal, .systematic]
      supporting := [⟨art2p2, .relatedProvision, "第2款将法律、法规、规章授权的组织的行为纳入前款所称行政行为。"⟩]
      conclusion := "第1款要求申请人、行政行为、认为侵权、提出申请及复议机关办理五项；第2款将法律、法规、规章授权组织的行为纳入行政行为。"
      scopeNote := "仅核对本法适用条件与行为外延，不判断个案是否实际侵权、是否符合其他受理条件或复议决定结果。"
      externalFacts := ["申请人资格、认为合法权益受侵犯、提出申请、复议机关办理，以及行为主体与授权依据。"] }
    (fun s => (administrativeAct2 s.act, scope2 s))

/-- 防误报；不作为缺陷入库；待法学复核。
第2条第2款行政行为外延须具备行政机关行为，或授权组织行为加法律、法规、
规章授权依据。 -/
theorem administrativeAct2_iff (a : ActFacts) :
    administrativeAct2 a = .established ↔
      a.byAdministrativeOrgan = .established ∨
        (a.byAuthorizedOrganization = .established ∧
          a.authorizationInLawRegulationRule = .established) := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  simp [administrativeAct2, hOr, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
本法适用须同时满足五项要件；“认为侵权”保留为外部事实，不推定实际侵权。 -/
theorem scope2_iff (s : ScopeFacts) :
    scope2 s = .established ↔
      s.applicantQualified = .established ∧
      administrativeAct2 s.act = .established ∧
      s.rightsInfringementBelief = .established ∧
      s.applicationFiled = .established ∧
      s.handledByReconsiderationOrgan = .established := by
  simp [scope2, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第19条被申请人确定事实。 -/
@[legal_model] structure RespondentFacts where
  reviewRequested : FactStatus
  madeByAdministrativeOrgan : FactStatus
  madeByAuthorizedOrganization : FactStatus
  authorizationInLawRegulationRule : FactStatus
  madeByEntrustedOrganization : FactStatus
  entrustingOrganExists : FactStatus
  madeJointlyByName : FactStatus
  organAbolishedOrChanged : FactStatus
  successorExercisesFunction : FactStatus

@[legal_model] structure RespondentOutcome where
  administrativeOrganRespondent : FactStatus
  authorizedOrganizationRespondent : FactStatus
  entrustingAdministrativeOrganRespondent : FactStatus
  jointAdministrativeOrgansRespondent : FactStatus
  successorAdministrativeOrganRespondent : FactStatus

@[legal_model] def respondent19 (r : RespondentFacts) : RespondentOutcome :=
  { administrativeOrganRespondent := r.reviewRequested.and r.madeByAdministrativeOrgan
    authorizedOrganizationRespondent := r.reviewRequested.and
      (r.madeByAuthorizedOrganization.and r.authorizationInLawRegulationRule)
    entrustingAdministrativeOrganRespondent := r.reviewRequested.and
      (r.madeByEntrustedOrganization.and r.entrustingOrganExists)
    jointAdministrativeOrgansRespondent := r.reviewRequested.and
      (r.madeJointlyByName.and r.madeByAdministrativeOrgan)
    successorAdministrativeOrganRespondent := r.reviewRequested.and
      (r.organAbolishedOrChanged.and r.successorExercisesFunction) }

@[legal_model] def art19Model : LegalModel (RespondentFacts → RespondentOutcome) :=
  LegalModel.mk
    { source := art19p1
      methods := [.literal, .systematic]
      supporting := [⟨art19p2, .relatedProvision, "两个以上行政机关共同名义作出同一行政行为的，共同作出机关为被申请人。"⟩,
        ⟨art19p3, .relatedProvision, "行政机关委托的组织作出行政行为的，委托的行政机关是被申请人。"⟩,
        ⟨art19p4, .relatedProvision, "作出行为的机关被撤销或职权变更的，继续行使其职权的机关是被申请人。"⟩]
      conclusion := "原则由作出行政行为的行政机关或法定授权组织为被申请人；共同作出、受委托组织及机关撤销变更分别按第2至4款确定。"
      scopeNote := "仅核对被申请人确定规则的触发结构，不判断机关具体身份、职权承继依据或个案复议请求。"
      externalFacts := ["复议申请、作出行为主体类型、授权或委托关系、是否共同名义、机关撤销变更及职权承接事实。"] }
    respondent19

/-- 防误报；不作为缺陷入库；待法学复核。
受委托组织作出行为的，被申请人为委托的行政机关，须同时具备复议申请、受委托
行为与委托机关存在。 -/
theorem entrusted_respondent_iff (r : RespondentFacts) :
    (respondent19 r).entrustingAdministrativeOrganRespondent = .established ↔
      r.reviewRequested = .established ∧
      r.madeByEntrustedOrganization = .established ∧
      r.entrustingOrganExists = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
授权组织作为被申请人须同时具备复议申请、授权组织行为及法定授权依据。 -/
theorem authorized_respondent_iff (r : RespondentFacts) :
    (respondent19 r).authorizedOrganizationRespondent = .established ↔
      r.reviewRequested = .established ∧
      r.madeByAuthorizedOrganization = .established ∧
      r.authorizationInLawRegulationRule = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 候选扩张解释的行政行为外延：在字面定义之外把受委托组织的行为也纳入。 -/
@[legal_auxiliary "候选解释比较谓词，不进入现行规则集"]
def openAct2 (a : ActFacts) : FactStatus :=
  (administrativeAct2 a).or a.byEntrustedOrganization

@[legal_auxiliary "合成比较用例：仅有受委托组织作出行为，无行政机关或授权组织行为"]
def entrustedOnlyCase : ActFacts :=
  ⟨.negated, .negated, .negated, .established⟩

@[legal_auxiliary "候选解释合成作用域，不进入现行规则集"]
def entrustedOnlyDomain (a : ActFacts) : Prop :=
  a.byAdministrativeOrgan = .negated ∧
    a.byAuthorizedOrganization = .negated ∧
    a.byEntrustedOrganization = .established

@[legal_model] def closedScopeCandidate : Interpretation.Candidate ActFacts where
  id := "reconsideration-art2-closed-authorization-list"
  provisionId := "cn_04_036:2024-01-01:2.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国行政复议法》第2条第2款"
             scopeNote := "按“包括法律、法规、规章授权的组织”作相对封闭外延理解；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun a => administrativeAct2 a = .established

@[legal_model] def openScopeCandidate : Interpretation.Candidate ActFacts where
  id := "reconsideration-art2-open-public-function"
  provisionId := "cn_04_036:2024-01-01:2.2"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "将受委托组织等行使公共职能主体纳入的扩张假设"
             scopeNote := "假设受委托组织作出行为亦直接属于前款所称行政行为；第19条第3款另规定被申请人归属，仅作候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun a => openAct2 a = .established

@[legal_model] def art2Interpretations (_ : ActFacts) :
    List (Interpretation.Candidate ActFacts) :=
  [closedScopeCandidate, openScopeCandidate]

@[legal_model] def art2InterpretationModel :
    LegalModel (ActFacts → List (Interpretation.Candidate ActFacts)) :=
  LegalModel.mk
    { source := art2p2
      methods := [.literal, .systematic]
      supporting := [⟨art19p3, .relatedProvision, "第19条第3款规定受委托组织作出行为时由委托行政机关作为被申请人，作为受委托行为是否纳入第2条第2款的对照。"⟩]
      conclusion := "第2条第2款“包括法律、法规、规章授权的组织”是否封闭列举，或可扩张至受委托组织等主体，存在两项并列候选解释，均待法学复核。"
      scopeNote := "两项候选均为未核验解释，均不进入现行规则集；不判断《行政诉讼法》第2条第2款的外延，不认定规范空白或缺陷。"
      externalFacts := ["行为主体是否属于行政机关、法律、法规、规章授权组织或受委托组织。"] }
    art2Interpretations

/-- 防误报；不作为缺陷入库；待法学复核。
在仅受委托组织作出行为的合成情形上，封闭列举与扩张解释结论相反；
全部候选未核验，不进入现行规则集。 -/
theorem art2Candidates_disagree_and_pending :
    art2InterpretationModel.expected entrustedOnlyCase =
      [closedScopeCandidate, openScopeCandidate] ∧
    Interpretation.DisagreeOn entrustedOnlyDomain
      closedScopeCandidate.holds openScopeCandidate.holds ∧
    closedScopeCandidate.isCurrent = false ∧ openScopeCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨entrustedOnlyCase, by simp [entrustedOnlyDomain, entrustedOnlyCase], Or.inr ⟨?_, ?_⟩⟩
  · change openAct2 entrustedOnlyCase = .established
    decide
  · intro h
    change administrativeAct2 entrustedOnlyCase = .established at h
    exact absurd h (by decide)

end CnLaw.Semantics.ReconsiderationDefinitions
