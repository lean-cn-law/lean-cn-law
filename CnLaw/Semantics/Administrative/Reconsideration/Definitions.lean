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
- 第2条将条文字面命中与法律适用分列：字面定义不把受委托组织纳入，但仅
  受委托组织作出行为时，适用层面依第19条第3款指向委托机关，具体归属尚
  待核定的部分保留为 `undetermined`，不以字面否定直接作确定性否定；
  第19条输入与输出字段均仅为各款独立触发标记，可同时成立，不等同于承继
  后的最终归属。
- 本专题聚焦《中华人民共和国行政复议法》第2、19条文本，暂未纳入《中华
  人民共和国行政诉讼法》第2条第2款的对照，跨法定义衔接与适用边界留待后
  续法学复核。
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

/-- 作出行为的组织类型与授权依据（均为触发事实）。受委托组织事实单列，
供候选解释比较，不预先并入第2条第2款的字面定义。 -/
@[legal_model] structure ActFacts where
  byAdministrativeOrgan : FactStatus
  byAuthorizedOrganization : FactStatus
  authorizationInLawRegulationRule : FactStatus
  byEntrustedOrganization : FactStatus

/-- 第2条第2款字面命中：行政机关的行为，或者法律、法规、规章授权组织
在具备授权依据时的行为；不含受委托组织。 -/
@[legal_model] def administrativeAct2Literal (a : ActFacts) : FactStatus :=
  a.byAdministrativeOrgan.or
    (a.byAuthorizedOrganization.and a.authorizationInLawRegulationRule)

/-- 第2条适用层面的行政行为判断。字面命中直接成立；字面未命中而存在受委托
组织作出行为时，依第19条第3款可能归属委托机关，具体归属未核定前保留
`undetermined`，不直接作否定。 -/
@[legal_model] def administrativeAct2 (a : ActFacts) : FactStatus :=
  match administrativeAct2Literal a with
  | .established => .established
  | .negated =>
      match a.byEntrustedOrganization with
      | .established => .undetermined
      | .undetermined => .undetermined
      | .negated => .negated
  | .undetermined => .undetermined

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
    LegalModel (ScopeFacts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal, .systematic]
      supporting := [⟨art2p2, .relatedProvision, "第2款将法律、法规、规章授权的组织的行为纳入前款所称行政行为。"⟩]
      conclusion := "依次输出第2条第2款字面命中、适用层面行政行为判断及第1款五项适用条件；仅受委托组织作出行为时，字面未命中但适用层面保留未定，不以封闭列举直接否定。"
      scopeNote := "仅核对本法适用条件与行为外延的字面结构及适用状态，不判断个案是否实际侵权、是否符合其他受理条件或复议决定结果；受委托情形与第19条第3款的最终归属留待法学复核。"
      externalFacts := ["申请人资格、认为合法权益受侵犯、提出申请、复议机关办理，以及行为主体与授权依据。"] }
    (fun s => (administrativeAct2Literal s.act, administrativeAct2 s.act, scope2 s))

/-- 防误报；不作为缺陷入库；待法学复核。
第2条第2款字面命中须具备行政机关行为，或授权组织行为加法律、法规、规章
授权依据；受委托组织不在字面列举内。 -/
theorem administrativeAct2Literal_iff (a : ActFacts) :
    administrativeAct2Literal a = .established ↔
      a.byAdministrativeOrgan = .established ∨
        (a.byAuthorizedOrganization = .established ∧
          a.authorizationInLawRegulationRule = .established) := by
  have hOr : ∀ x y : FactStatus,
      x.or y = .established ↔ x = .established ∨ y = .established := by
    intro x y
    cases x <;> cases y <;> decide
  simp [administrativeAct2Literal, hOr, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
第2条适用层面行政行为判断成立仍须字面命中；仅受委托组织行为不为成立，
依第19条可能归属委托机关的部分保留未定而非直接否定。 -/
theorem administrativeAct2_iff (a : ActFacts) :
    administrativeAct2 a = .established ↔
      a.byAdministrativeOrgan = .established ∨
        (a.byAuthorizedOrganization = .established ∧
          a.authorizationInLawRegulationRule = .established) := by
  rw [show (a.byAdministrativeOrgan = .established ∨
        (a.byAuthorizedOrganization = .established ∧
          a.authorizationInLawRegulationRule = .established)) ↔
      administrativeAct2Literal a = .established
        from (administrativeAct2Literal_iff a).symm]
  unfold administrativeAct2
  cases hlit : administrativeAct2Literal a <;> simp
  all_goals cases a.byEntrustedOrganization <;> simp

/-- 防误报；不作为缺陷入库；待法学复核。
本法适用须同时满足五项要件；“认为侵权”保留为外部事实，不推定实际侵权。
本定理刻画字面分支；受委托组织情形在适用层面保留未定。 -/
theorem scope2_iff (s : ScopeFacts) :
    scope2 s = .established ↔
      s.applicantQualified = .established ∧
      administrativeAct2 s.act = .established ∧
      s.rightsInfringementBelief = .established ∧
      s.applicationFiled = .established ∧
      s.handledByReconsiderationOrgan = .established := by
  simp [scope2, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
本法适用的否定边界：任一构件明确不成立即得否定。与 `scope2_iff` 合取，界定
“未定”之外的全部“否”情形。 -/
theorem scope2_negated_iff (s : ScopeFacts) :
    scope2 s = .negated ↔
      s.applicantQualified = .negated ∨ administrativeAct2 s.act = .negated ∨
      s.rightsInfringementBelief = .negated ∨ s.applicationFiled = .negated ∨
      s.handledByReconsiderationOrgan = .negated := by
  rcases s with ⟨aq, rb, af, hb, aa⟩
  have hall : FactStatus.all [aq, administrativeAct2 aa, rb, af, hb] = .negated ↔
      (aq = .negated ∨ administrativeAct2 aa = .negated ∨ rb = .negated ∨
        af = .negated ∨ hb = .negated) := by
    simp only [FactStatus.all, FactStatus.and]
    cases aq <;> cases rb <;> cases af <;> cases hb <;>
      (cases administrativeAct2 aa <;> simp)
  simpa [scope2] using hall

/-- 防误报；不作为缺陷入库；待法学复核。
本法适用的未定边界：无任何构件明确不成立、且五项不全成立时，结果为未定。
与 `scope2_iff`、`scope2_negated_iff` 合取，覆盖全部三态。 -/
theorem scope2_undetermined_iff (s : ScopeFacts) :
    scope2 s = .undetermined ↔
      ¬(s.applicantQualified = .negated ∨ administrativeAct2 s.act = .negated ∨
        s.rightsInfringementBelief = .negated ∨ s.applicationFiled = .negated ∨
        s.handledByReconsiderationOrgan = .negated) ∧
      ¬(s.applicantQualified = .established ∧ administrativeAct2 s.act = .established ∧
        s.rightsInfringementBelief = .established ∧ s.applicationFiled = .established ∧
        s.handledByReconsiderationOrgan = .established) := by
  rcases s with ⟨aq, rb, af, hb, aa⟩
  cases h : administrativeAct2 aa <;> cases aq <;> cases rb <;> cases af <;> cases hb <;>
    simp only [scope2, FactStatus.all, FactStatus.and, h] <;> decide

/-- 合成用例：行为肯定、申请人资格与认为侵权及申请均成立，仅复议机关办理待核。 -/
def handlingPendingCase : ScopeFacts :=
  { applicantQualified := .established, rightsInfringementBelief := .established,
    applicationFiled := .established, handledByReconsiderationOrgan := .undetermined,
    act := ⟨.established, .negated, .negated, .negated⟩ }

/-- 防误报；不作为缺陷入库；待法学复核。
办理待核时适用结果为未定；锁住“行为肯定、申请等齐、办理待核”这一肯定构件组合
不得被判为否定。 -/
theorem handlingPending_scope2_undetermined :
    scope2 handlingPendingCase = .undetermined := by
  rw [scope2_undetermined_iff]
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
办理待核不得被判为否定：若将该情形的适用结果由未定改为否，即与此定理矛盾。 -/
theorem handlingPending_scope2_not_negated :
    ¬ (scope2 handlingPendingCase = .negated) := by
  intro h
  rw [handlingPending_scope2_undetermined] at h
  exact absurd h (by decide)

/-- 第19条被申请人确定事实。以下字段均为触发或中间事实，不表示机关撤销、
职权变更后的最终归属。 -/
@[legal_model] structure RespondentFacts where
  reviewRequested : FactStatus
  madeByAdministrativeOrgan : FactStatus
  madeByAuthorizedOrganization : FactStatus
  authorizationInLawRegulationRule : FactStatus
  madeByEntrustedOrganization : FactStatus
  entrustingOrganExists : FactStatus
  madeJointlyByName : FactStatus
  /-- 触发事实：原机关被撤销或职权变更，非最终归属结论。 -/
  organAbolishedOrChanged : FactStatus
  /-- 触发事实：另一机关继续行使职权，非最终被申请人认定。 -/
  successorExercisesFunction : FactStatus

/-- 第19条各款被申请人规则的输出字段。各字段为对应款项的独立触发标记，可
同时成立，不表示互斥的最终归属；机关撤销、职权变更后何者为被申请人，须结
合具体承继事实另行核定。 -/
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
      conclusion := "原则由作出行政行为的行政机关或法定授权组织为被申请人；共同作出、受委托组织及机关撤销变更分别按第2至4款确定。输入与输出字段均为各款独立触发标记，可同时成立，非互斥的最终归属。"
      scopeNote := "仅核对被申请人确定规则的触发结构，不判断机关具体身份、职权承继依据或个案复议请求；本专题聚焦《行政复议法》第2、19条文本，暂未纳入《行政复议法实施条例》第20–22条对授权、共同及未授权情形的对照，相关下位法衔接留待后续法学复核。"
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

/-! 第19条各输出字段的三态全称等式。每一字段分别给出成立/否定/未定三态充要
条件，使该字段在任意输入下被唯一刻画；互换第四、五位的对应字段即破坏下列
定理（见 `swapAuthEntrust_*` 见证）。 -/

/-- 防误报；不作为缺陷入库；待法学复核。
第19条第1款“作出行政行为的行政机关是被申请人”字段成立：申请与行政机关作出
同时成立。 -/
theorem respondent19_administrativeOrgan_iff (r : RespondentFacts) :
    (respondent19 r).administrativeOrganRespondent = .established ↔
      r.reviewRequested = .established ∧ r.madeByAdministrativeOrgan = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
行政机关作为被申请人字段否定：申请或行政机关作出任一明确不成立。 -/
theorem respondent19_administrativeOrgan_negated_iff (r : RespondentFacts) :
    (respondent19 r).administrativeOrganRespondent = .negated ↔
      r.reviewRequested = .negated ∨ r.madeByAdministrativeOrgan = .negated := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases b <;> simp [respondent19, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
行政机关作为被申请人字段未定：无构件明确不成立、且二者不全成立。 -/
theorem respondent19_administrativeOrgan_undetermined_iff (r : RespondentFacts) :
    (respondent19 r).administrativeOrganRespondent = .undetermined ↔
      r.reviewRequested ≠ .negated ∧ r.madeByAdministrativeOrgan ≠ .negated ∧
        ¬(r.reviewRequested = .established ∧ r.madeByAdministrativeOrgan = .established) := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases b <;> simp [respondent19, FactStatus.and] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
第19条第2款“共同名义作出”字段成立：申请、共同名义、机关作出同时成立。 -/
theorem respondent19_jointAdministrativeOrgans_iff (r : RespondentFacts) :
    (respondent19 r).jointAdministrativeOrgansRespondent = .established ↔
      r.reviewRequested = .established ∧ r.madeJointlyByName = .established ∧
        r.madeByAdministrativeOrgan = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
共同名义字段否定：申请、共同名义或机关作出任一明确不成立。 -/
theorem respondent19_jointAdministrativeOrgans_negated_iff (r : RespondentFacts) :
    (respondent19 r).jointAdministrativeOrgansRespondent = .negated ↔
      r.reviewRequested = .negated ∨ r.madeJointlyByName = .negated ∨
        r.madeByAdministrativeOrgan = .negated := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases g <;> cases b <;> simp [respondent19, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
共同名义字段未定：无构件明确不成立、且三者不全成立。 -/
theorem respondent19_jointAdministrativeOrgans_undetermined_iff (r : RespondentFacts) :
    (respondent19 r).jointAdministrativeOrgansRespondent = .undetermined ↔
      r.reviewRequested ≠ .negated ∧ r.madeJointlyByName ≠ .negated ∧
        r.madeByAdministrativeOrgan ≠ .negated ∧
        ¬(r.reviewRequested = .established ∧ r.madeJointlyByName = .established ∧
          r.madeByAdministrativeOrgan = .established) := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases g <;> cases b <;> simp [respondent19, FactStatus.and] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
第19条第1款授权组织字段成立：申请、授权组织作出、授权依据同时成立。 -/
theorem respondent19_authorizedOrganization_iff (r : RespondentFacts) :
    (respondent19 r).authorizedOrganizationRespondent = .established ↔
      r.reviewRequested = .established ∧ r.madeByAuthorizedOrganization = .established ∧
        r.authorizationInLawRegulationRule = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
授权组织字段否定：申请、授权组织作出或授权依据任一明确不成立。 -/
theorem respondent19_authorizedOrganization_negated_iff (r : RespondentFacts) :
    (respondent19 r).authorizedOrganizationRespondent = .negated ↔
      r.reviewRequested = .negated ∨ r.madeByAuthorizedOrganization = .negated ∨
        r.authorizationInLawRegulationRule = .negated := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases c <;> cases d <;> simp [respondent19, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
授权组织字段未定：无构件明确不成立、且三者不全成立。 -/
theorem respondent19_authorizedOrganization_undetermined_iff (r : RespondentFacts) :
    (respondent19 r).authorizedOrganizationRespondent = .undetermined ↔
      r.reviewRequested ≠ .negated ∧ r.madeByAuthorizedOrganization ≠ .negated ∧
        r.authorizationInLawRegulationRule ≠ .negated ∧
        ¬(r.reviewRequested = .established ∧ r.madeByAuthorizedOrganization = .established ∧
          r.authorizationInLawRegulationRule = .established) := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases c <;> cases d <;> simp [respondent19, FactStatus.and] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
第19条第3款委托机关字段成立：申请、受委托组织作出、委托机关存在同时成立。 -/
theorem respondent19_entrustingAdministrativeOrgan_iff (r : RespondentFacts) :
    (respondent19 r).entrustingAdministrativeOrganRespondent = .established ↔
      r.reviewRequested = .established ∧ r.madeByEntrustedOrganization = .established ∧
        r.entrustingOrganExists = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
委托机关字段否定：申请、受委托组织作出或委托机关存在任一明确不成立。 -/
theorem respondent19_entrustingAdministrativeOrgan_negated_iff (r : RespondentFacts) :
    (respondent19 r).entrustingAdministrativeOrganRespondent = .negated ↔
      r.reviewRequested = .negated ∨ r.madeByEntrustedOrganization = .negated ∨
        r.entrustingOrganExists = .negated := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases e <;> cases f <;> simp [respondent19, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
委托机关字段未定：无构件明确不成立、且三者不全成立。 -/
theorem respondent19_entrustingAdministrativeOrgan_undetermined_iff (r : RespondentFacts) :
    (respondent19 r).entrustingAdministrativeOrganRespondent = .undetermined ↔
      r.reviewRequested ≠ .negated ∧ r.madeByEntrustedOrganization ≠ .negated ∧
        r.entrustingOrganExists ≠ .negated ∧
        ¬(r.reviewRequested = .established ∧ r.madeByEntrustedOrganization = .established ∧
          r.entrustingOrganExists = .established) := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases e <;> cases f <;> simp [respondent19, FactStatus.and] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
第19条第4款承继机关字段成立：申请、机关撤销或职权变更、承继机关行权同时成立。 -/
theorem respondent19_successorAdministrativeOrgan_iff (r : RespondentFacts) :
    (respondent19 r).successorAdministrativeOrganRespondent = .established ↔
      r.reviewRequested = .established ∧ r.organAbolishedOrChanged = .established ∧
        r.successorExercisesFunction = .established := by
  simp [respondent19, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
承继机关字段否定：申请、机关撤销或职权变更、承继机关行权任一明确不成立。 -/
theorem respondent19_successorAdministrativeOrgan_negated_iff (r : RespondentFacts) :
    (respondent19 r).successorAdministrativeOrganRespondent = .negated ↔
      r.reviewRequested = .negated ∨ r.organAbolishedOrChanged = .negated ∨
        r.successorExercisesFunction = .negated := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases h <;> cases i <;> simp [respondent19, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
承继机关字段未定：无构件明确不成立、且三者不全成立。 -/
theorem respondent19_successorAdministrativeOrgan_undetermined_iff (r : RespondentFacts) :
    (respondent19 r).successorAdministrativeOrganRespondent = .undetermined ↔
      r.reviewRequested ≠ .negated ∧ r.organAbolishedOrChanged ≠ .negated ∧
        r.successorExercisesFunction ≠ .negated ∧
        ¬(r.reviewRequested = .established ∧ r.organAbolishedOrChanged = .established ∧
          r.successorExercisesFunction = .established) := by
  rcases r with ⟨a,b,c,d,e,f,g,h,i⟩
  cases a <;> cases h <;> cases i <;> simp [respondent19, FactStatus.and] <;> decide

/-- 合成用例：仅受委托组织作出行为且委托机关存在，第四、五位本应分别指向
不同字段。 -/
def swapWitnessCase : RespondentFacts :=
  { reviewRequested := .established, madeByAdministrativeOrgan := .negated,
    madeByAuthorizedOrganization := .negated, authorizationInLawRegulationRule := .negated,
    madeByEntrustedOrganization := .established, entrustingOrganExists := .established,
    madeJointlyByName := .negated, organAbolishedOrChanged := .negated,
    successorExercisesFunction := .negated }

/-- 将第四位（授权组织及依据）与第五位（受托行为及委托机关）互换的合成变体。 -/
def swapAuthEntrust (r : RespondentFacts) : RespondentFacts :=
  { r with madeByAuthorizedOrganization := r.madeByEntrustedOrganization,
           authorizationInLawRegulationRule := r.entrustingOrganExists,
           madeByEntrustedOrganization := r.madeByAuthorizedOrganization,
           entrustingOrganExists := r.authorizationInLawRegulationRule }

/-- 见证：第四、五位互换后授权组织字段归属翻转，故该字段三态定理不可在交换
模型下保持。 -/
theorem swapAuthEntrust_authorized_differs :
    (respondent19 (swapAuthEntrust swapWitnessCase)).authorizedOrganizationRespondent =
        .established ∧
      (respondent19 swapWitnessCase).authorizedOrganizationRespondent = .negated := by
  decide

/-- 见证：同一交换变体使委托机关字段归属翻转。 -/
theorem swapAuthEntrust_entrusting_differs :
    (respondent19 (swapAuthEntrust swapWitnessCase)).entrustingAdministrativeOrganRespondent =
        .negated ∧
      (respondent19 swapWitnessCase).entrustingAdministrativeOrganRespondent = .established := by
  decide

/-- 见证：第一位（复议申请）恒否时，各字段在否定条件下均被判为“否”，被否定
三态定理识别，而非漏检。 -/
theorem allFields_negated_when_noApplication (r : RespondentFacts)
    (h : r.reviewRequested = .negated) :
    (respondent19 r).administrativeOrganRespondent = .negated ∧
    (respondent19 r).authorizedOrganizationRespondent = .negated ∧
    (respondent19 r).entrustingAdministrativeOrganRespondent = .negated ∧
    (respondent19 r).jointAdministrativeOrgansRespondent = .negated ∧
    (respondent19 r).successorAdministrativeOrganRespondent = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [respondent19, h, FactStatus.and]


/-- 候选扩张解释的行政行为外延：在字面定义之外把受委托组织的行为也纳入。 -/
@[legal_auxiliary "候选解释比较谓词，不进入现行规则集"]
def openAct2 (a : ActFacts) : FactStatus :=
  (administrativeAct2Literal a).or a.byEntrustedOrganization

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
  holds := fun a => administrativeAct2Literal a = .established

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
    change administrativeAct2Literal entrustedOnlyCase = .established at h
    exact absurd h (by decide)

@[legal_auxiliary "合成比较用例：仅受委托组织作出行为，其余四项适用范围事实成立"]
def entrustedScopeCase : ScopeFacts :=
  { applicantQualified := .established, rightsInfringementBelief := .established,
    applicationFiled := .established, handledByReconsiderationOrgan := .established,
    act := entrustedOnlyCase }

@[legal_auxiliary "合成比较用例：受委托组织作出行为且委托机关存在"]
def entrustedRespondentCase : RespondentFacts :=
  { reviewRequested := .established, madeByAdministrativeOrgan := .negated,
    madeByAuthorizedOrganization := .negated, authorizationInLawRegulationRule := .negated,
    madeByEntrustedOrganization := .established, entrustingOrganExists := .established,
    madeJointlyByName := .negated, organAbolishedOrChanged := .negated,
    successorExercisesFunction := .negated }

/-- 防误报；不作为缺陷入库；待法学复核。
仅受委托组织作出行为时，第2条第2款字面未命中但适用层面及本法适用范围
均保留未定，不以封闭列举直接否定；同时第19条第3款将委托机关确定为被申请人。 -/
theorem entrustedOnly_art2_pending_and_art19_respondent :
    art2Model.expected entrustedScopeCase =
      (.negated, .undetermined, .undetermined) ∧
    (respondent19 entrustedRespondentCase).entrustingAdministrativeOrganRespondent = .established := by
  decide

end CnLaw.Semantics.ReconsiderationDefinitions
