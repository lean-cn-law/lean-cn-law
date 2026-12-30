import CnLaw.Semantics.Administrative.Education.Examinations

/-!
# 国家教育考试中的管理责任
教育法第81条，2021-04-29 第三次修正，2021-04-30 施行。2026-12-30 核对教育部文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

每次核对同一场考试、一个管理主体、一项管理疏失和一名被追责人员。
考场秩序混乱和严重作弊分别取证、分别归因。仅有一项后果时保留解释问题。
处分和刑责均限本条所涉管理行为，否定不排除其他依据。
-/

namespace CnLaw.Semantics.Administrative.Education.ExamManagement
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Education.Examinations

@[legal_source] def managementText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 81) "1"
    "举办国家教育考试，教育行政部门、教育考试机构疏于管理，造成考场秩序混乱、作弊情况严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure Management where
  educationDepartment : FactStatus
  examinationAgency : FactStatus
  negligent : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def lapse : LegalModel (FactStatus → Management → FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "举办国家教育考试时，列明的管理主体疏于管理。"
     scopeNote := "两个主体分别核对，不要求共同失职。"
     assumptions := ["同一项疏失归于所核对的主体。"]
     externalFacts := ["考试性质、教育行政部门或教育考试机构身份及疏于管理的事实。"] },
    fun national m =>
      national.and ((m.educationDepartment.or m.examinationAgency).and m.negligent)⟩

theorem lapse_scope (national : FactStatus) (m : Management) :
    (lapse.expected national m = .established ↔
      national = .established ∧
      (m.educationDepartment = .established ∨ m.examinationAgency = .established) ∧
      m.negligent = .established) ∧
    (lapse.expected national m = .negated ↔
      national = .negated ∨
      (m.educationDepartment = .negated ∧ m.examinationAgency = .negated) ∨
      m.negligent = .negated) := by
  simp only [lapse, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Effects where
  roomDisorder : FactStatus
  disorderCaused : FactStatus
  cheating : FactStatus
  serious : FactStatus
  cheatingCaused : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def attributed : LegalModel (Effects → FactStatus × FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "分别核对所涉管理疏失造成的考场秩序混乱和严重作弊。"
     scopeNote := "因果关系按后果分别判断，作弊严重程度也须另查。"
     assumptions := ["两项因果判断均指向本次所核对的管理疏失。"]
     externalFacts := ["考场秩序混乱、作弊事实及严重程度、管理疏失与相应后果的因果关系。"] },
    fun e =>
      (e.roomDisorder.and e.disorderCaused, e.cheating.and (e.serious.and e.cheatingCaused))⟩

theorem causal_evidence (e : Effects) :
    ((attributed.expected e).1 = .established ↔
      e.roomDisorder = .established ∧ e.disorderCaused = .established) ∧
    ((attributed.expected e).2 = .established ↔
      e.cheating = .established ∧ e.serious = .established ∧ e.cheatingCaused = .established) := by
  simp only [attributed, FactStatus.and_eq_established_iff, iff_self, and_self]

/-- 两端都有把握才给出确定判断。单项成立是否足够留待解释。 -/
@[legal_model] def resultEvidence : LegalModel (Effects → FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "两项可归责后果均成立则确认，均排除则否定，其余待核。"
     scopeNote := "只给出并列后果共同出现或均未出现时的确定答案，不判单项足够与否。"
     assumptions := ["单项后果成立时的待核包括解释上的保留，不等于事实不清。"]
     externalFacts := ["同一场考试中两项后果的事实和各自归因证据。"] },
    fun e =>
      let pair := attributed.expected e
      match pair.1, pair.2 with
      | .established, .established => .established
      | .negated, .negated => .negated
      | _, _ => .undetermined⟩

theorem evidence_bounds (e : Effects) :
    (resultEvidence.expected e = .established ↔
      (attributed.expected e).1 = .established ∧ (attributed.expected e).2 = .established) ∧
    (resultEvidence.expected e = .negated ↔
      (attributed.expected e).1 = .negated ∧ (attributed.expected e).2 = .negated) := by
  simp only [resultEvidence]
  generalize attributed.expected e = p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem missing_cause (cause : FactStatus) :
    resultEvidence.expected ⟨.established, .established, .established, .established, cause⟩ =
      (if cause = .established then .established else .undetermined) := by
  cases cause <;> rfl

@[legal_model] structure Person where
  supervisor : FactStatus
  directlyInCharge : FactStatus
  otherDirectlyResponsible : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def accountable : LegalModel (Person → FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "所核对人员是直接负责的主管人员或其他直接责任人员。"
     scopeNote := "仅有主管头衔不够，其他直接责任人员无需主管身份。"
     assumptions := ["责任关系须针对同一项管理疏失。"]
     externalFacts := ["主管身份、直接负责事实、其他直接责任人员资格。"] },
    fun p => (p.supervisor.and p.directlyInCharge).or p.otherDirectlyResponsible⟩

theorem accountable_person (p : Person) :
    (accountable.expected p = .established ↔
      (p.supervisor = .established ∧ p.directlyInCharge = .established) ∨
      p.otherDirectlyResponsible = .established) ∧
    (accountable.expected p = .negated ↔
      (p.supervisor = .negated ∨ p.directlyInCharge = .negated) ∧
      p.otherDirectlyResponsible = .negated) := by
  simp only [accountable, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Consequences where
  discipline : FactStatus
  criminalLiability : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def consequences :
    LegalModel (FactStatus → Management → Effects → Person → FactStatus → Consequences) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "对符合本条条件的人员依法给予处分。其相关行为构成犯罪的，依法追究刑事责任。"
     scopeNote := "刑责只核本条所涉行为的转引，既不选择罪名，也不以先作出处分为条件。"
     assumptions := ["构成犯罪须另据刑法核定，不能从管理疏失或者作弊严重直接推定。"]
     externalFacts := ["考试、管理主体及疏失、后果和归因、个人责任及其相关行为是否构成犯罪。"] },
    fun national m e p crime =>
      let covered := (lapse.expected national m).and
        ((resultEvidence.expected e).and (accountable.expected p))
      ⟨covered, covered.and crime⟩⟩

theorem disciplinary_grounds (n : FactStatus) (m : Management) (e : Effects)
    (p : Person) (crime : FactStatus) :
    let out := consequences.expected n m e p crime
    (out.discipline = .established ↔
      lapse.expected n m = .established ∧
      resultEvidence.expected e = .established ∧ accountable.expected p = .established) ∧
    (out.discipline = .negated ↔
      lapse.expected n m = .negated ∨
      resultEvidence.expected e = .negated ∨ accountable.expected p = .negated) := by
  simp only [consequences, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem crime_independent (n : FactStatus) (m : Management) (e : Effects)
    (p : Person) (crime : FactStatus) :
    let out := consequences.expected n m e p crime
    out.discipline = (consequences.expected n m e p .negated).discipline ∧
    (out.criminalLiability = .established ↔ out.discipline = .established ∧ crime = .established) ∧
    (out.criminalLiability = .negated ↔ out.discipline = .negated ∨ crime = .negated) := by
  exact ⟨rfl, FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

theorem supervisor_title (charge : FactStatus) :
    let r := consequences.expected .established ⟨.established, .negated, .established⟩
      ⟨.established, .established, .established, .established, .established⟩
      ⟨.established, charge, .negated⟩ .undetermined
    r.discipline = charge ∧ r.criminalLiability = charge.and .undetermined := by
  cases charge <;> exact ⟨rfl, rfl⟩

theorem other_staff (crime : FactStatus) :
    consequences.expected .established ⟨.negated, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩
      ⟨.negated, .negated, .established⟩ crime = ⟨.established, crime⟩ := by
  cases crime <;> rfl

/-! ## 同次考试中的三类对象 -/

/-- 同一场考试的两份记录须先核对考试性质。同值不证明两份记录指向同一场考试。 -/
@[legal_model] structure ExamFile where
  candidate : CandidateFacts
  actor : OrderFacts
  consistent : candidate.nationalExam = actor.nationalExam

@[legal_model] structure ExamReview where
  candidateActions : FactStatus × FactStatus × FactStatus
  disorderAct : FactStatus
  managementCase : Consequences

@[legal_model] def incident :
    LegalModel (ExamFile → FactStatus → Nat → Management → Effects → Person → FactStatus → ExamReview) :=
  ⟨{ source := managementText, methods := [.literal]
     supporting := [⟨candidateBinding.reading.source, .relatedProvision, "考生措施及严重情节下的拟停考年限。"⟩,
       ⟨disruptionBinding.reading.source, .relatedProvision, "组织或者个人扰乱考试秩序的行为。"⟩]
     conclusion := "分别核对考生措施、扰序行为和管理人员责任。"
     scopeNote := "第79条沿用原模块的现场措施、可取消事项和拟停考整年数判断。第80条只查行为。"
     assumptions := ["两份记录、管理行为与所查后果须指向同一场考试。考试性质有冲突先核实。"]
     externalFacts := ["考生及行为人各自事实、考生情节与拟停考年数、管理失职及责任人员、犯罪构成。"] },
    fun file serious years m e p crime =>
      { candidateActions := candidateBinding.expected file.candidate serious years
        disorderAct := disruptionBinding.expected file.actor
        managementCase := consequences.expected file.candidate.nationalExam m e p crime }⟩

theorem same_examination (f : ExamFile) (serious : FactStatus) (years : Nat)
    (m : Management) (e : Effects) (p : Person) (crime : FactStatus) :
    let r := incident.expected f serious years m e p crime
    r.candidateActions = candidateMeasures f.candidate serious years ∧
    r.disorderAct = disruption f.actor ∧
    r.managementCase = consequences.expected f.actor.nationalExam m e p crime := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← f.consistent]
  rfl

/-- 仅就代考事由，两人的行为仍须分别取证。 -/
theorem proxy_separation (n used stood serious crime : FactStatus) (years : Nat)
    (m : Management) (e : Effects) (p : Person) :
    let f : ExamFile :=
      ⟨⟨n, .established, .negated, .negated, .negated, used, .negated⟩,
       ⟨n, .negated, .negated, stood, .negated, .undetermined, .negated⟩, rfl⟩
    let r := incident.expected f serious years m e p crime
    r.candidateActions.1 = n.and used ∧ r.disorderAct = n.and stood ∧
    r.managementCase = consequences.expected n m e p crime := by
  cases n <;> cases used <;> cases stood <;> exact ⟨rfl, rfl, rfl⟩

theorem cheating_without_lapse (e : Effects) (p : Person) (crime : FactStatus) :
    let f : ExamFile :=
      ⟨⟨.established, .established, .negated, .negated, .negated, .established, .negated⟩,
       ⟨.established, .negated, .negated, .established, .negated, .undetermined, .negated⟩, rfl⟩
    let r := incident.expected f .established 1 ⟨.negated, .established, .negated⟩ e p crime
    r.candidateActions.2.2 = .established ∧ r.disorderAct = .established ∧
    r.managementCase = ⟨.negated, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem distinct_seriousness (severity : FactStatus) :
    let f : ExamFile :=
      ⟨⟨.established, .established, .negated, .negated, .negated, .established, .negated⟩,
       ⟨.established, .negated, .negated, .established, .negated, .undetermined, .negated⟩, rfl⟩
    let r := incident.expected f severity 3 ⟨.negated, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩
      ⟨.negated, .negated, .established⟩ .negated
    r.candidateActions.2.2 = severity ∧ r.managementCase = ⟨.established, .negated⟩ := by
  cases severity <;> exact ⟨rfl, rfl⟩

theorem management_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, "1"⟩
    [lapse.reading, attributed.reading, resultEvidence.reading, accountable.reading,
     consequences.reading, incident.reading].map (·.source.provision) = List.replicate 6 (ref 81) ∧
    incident.reading.supporting.map (·.source.provision) = [ref 79, ref 80] := And.intro rfl rfl

example :
    resultEvidence.expected ⟨.negated, .negated, .established, .established, .established⟩ =
      .undetermined ∧
    resultEvidence.expected ⟨.established, .negated, .established, .negated, .established⟩ =
      .negated ∧
    accountable.expected ⟨.established, .negated, .negated⟩ = .negated := by decide

end CnLaw.Semantics.Administrative.Education.ExamManagement
