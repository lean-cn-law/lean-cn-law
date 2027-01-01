import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第六十条：对社区矫正工作人员及其近亲属的侵害行为

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六十条：

社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

模型只比较第六十条对同一行为在同一判断时点的两种处理。
两项法定后果共用犯罪认定，实际追责与处罚另行核验。不同事件或其他规范下的责任关系不在本结论内。
-/

namespace CnLaw.Semantics.CommunityCorrections.StaffRetaliation

open CnLaw CnLaw.Organization

@[legal_model] structure StaffRetaliationFacts where
  /-- 行为人是社区矫正对象。 -/
  isCorrectionSubject : FactStatus
  /-- 实施殴打、威胁、侮辱、骚扰或报复中的任一行为。 -/
  commitsListedAct : FactStatus
  /-- 受害者是社区矫正机构工作人员、其他依法参与者或上述人员的近亲属。 -/
  protectedTarget : FactStatus
  /-- 同一行为在同一判断时点是否构成犯罪，待核不等于不构成。 -/
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60CriminalLiability :
    LegalModel (StaffRetaliationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 60 "1"
       "社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "社区矫正对象对受保护人员实施所列行为之一且构成犯罪时，应当依法追究刑事责任。"
     scopeNote := "同一行为在同一判断时点共用一个犯罪判断。犯罪状态待核不能当作不构成犯罪。本项不要求处罚已实际作出。"
     externalFacts := ["行为人身份、行为类型、受害者身份及该行为是否构成犯罪。"] },
   fun f => f.isCorrectionSubject.and
     (f.commitsListedAct.and (f.protectedTarget.and f.constitutesCrime))⟩

theorem art60_criminal_liability_iff (f : StaffRetaliationFacts) :
    art60CriminalLiability.expected f = .established ↔
      f.isCorrectionSubject = .established ∧ f.commitsListedAct = .established ∧
      f.protectedTarget = .established ∧ f.constitutesCrime = .established := by
  unfold art60CriminalLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art60_criminal_liability_negated_iff (f : StaffRetaliationFacts) :
    art60CriminalLiability.expected f = .negated ↔
      f.isCorrectionSubject = .negated ∨ f.commitsListedAct = .negated ∨
      f.protectedTarget = .negated ∨ f.constitutesCrime = .negated := by
  unfold art60CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art60_criminal_liability_edges :
    art60CriminalLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art60CriminalLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art60CriminalLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.undetermined, .established, .established, .negated⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.negated, .established, .established, .undetermined⟩ = .negated ∧
    art60CriminalLiability.expected ⟨.established, .established, .undetermined, .negated⟩ = .negated := by decide

@[legal_model] def art60PublicSecurityPenalty :
    LegalModel (StaffRetaliationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 60 "1"
       "社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "社区矫正对象对受保护人员实施所列行为之一且尚不构成犯罪时，应当由公安机关依法给予治安管理处罚。"
     scopeNote := "同一行为在同一判断时点共用一个犯罪判断。犯罪状态待核不能当作不构成犯罪。本项不要求处罚已实际作出。"
     externalFacts := ["行为人身份、行为类型、受害者身份及该行为是否构成犯罪。"] },
   fun f => f.isCorrectionSubject.and
     (f.commitsListedAct.and (f.protectedTarget.and f.constitutesCrime.not))⟩

theorem art60_public_security_penalty_iff (f : StaffRetaliationFacts) :
    art60PublicSecurityPenalty.expected f = .established ↔
      f.isCorrectionSubject = .established ∧ f.commitsListedAct = .established ∧
      f.protectedTarget = .established ∧ f.constitutesCrime = .negated := by
  unfold art60PublicSecurityPenalty
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art60_public_security_penalty_negated_iff (f : StaffRetaliationFacts) :
    art60PublicSecurityPenalty.expected f = .negated ↔
      f.isCorrectionSubject = .negated ∨ f.commitsListedAct = .negated ∨
      f.protectedTarget = .negated ∨ f.constitutesCrime = .established := by
  unfold art60PublicSecurityPenalty
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art60_public_security_penalty_edges :
    art60PublicSecurityPenalty.expected ⟨.established, .established, .established, .established⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    art60PublicSecurityPenalty.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art60PublicSecurityPenalty.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined ∧
    art60PublicSecurityPenalty.expected ⟨.negated, .established, .established, .undetermined⟩ = .negated ∧
    art60PublicSecurityPenalty.expected ⟨.established, .established, .undetermined, .negated⟩ = .undetermined := by decide

theorem art60_paths_exclusive (f : StaffRetaliationFacts) :
    ¬ (art60CriminalLiability.expected f = .established ∧
       art60PublicSecurityPenalty.expected f = .established) := by
  rintro ⟨hc, hp⟩
  have c := ((art60_criminal_liability_iff f).mp hc).2.2.2
  have p := ((art60_public_security_penalty_iff f).mp hp).2.2.2
  exact FactStatus.noConfusion (c.symm.trans p)

@[legal_model] structure StaffRetaliationPerformance where
  event : StaffRetaliationFacts
  pursuesCriminalLiabilityAccordingToLaw : FactStatus
  publicSecurityOrganPenalizesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

/-- 分别核验应追责且已追责、应由公安机关处罚且已依法处罚。 -/
@[legal_model] def art60Implementation :
    LegalModel (StaffRetaliationPerformance → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 60 "1"
       "社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "各分量成立须相应处理路径适用且实际依法处理。适用条件或履行事实被否定时，对应分量被否定。"
     scopeNote := "输出顺序为刑事追责、治安处罚。单独的否定结果不能区分该路径不适用与应履行而未履行，须对照同一事件的分流结果。"
     externalFacts := ["同一侵害事件的事实与犯罪认定、是否已依法追究刑事责任、公安机关是否已依法给予治安管理处罚。"] },
   fun f =>
     ((art60CriminalLiability.expected f.event).and f.pursuesCriminalLiabilityAccordingToLaw,
      (art60PublicSecurityPenalty.expected f.event).and f.publicSecurityOrganPenalizesAccordingToLaw)⟩

theorem art60_implementation_iff (f : StaffRetaliationPerformance) :
    ((art60Implementation.expected f).1 = .established ↔
      art60CriminalLiability.expected f.event = .established ∧
      f.pursuesCriminalLiabilityAccordingToLaw = .established) ∧
    ((art60Implementation.expected f).2 = .established ↔
      art60PublicSecurityPenalty.expected f.event = .established ∧
      f.publicSecurityOrganPenalizesAccordingToLaw = .established) := by
  unfold art60Implementation
  simp only [FactStatus.and_eq_established_iff, and_self]

theorem art60_implementation_negated_iff (f : StaffRetaliationPerformance) :
    ((art60Implementation.expected f).1 = .negated ↔
      art60CriminalLiability.expected f.event = .negated ∨
      f.pursuesCriminalLiabilityAccordingToLaw = .negated) ∧
    ((art60Implementation.expected f).2 = .negated ↔
      art60PublicSecurityPenalty.expected f.event = .negated ∨
      f.publicSecurityOrganPenalizesAccordingToLaw = .negated) := by
  unfold art60Implementation
  simp only [FactStatus.and_eq_negated_iff, and_self]

theorem art60_implementation_edges :
    art60Implementation.expected ⟨⟨.established, .established, .established, .established⟩, .established, .established⟩ = (.established, .negated) ∧
    art60Implementation.expected ⟨⟨.established, .established, .established, .established⟩, .undetermined, .established⟩ = (.undetermined, .negated) ∧
    art60Implementation.expected ⟨⟨.established, .established, .established, .established⟩, .negated, .established⟩ = (.negated, .negated) ∧
    art60Implementation.expected ⟨⟨.established, .established, .established, .negated⟩, .established, .established⟩ = (.negated, .established) ∧
    art60Implementation.expected ⟨⟨.established, .established, .established, .negated⟩, .established, .negated⟩ = (.negated, .negated) ∧
    art60Implementation.expected ⟨⟨.established, .established, .established, .undetermined⟩, .established, .established⟩ = (.undetermined, .undetermined) := by decide

example :
    [art60CriminalLiability.reading.source, art60PublicSecurityPenalty.reading.source,
      art60Implementation.reading.source].map
      (fun x => (x.provision.article.base, x.provision.paragraph)) =
    [(60, "1"), (60, "1"), (60, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.StaffRetaliation
