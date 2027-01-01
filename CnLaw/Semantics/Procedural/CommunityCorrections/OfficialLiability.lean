import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第六十一条：工作人员和其他国家工作人员违法行为与处分、刑事责任

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六十一条：

社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任：

（一）利用职务或者工作便利索取、收受贿赂的；

（二）不履行法定职责的；

（三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由的；

（四）泄露社区矫正工作秘密或者其他依法应当保密的信息的；

（五）对依法申诉、控告或者检举的社区矫正对象进行打击报复的；

（六）有其他违纪违法行为的。

本条对同一工作人员、同一行为记录先判断六类情形，再核对处分及刑事责任。
实际处理另行核验，未采取措施不会消除处理义务。
“索取、收受贿赂”“不履行法定职责”“体罚、虐待”“违反法律规定限制或者变相限制人身自由”“泄露秘密”“打击报复”“其他违纪违法行为”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.OfficialLiability

open CnLaw CnLaw.Organization

/-! ## 一、第61条：列举行为（一）至（六）的范围 -/

@[legal_model] structure ListedActsFacts where
  /-- （一）利用职务或者工作便利索取、收受贿赂。 -/
  act1Bribery : FactStatus
  /-- （二）不履行法定职责。 -/
  act2FailsStatutoryDuties : FactStatus
  /-- （三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由。 -/
  act3AbuseOrUnlawfulRestrictionOfLiberty : FactStatus
  /-- （四）泄露社区矫正工作秘密或者其他依法应当保密的信息。 -/
  act4LeaksSecrets : FactStatus
  /-- （五）对依法申诉、控告或者检举的社区矫正对象进行打击报复。 -/
  act5RetaliatesAgainstComplainants : FactStatus
  /-- （六）有其他违纪违法行为。 -/
  act6OtherDisciplinaryOrIllegalActs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61ListedActs :
    LegalModel (ListedActsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "第61条（一）至（六）中任一行为成立的，属于第61条“有下列行为之一”；六项均不成立的不属于。"
     scopeNote := "只核第61条列举行为（一）至（六）的择一：“索取、收受贿赂”“不履行法定职责”“体罚、虐待”“限制或者变相限制人身自由”“泄露秘密”“打击报复”“其他违纪违法行为”的认定由外部事实或有权解释核定。"
     externalFacts := ["第61条各项所涉行为的事实分别由外部核定。"] },
   fun f =>
     (((((f.act1Bribery.or f.act2FailsStatutoryDuties).or
        f.act3AbuseOrUnlawfulRestrictionOfLiberty).or
       f.act4LeaksSecrets).or f.act5RetaliatesAgainstComplainants).or
      f.act6OtherDisciplinaryOrIllegalActs)⟩

theorem art61_listed_acts_iff (f : ListedActsFacts) :
    art61ListedActs.expected f = .established ↔
      (f.act1Bribery = .established ∨
        f.act2FailsStatutoryDuties = .established ∨
        f.act3AbuseOrUnlawfulRestrictionOfLiberty = .established ∨
        f.act4LeaksSecrets = .established ∨
        f.act5RetaliatesAgainstComplainants = .established ∨
        f.act6OtherDisciplinaryOrIllegalActs = .established) := by
  unfold art61ListedActs
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art61_listed_acts_negated_iff (f : ListedActsFacts) :
    art61ListedActs.expected f = .negated ↔
      (f.act1Bribery = .negated ∧
        f.act2FailsStatutoryDuties = .negated ∧
        f.act3AbuseOrUnlawfulRestrictionOfLiberty = .negated ∧
        f.act4LeaksSecrets = .negated ∧
        f.act5RetaliatesAgainstComplainants = .negated ∧
        f.act6OtherDisciplinaryOrIllegalActs = .negated) := by
  unfold art61ListedActs
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art61_listed_acts_edges :
    art61ListedActs.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art61ListedActs.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art61ListedActs.expected ⟨.undetermined, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、依同一六项事实判断处分及刑事责任 -/

@[legal_model] structure OfficialLiabilityFacts where
  /-- 社区矫正机构工作人员或其他国家工作人员。 -/
  isStaffOrOtherStateFunctionary : FactStatus
  acts : ListedActsFacts
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61DisciplinaryLiability :
    LegalModel (OfficialLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "所列工作人员有第六十一条列举行为之一，应当给予处分。"
     scopeNote := "六项行为的择一结果直接由同一份事实计算。处分与刑事责任可以并存。实际处理结果不作适用前提。"
     externalFacts := ["工作人员身份、六项行为分别是否成立。"] },
   fun f => f.isStaffOrOtherStateFunctionary.and (art61ListedActs.expected f.acts)⟩

theorem art61_disciplinary_liability_iff (f : OfficialLiabilityFacts) :
    art61DisciplinaryLiability.expected f = .established ↔
      f.isStaffOrOtherStateFunctionary = .established ∧
      art61ListedActs.expected f.acts = .established := by
  unfold art61DisciplinaryLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art61_disciplinary_liability_negated_iff (f : OfficialLiabilityFacts) :
    art61DisciplinaryLiability.expected f = .negated ↔
      f.isStaffOrOtherStateFunctionary = .negated ∨
      art61ListedActs.expected f.acts = .negated := by
  unfold art61DisciplinaryLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art61_disciplinary_liability_edges :
    art61DisciplinaryLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .established, .negated, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .negated, .established, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .established, .negated, .negated⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .established, .negated⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .negated, .established⟩, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩, .established⟩ = .negated ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.negated, .undetermined, .negated, .negated, .negated, .negated⟩, .established⟩ = .undetermined ∧
    art61DisciplinaryLiability.expected ⟨.negated, ⟨.established, .established, .established, .established, .established, .established⟩, .established⟩ = .negated ∧
    art61DisciplinaryLiability.expected ⟨.undetermined, ⟨.established, .established, .established, .established, .established, .established⟩, .established⟩ = .undetermined ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .undetermined⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .negated⟩ = .established := by decide

@[legal_model] def art61CriminalLiability :
    LegalModel (OfficialLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "所列工作人员有第六十一条列举行为之一且构成犯罪，应当依法追究刑事责任。"
     scopeNote := "六项行为的择一结果直接由同一份事实计算。处分与刑事责任可以并存。实际处理结果不作适用前提。"
     externalFacts := ["工作人员身份、六项行为分别是否成立、是否构成犯罪。"] },
   fun f => (f.isStaffOrOtherStateFunctionary.and (art61ListedActs.expected f.acts)).and f.constitutesCrime⟩

theorem art61_criminal_liability_iff (f : OfficialLiabilityFacts) :
    art61CriminalLiability.expected f = .established ↔
      f.isStaffOrOtherStateFunctionary = .established ∧
      art61ListedActs.expected f.acts = .established ∧ f.constitutesCrime = .established := by
  unfold art61CriminalLiability
  simp only [FactStatus.and_eq_established_iff, and_assoc]

theorem art61_criminal_liability_negated_iff (f : OfficialLiabilityFacts) :
    art61CriminalLiability.expected f = .negated ↔
      f.isStaffOrOtherStateFunctionary = .negated ∨
      art61ListedActs.expected f.acts = .negated ∨ f.constitutesCrime = .negated := by
  unfold art61CriminalLiability
  simp only [FactStatus.and_eq_negated_iff, or_assoc]

theorem art61_criminal_liability_edges :
    art61CriminalLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .established, .negated, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .negated, .established, .negated, .negated, .negated⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .established, .negated, .negated⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .established, .negated⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .negated, .established⟩, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩, .established⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.established, ⟨.negated, .undetermined, .negated, .negated, .negated, .negated⟩, .established⟩ = .undetermined ∧
    art61CriminalLiability.expected ⟨.negated, ⟨.established, .established, .established, .established, .established, .established⟩, .established⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.undetermined, ⟨.established, .established, .established, .established, .established, .established⟩, .established⟩ = .undetermined ∧
    art61CriminalLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .undetermined⟩ = .undetermined ∧
    art61CriminalLiability.expected ⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .negated⟩ = .negated := by decide

theorem art61_no_listed_act (f : OfficialLiabilityFacts)
    (h : art61ListedActs.expected f.acts = .negated) :
    art61DisciplinaryLiability.expected f = .negated ∧
    art61CriminalLiability.expected f = .negated :=
  ⟨(art61_disciplinary_liability_negated_iff f).mpr (.inr h),
   (art61_criminal_liability_negated_iff f).mpr (.inr (.inl h))⟩

theorem art61_listed_act_undetermined (f : OfficialLiabilityFacts)
    (h : art61ListedActs.expected f.acts = .undetermined) :
    art61DisciplinaryLiability.expected f ≠ .established ∧
    art61CriminalLiability.expected f ≠ .established := by
  simp [art61_disciplinary_liability_iff, art61_criminal_liability_iff, h]

theorem art61_criminal_implies_discipline (f : OfficialLiabilityFacts)
    (h : art61CriminalLiability.expected f = .established) :
    art61DisciplinaryLiability.expected f = .established := by
  obtain ⟨who, act, _⟩ := (art61_criminal_liability_iff f).mp h
  exact (art61_disciplinary_liability_iff f).mpr ⟨who, act⟩

/-! ## 三、处分和刑事追责的履行情况 -/

@[legal_model] structure OfficialPerformanceFacts where
  event : OfficialLiabilityFacts
  givesDiscipline : FactStatus
  pursuesCriminalLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61Performance :
    LegalModel (OfficialPerformanceFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "两个分量依次核验应处分且已处分、应追究刑事责任且已依法追究刑事责任。"
     scopeNote := "各分量的否定可能来自不适用，也可能来自未落实。是否负有处理义务应分别查看前两个责任模型。"
     externalFacts := ["同一事件的人员、行为和犯罪认定，以及处分与刑事追责的实际履行情况。"] },
   fun f =>
     ((art61DisciplinaryLiability.expected f.event).and f.givesDiscipline,
      (art61CriminalLiability.expected f.event).and f.pursuesCriminalLiabilityAccordingToLaw)⟩

theorem art61_performance_iff (f : OfficialPerformanceFacts) :
    ((art61Performance.expected f).1 = .established ↔
      art61DisciplinaryLiability.expected f.event = .established ∧ f.givesDiscipline = .established) ∧
    ((art61Performance.expected f).2 = .established ↔
      art61CriminalLiability.expected f.event = .established ∧
      f.pursuesCriminalLiabilityAccordingToLaw = .established) := by
  unfold art61Performance
  simp only [FactStatus.and_eq_established_iff, and_self]

theorem art61_performance_negated_iff (f : OfficialPerformanceFacts) :
    ((art61Performance.expected f).1 = .negated ↔
      art61DisciplinaryLiability.expected f.event = .negated ∨ f.givesDiscipline = .negated) ∧
    ((art61Performance.expected f).2 = .negated ↔
      art61CriminalLiability.expected f.event = .negated ∨
      f.pursuesCriminalLiabilityAccordingToLaw = .negated) := by
  unfold art61Performance
  simp only [FactStatus.and_eq_negated_iff, and_self]

theorem art61_performance_edges :
    art61Performance.expected ⟨⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .established⟩, .established, .established⟩ = (.established, .established) ∧
    art61Performance.expected ⟨⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .established⟩, .negated, .established⟩ = (.negated, .established) ∧
    art61Performance.expected ⟨⟨.established, ⟨.established, .negated, .negated, .negated, .negated, .negated⟩, .established⟩, .established, .undetermined⟩ = (.established, .undetermined) ∧
    art61Performance.expected ⟨⟨.established, ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩, .established⟩, .established, .established⟩ = (.negated, .negated) ∧
    art61Performance.expected ⟨⟨.established, ⟨.negated, .negated, .negated, .undetermined, .negated, .negated⟩, .established⟩, .established, .established⟩ = (.undetermined, .undetermined) := by decide

example :
    [art61ListedActs.reading.source, art61DisciplinaryLiability.reading.source,
     art61CriminalLiability.reading.source, art61Performance.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(61, "1"), (61, "1"), (61, "1"), (61, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.OfficialLiability
