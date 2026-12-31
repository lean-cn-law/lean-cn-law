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

本模块核验第61条的三组要件：
处分：社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 给予处分 → 第61条处分要求成立；
刑事责任：社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 第61条刑事责任要求成立；
列举行为范围：行为（一）至（六）任一成立 → 第61条“有下列行为之一”成立。
“索取、收受贿赂”“不履行法定职责”“体罚、虐待”“违反法律规定限制或者变相限制人身自由”“泄露秘密”“打击报复”“其他违纪违法行为”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.OfficialLiability

open CnLaw CnLaw.Organization

/-! ## 一、第61条：应当给予处分 -/

@[legal_model] structure DisciplinaryLiabilityFacts where
  /-- 社区矫正机构工作人员和其他国家工作人员。 -/
  isStaffOrOtherStateFunctionary : FactStatus
  /-- 有列举行为之一。 -/
  commitsOneOfListedActs : FactStatus
  /-- 给予处分。 -/
  givesDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61DisciplinaryLiability :
    LegalModel (DisciplinaryLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 给予处分的，第61条处分要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第61条处分的三要件：“列举行为之一”（第61条（一）至（六））的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正机构工作人员和其他国家工作人员，是否有第61条列举行为之一，是否给予处分。"] },
   fun f =>
     (f.isStaffOrOtherStateFunctionary.and f.commitsOneOfListedActs).and
       f.givesDiscipline⟩

theorem art61_disciplinary_liability_iff (f : DisciplinaryLiabilityFacts) :
    art61DisciplinaryLiability.expected f = .established ↔
      (f.isStaffOrOtherStateFunctionary = .established ∧
        f.commitsOneOfListedActs = .established ∧
        f.givesDiscipline = .established) := by
  unfold art61DisciplinaryLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art61_disciplinary_liability_negated_iff (f : DisciplinaryLiabilityFacts) :
    art61DisciplinaryLiability.expected f = .negated ↔
      (f.isStaffOrOtherStateFunctionary = .negated ∨
        f.commitsOneOfListedActs = .negated ∨
        f.givesDiscipline = .negated) := by
  unfold art61DisciplinaryLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art61_disciplinary_liability_edges :
    art61DisciplinaryLiability.expected ⟨.established, .established, .established⟩ = .established ∧
    art61DisciplinaryLiability.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art61DisciplinaryLiability.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art61DisciplinaryLiability.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art61DisciplinaryLiability.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第61条：构成犯罪的刑事责任 -/

@[legal_model] structure CriminalLiabilityFacts where
  /-- 社区矫正机构工作人员和其他国家工作人员。 -/
  isStaffOrOtherStateFunctionary : FactStatus
  /-- 有列举行为之一。 -/
  commitsOneOfListedActs : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  pursuesCriminalLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 61 "1"
       "构成犯罪的，依法追究刑事责任"
     methods := [.literal]
     conclusion := "社区矫正机构工作人员和其他国家工作人员 ∧ 有列举行为之一 ∧ 构成犯罪 ∧ 依法追究刑事责任的，第61条刑事责任要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第61条刑事责任四要件：“构成犯罪”“依法追究刑事责任”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正机构工作人员和其他国家工作人员，是否有列举行为之一，是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     ((f.isStaffOrOtherStateFunctionary.and f.commitsOneOfListedActs).and
        f.constitutesCrime).and f.pursuesCriminalLiabilityAccordingToLaw⟩

theorem art61_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art61CriminalLiability.expected f = .established ↔
      (f.isStaffOrOtherStateFunctionary = .established ∧
        f.commitsOneOfListedActs = .established ∧
        f.constitutesCrime = .established ∧
        f.pursuesCriminalLiabilityAccordingToLaw = .established) := by
  unfold art61CriminalLiability
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art61_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art61CriminalLiability.expected f = .negated ↔
      (f.isStaffOrOtherStateFunctionary = .negated ∨
        f.commitsOneOfListedActs = .negated ∨
        f.constitutesCrime = .negated ∨
        f.pursuesCriminalLiabilityAccordingToLaw = .negated) := by
  unfold art61CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art61_criminal_liability_edges :
    art61CriminalLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art61CriminalLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art61CriminalLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第61条：列举行为（一）至（六）的范围 -/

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
     externalFacts := ["是否具有第61条（一）至（六）中任一行为。"] },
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

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art61DisciplinaryLiability.reading.source.provision.article.base,
        art61DisciplinaryLiability.reading.source.provision.paragraph),
      (art61CriminalLiability.reading.source.provision.article.base,
        art61CriminalLiability.reading.source.provision.paragraph),
      (art61ListedActs.reading.source.provision.article.base,
        art61ListedActs.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(61, "1"), (61, "1"), (61, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.OfficialLiability
