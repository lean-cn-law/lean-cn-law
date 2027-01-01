import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第二十九条：部门及工作人员渎职的处分与刑事责任

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第二十九条：

县级以上人民政府有关部门及其工作人员在英雄烈士保护工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。

本模块核验第29条：
- 三类渎职行为之一：滥用职权、玩忽职守、徇私舞弊（任一项成立即成立）。
- 有前项行为的：对直接负责的主管人员和其他直接责任人员依法给予处分（条件式）。
- 构成犯罪的：依法追究刑事责任（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline

open CnLaw CnLaw.Organization

@[legal_model] structure MisconductFacts where
  /-- 滥用职权。 -/
  abuseOfPower : FactStatus
  /-- 玩忽职守。 -/
  derelictionOfDuty : FactStatus
  /-- 徇私舞弊。 -/
  engagingInSelfDealingOrFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29Misconduct :
    LegalModel (MisconductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 29 "1"
       "县级以上人民政府有关部门及其工作人员在英雄烈士保护工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "滥用职权、玩忽职守、徇私舞弊三类行为之一的，第29条渎职行为要求成立；三类均不属于的不成立。"
     scopeNote := "只核第29条三类渎职行为任一：滥用职权、玩忽职守及徇私舞弊的认定由外部事实或有权解释核定。"
     externalFacts := ["是否滥用职权", "是否玩忽职守", "是否徇私舞弊"] },
   fun f =>
     (f.abuseOfPower.or f.derelictionOfDuty).or
        f.engagingInSelfDealingOrFraud⟩

theorem art29_misconduct_iff (f : MisconductFacts) :
    art29Misconduct.expected f = .established ↔
      (f.abuseOfPower = .established ∨ f.derelictionOfDuty = .established ∨
        f.engagingInSelfDealingOrFraud = .established) := by
  unfold art29Misconduct
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art29_misconduct_negated_iff (f : MisconductFacts) :
    art29Misconduct.expected f = .negated ↔
      (f.abuseOfPower = .negated ∧ f.derelictionOfDuty = .negated ∧
        f.engagingInSelfDealingOrFraud = .negated) := by
  unfold art29Misconduct
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art29_misconduct_edges :
    art29Misconduct.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art29Misconduct.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art29Misconduct.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art29Misconduct.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art29Misconduct.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure DisciplinaryActionFacts where
  /-- 在英雄烈士保护工作中滥用职权、玩忽职守或者徇私舞弊。 -/
  committedMisconduct : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分。 -/
  givenDisciplinaryActionToResponsiblePersonnelAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29DisciplinaryAction :
    LegalModel (DisciplinaryActionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 29 "1"
       "县级以上人民政府有关部门及其工作人员在英雄烈士保护工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "无第29条渎职行为 ∨ 对直接负责主管人员和其他直接责任人员依法给予处分的，第29条处分要求成立；有渎职行为而未依法处分的不成立。"
     scopeNote := "只核第29条处分条件式：渎职行为及对相关责任人员依法处分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在英雄烈士保护工作中滥用职权、玩忽职守或者徇私舞弊", "是否对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun f =>
     f.committedMisconduct.not.or
       f.givenDisciplinaryActionToResponsiblePersonnelAccordingToLaw⟩

theorem art29_disciplinary_action_iff (f : DisciplinaryActionFacts) :
    art29DisciplinaryAction.expected f = .established ↔
      (f.committedMisconduct = .negated ∨
        f.givenDisciplinaryActionToResponsiblePersonnelAccordingToLaw = .established) := by
  unfold art29DisciplinaryAction
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art29_disciplinary_action_negated_iff (f : DisciplinaryActionFacts) :
    art29DisciplinaryAction.expected f = .negated ↔
      (f.committedMisconduct = .established ∧
        f.givenDisciplinaryActionToResponsiblePersonnelAccordingToLaw = .negated) := by
  unfold art29DisciplinaryAction
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art29_disciplinary_action_edges :
    art29DisciplinaryAction.expected ⟨.negated, .negated⟩ = .established ∧
    art29DisciplinaryAction.expected ⟨.established, .established⟩ = .established ∧
    art29DisciplinaryAction.expected ⟨.established, .negated⟩ = .negated ∧
    art29DisciplinaryAction.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 29 "1"
       "县级以上人民政府有关部门及其工作人员在英雄烈士保护工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第29条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第29条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.constitutesCrime.not.or f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art29_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art29CriminalLiability.expected f = .established ↔
      (f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art29CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art29_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art29CriminalLiability.expected f = .negated ↔
      (f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art29CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art29_criminal_liability_edges :
    art29CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art29CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art29CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art29CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29Misconduct.reading.source.provision.article.base,
        art29Misconduct.reading.source.provision.paragraph),
     (art29DisciplinaryAction.reading.source.provision.article.base,
        art29DisciplinaryAction.reading.source.provision.paragraph),
     (art29CriminalLiability.reading.source.provision.article.base,
        art29CriminalLiability.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "1"), (29, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline
