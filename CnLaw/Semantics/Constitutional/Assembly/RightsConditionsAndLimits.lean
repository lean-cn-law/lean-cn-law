import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第四条：行使权利的条件与界限

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第四条：

公民在行使集会、游行、示威的权利的时候，必须遵守宪法和法律，不得反对宪法所确定的基本原则，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。

本模块核验第4条：公民行使集会、游行、示威权利 ∧ 遵守宪法和法律 ∧ 不反对宪法所确定的基本原则 ∧ 不损害国家的、社会的、集体的利益和其他公民的合法的自由和权利 → 第4条要求成立。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits

open CnLaw CnLaw.Organization

@[legal_model] structure RightsConditionsAndLimitsFacts where
  /-- 公民行使集会、游行、示威的权利。 -/
  exercisesAssemblyRights : FactStatus
  /-- 遵守宪法和法律。 -/
  compliesWithConstitutionAndLaw : FactStatus
  /-- 反对宪法所确定的基本原则。 -/
  opposesConstitutionalFundamentalPrinciples : FactStatus
  /-- 损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。 -/
  harmsStateSocialCollectiveInterestsOrOthersRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4RightsConditionsAndLimits :
    LegalModel (RightsConditionsAndLimitsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 4 "1"
       "公民在行使集会、游行、示威的权利的时候，必须遵守宪法和法律，不得反对宪法所确定的基本原则，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。"
     methods := [.literal]
     conclusion := "公民行使集会、游行、示威权利 ∧ 遵守宪法和法律 ∧ 不反对宪法所确定的基本原则 ∧ 不损害国家、社会、集体利益和其他公民合法自由和权利的，第4条要求成立；否则不成立。"
     scopeNote := "只核第4条四要件：行使权利、守法、不反对基本原则与不损害利益的认定由外部事实或有权解释核定。"
     externalFacts := ["公民是否行使集会、游行、示威的权利，是否遵守宪法和法律，是否反对宪法所确定的基本原则，是否损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。"] },
   fun f =>
     ((f.exercisesAssemblyRights.and f.compliesWithConstitutionAndLaw).and
        f.opposesConstitutionalFundamentalPrinciples.not).and
        f.harmsStateSocialCollectiveInterestsOrOthersRights.not⟩

theorem art4_rights_conditions_and_limits_iff (f : RightsConditionsAndLimitsFacts) :
    art4RightsConditionsAndLimits.expected f = .established ↔
      (f.exercisesAssemblyRights = .established ∧
        f.compliesWithConstitutionAndLaw = .established ∧
        f.opposesConstitutionalFundamentalPrinciples = .negated ∧
        f.harmsStateSocialCollectiveInterestsOrOthersRights = .negated) := by
  unfold art4RightsConditionsAndLimits
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art4_rights_conditions_and_limits_negated_iff (f : RightsConditionsAndLimitsFacts) :
    art4RightsConditionsAndLimits.expected f = .negated ↔
      (f.exercisesAssemblyRights = .negated ∨
        f.compliesWithConstitutionAndLaw = .negated ∨
        f.opposesConstitutionalFundamentalPrinciples = .established ∨
        f.harmsStateSocialCollectiveInterestsOrOthersRights = .established) := by
  unfold art4RightsConditionsAndLimits
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art4_rights_conditions_and_limits_edges :
    art4RightsConditionsAndLimits.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art4RightsConditionsAndLimits.expected ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art4RightsConditionsAndLimits.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art4RightsConditionsAndLimits.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4RightsConditionsAndLimits.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4RightsConditionsAndLimits.expected ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4RightsConditionsAndLimits.reading.source.provision.article.base,
        art4RightsConditionsAndLimits.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits
