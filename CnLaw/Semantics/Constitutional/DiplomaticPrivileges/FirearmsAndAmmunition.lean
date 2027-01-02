import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第十九条：使馆及使馆人员携运自用枪支子弹入境

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第十九条：

使馆和使馆人员携运自用的枪支、子弹入境，必须经中国政府批准，并且按中国政府的有关规定办理。

本模块核验第19条：使馆或使馆人员携运自用枪支、子弹入境 ∧ 经中国政府批准 ∧ 按中国政府的有关规定办理 → 第19条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition

open CnLaw CnLaw.Organization

@[legal_model] structure FirearmsAndAmmunitionFacts where
  /-- 使馆或使馆人员携运自用的枪支、子弹入境。 -/
  carriesSelfUseFirearmsOrAmmunitionIntoPRC : FactStatus
  /-- 经中国政府批准。 -/
  approvedByPRCGovernment : FactStatus
  /-- 按中国政府的有关规定办理。 -/
  handledPerRelevantPRCGovernmentRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19FirearmsAndAmmunition :
    LegalModel (FirearmsAndAmmunitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 19 "1"
       "使馆和使馆人员携运自用的枪支、子弹入境，必须经中国政府批准，并且按中国政府的有关规定办理。"
     methods := [.literal]
     conclusion := "使馆或使馆人员携运自用枪支子弹入境 ∧ 经中国政府批准 ∧ 按中国政府有关规定办理的，第19条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第19条三要件：携运自用枪支子弹入境、批准及按有关规定办理的认定由外部事实或有权解释核定。"
     externalFacts := ["使馆或使馆人员是否携运自用枪支、子弹入境，是否经中国政府批准，是否按中国政府的有关规定办理。"] },
   fun f =>
     (f.carriesSelfUseFirearmsOrAmmunitionIntoPRC.and
        f.approvedByPRCGovernment).and
        f.handledPerRelevantPRCGovernmentRules⟩

theorem art19_firearms_and_ammunition_iff (f : FirearmsAndAmmunitionFacts) :
    art19FirearmsAndAmmunition.expected f = .established ↔
      (f.carriesSelfUseFirearmsOrAmmunitionIntoPRC = .established ∧
        f.approvedByPRCGovernment = .established ∧
        f.handledPerRelevantPRCGovernmentRules = .established) := by
  unfold art19FirearmsAndAmmunition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_firearms_and_ammunition_negated_iff (f : FirearmsAndAmmunitionFacts) :
    art19FirearmsAndAmmunition.expected f = .negated ↔
      (f.carriesSelfUseFirearmsOrAmmunitionIntoPRC = .negated ∨
        f.approvedByPRCGovernment = .negated ∨
        f.handledPerRelevantPRCGovernmentRules = .negated) := by
  unfold art19FirearmsAndAmmunition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_firearms_and_ammunition_edges :
    art19FirearmsAndAmmunition.expected ⟨.established, .established, .established⟩ = .established ∧
    art19FirearmsAndAmmunition.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19FirearmsAndAmmunition.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19FirearmsAndAmmunition.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19FirearmsAndAmmunition.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19FirearmsAndAmmunition.reading.source.provision.article.base,
        art19FirearmsAndAmmunition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition
