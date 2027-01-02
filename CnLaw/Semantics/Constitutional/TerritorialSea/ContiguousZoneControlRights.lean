import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第十三条：毗连区管制权

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第十三条：

中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。

本模块核验第13条：中国有权在毗连区内行使管制权 ∧ 为防止和惩处在中国陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理法律法规的行为 → 第13条要求成立。
管制权与违法行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights

open CnLaw CnLaw.Organization

@[legal_model] structure ContiguousZoneControlRightsFacts where
  /-- 中国有权在毗连区内行使管制权。 -/
  exercisesControlRightsInContiguousZone : FactStatus
  /-- 为防止和惩处在中国陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理法律法规的行为。 -/
  preventsAndPunishesListedViolationsInLandTerritoryInternalWatersOrTerritorialSea : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13ContiguousZoneControlRights :
    LegalModel (ContiguousZoneControlRightsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 13 "1"
       "中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。"
     methods := [.literal]
     conclusion := "中国在毗连区内行使管制权 ∧ 为防止惩处在中国陆地领土、内水或领海内违反安全、海关、财政、卫生或入境出境管理法律法规行为的，第13条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第13条两要件：毗连区管制权及所列违法行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国在毗连区内行使管制权，是否为防止和惩处在中国陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理法律法规的行为。"] },
   fun f =>
     f.exercisesControlRightsInContiguousZone.and
       f.preventsAndPunishesListedViolationsInLandTerritoryInternalWatersOrTerritorialSea⟩

theorem art13_contiguous_zone_control_iff (f : ContiguousZoneControlRightsFacts) :
    art13ContiguousZoneControlRights.expected f = .established ↔
      (f.exercisesControlRightsInContiguousZone = .established ∧
        f.preventsAndPunishesListedViolationsInLandTerritoryInternalWatersOrTerritorialSea = .established) := by
  unfold art13ContiguousZoneControlRights
  simp only [FactStatus.and_eq_established_iff]

theorem art13_contiguous_zone_control_negated_iff (f : ContiguousZoneControlRightsFacts) :
    art13ContiguousZoneControlRights.expected f = .negated ↔
      (f.exercisesControlRightsInContiguousZone = .negated ∨
        f.preventsAndPunishesListedViolationsInLandTerritoryInternalWatersOrTerritorialSea = .negated) := by
  unfold art13ContiguousZoneControlRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art13_contiguous_zone_control_edges :
    art13ContiguousZoneControlRights.expected ⟨.established, .established⟩ = .established ∧
    art13ContiguousZoneControlRights.expected ⟨.negated, .established⟩ = .negated ∧
    art13ContiguousZoneControlRights.expected ⟨.established, .negated⟩ = .negated ∧
    art13ContiguousZoneControlRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13ContiguousZoneControlRights.reading.source.provision.article.base,
        art13ContiguousZoneControlRights.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.ContiguousZoneControlRights
