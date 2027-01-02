import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十三条：引导公民通过多种形式铭记事迹传承精神

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十三条：

县级以上人民政府有关部门应当引导公民通过瞻仰英雄烈士纪念设施、集体宣誓、网上祭奠等形式，铭记英雄烈士的事迹，传承和弘扬英雄烈士的精神。

本模块核验第13条：引导公民通过瞻仰纪念设施、集体宣誓、网上祭奠等形式 ∧ 铭记英雄烈士事迹 ∧ 传承和弘扬英雄烈士精神 → 第13条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities

open CnLaw CnLaw.Organization

@[legal_model] structure GuidingCommemorationFacts where
  /-- 引导公民通过瞻仰英雄烈士纪念设施、集体宣誓、网上祭奠等形式。 -/
  guidesCitizensThroughVisitingFacilitiesCollectiveOathOnlineMemorialsEtc : FactStatus
  /-- 铭记英雄烈士的事迹。 -/
  remembersDeedsOfHeroesAndMartyrs : FactStatus
  /-- 传承和弘扬英雄烈士的精神。 -/
  inheritsAndPromotesSpiritOfHeroesAndMartyrs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13GuidingCommemorationActivities :
    LegalModel (GuidingCommemorationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 13 "1"
       "县级以上人民政府有关部门应当引导公民通过瞻仰英雄烈士纪念设施、集体宣誓、网上祭奠等形式，铭记英雄烈士的事迹，传承和弘扬英雄烈士的精神。"
     methods := [.literal]
     conclusion := "引导公民通过多种形式 ∧ 铭记英雄烈士事迹 ∧ 传承弘扬英雄烈士精神的，第13条要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第13条三项：引导形式、铭记事迹及传承弘扬精神的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上人民政府有关部门是否引导公民通过瞻仰英雄烈士纪念设施、集体宣誓、网上祭奠等形式", "是否铭记英雄烈士的事迹", "是否传承和弘扬英雄烈士的精神"] },
   fun f =>
     (f.guidesCitizensThroughVisitingFacilitiesCollectiveOathOnlineMemorialsEtc.and
        f.remembersDeedsOfHeroesAndMartyrs).and
        f.inheritsAndPromotesSpiritOfHeroesAndMartyrs⟩

theorem art13_guiding_commemoration_iff (f : GuidingCommemorationFacts) :
    art13GuidingCommemorationActivities.expected f = .established ↔
      (f.guidesCitizensThroughVisitingFacilitiesCollectiveOathOnlineMemorialsEtc = .established ∧
        f.remembersDeedsOfHeroesAndMartyrs = .established ∧
        f.inheritsAndPromotesSpiritOfHeroesAndMartyrs = .established) := by
  unfold art13GuidingCommemorationActivities
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_guiding_commemoration_negated_iff (f : GuidingCommemorationFacts) :
    art13GuidingCommemorationActivities.expected f = .negated ↔
      (f.guidesCitizensThroughVisitingFacilitiesCollectiveOathOnlineMemorialsEtc = .negated ∨
        f.remembersDeedsOfHeroesAndMartyrs = .negated ∨
        f.inheritsAndPromotesSpiritOfHeroesAndMartyrs = .negated) := by
  unfold art13GuidingCommemorationActivities
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_guiding_commemoration_edges :
    art13GuidingCommemorationActivities.expected ⟨.established, .established, .established⟩ = .established ∧
    art13GuidingCommemorationActivities.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art13GuidingCommemorationActivities.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13GuidingCommemorationActivities.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13GuidingCommemorationActivities.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13GuidingCommemorationActivities.reading.source.provision.article.base,
        art13GuidingCommemorationActivities.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.GuidingCommemorationActivities
