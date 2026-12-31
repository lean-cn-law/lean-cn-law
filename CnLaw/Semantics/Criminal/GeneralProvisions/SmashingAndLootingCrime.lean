import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十九条：聚众“打砸抢”的定罪处罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百八十九条：

聚众“打砸抢”，致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。毁坏或者抢走公私财物的，除判令退赔外，对首要分子，依照本法第二百六十三条的规定定罪处罚。

本模块核验第289条的两项规则：
第一句：聚众“打砸抢” ∧ 致人伤残、死亡的，依照第234条、第232条的规定定罪处罚；
第二句：聚众“打砸抢” ∧ 毁坏或者抢走公私财物 ∧ 首要分子的，除判令退赔外，依照第263条的规定定罪处罚。
第234条、第232条、第263条的构成要件与量刑，“聚众‘打砸抢’”“致人伤残、死亡”“毁坏或者抢走公私财物”“首要分子”的认定，不在本模型。

本模块不认定立法缺陷。“聚众‘打砸抢’”“致人伤残、死亡”“毁坏或者抢走公私财物”“首要分子”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSmashingAndLooting

open CnLaw CnLaw.Organization

/-! ## 一、第289条第一句：聚众“打砸抢”致人伤残、死亡 -/

@[legal_model] structure SmashingAndLootingInjuryFacts where
  /-- 聚众“打砸抢”。 -/
  gathersCrowdForSmashingAndLooting : FactStatus
  /-- 致人伤残、死亡。 -/
  causesDisabilityOrDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art289InjuryReferral :
    LegalModel (SmashingAndLootingInjuryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 289 "1"
       "聚众“打砸抢”，致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "聚众“打砸抢” ∧ 致人伤残、死亡的，第289条依照第234条、第232条的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第289条第一句的构成要件（依照第234条、第232条定罪处罚）：“聚众‘打砸抢’”“致人伤残、死亡”的认定由外部事实或有权解释核定；第234条、第232条的构成要件与量刑不在本模型。"
     externalFacts := ["是否聚众“打砸抢”，是否致人伤残、死亡。"] },
   fun f => f.gathersCrowdForSmashingAndLooting.and f.causesDisabilityOrDeath⟩

theorem art289_injury_referral_iff (f : SmashingAndLootingInjuryFacts) :
    art289InjuryReferral.expected f = .established ↔
      f.gathersCrowdForSmashingAndLooting = .established ∧
        f.causesDisabilityOrDeath = .established := by
  unfold art289InjuryReferral
  simp only [FactStatus.and_eq_established_iff]

theorem art289_injury_referral_negated_iff (f : SmashingAndLootingInjuryFacts) :
    art289InjuryReferral.expected f = .negated ↔
      f.gathersCrowdForSmashingAndLooting = .negated ∨
        f.causesDisabilityOrDeath = .negated := by
  unfold art289InjuryReferral
  simp only [FactStatus.and_eq_negated_iff]

theorem art289_injury_referral_edges :
    art289InjuryReferral.expected ⟨.established, .established⟩ = .established ∧
    art289InjuryReferral.expected ⟨.negated, .established⟩ = .negated ∧
    art289InjuryReferral.expected ⟨.established, .negated⟩ = .negated ∧
    art289InjuryReferral.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第289条第二句：聚众“打砸抢”毁坏或者抢走公私财物 -/

@[legal_model] structure SmashingAndLootingPropertyFacts where
  /-- 聚众“打砸抢”。 -/
  gathersCrowdForSmashingAndLooting : FactStatus
  /-- 毁坏或者抢走公私财物。 -/
  destroysOrSeizesPublicOrPrivateProperty : FactStatus
  /-- 首要分子。 -/
  isRingleader : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art289PropertyReferral :
    LegalModel (SmashingAndLootingPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 289 "1"
       "毁坏或者抢走公私财物的，除判令退赔外，对首要分子，依照本法第二百六十三条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "聚众“打砸抢” ∧ 毁坏或者抢走公私财物 ∧ 首要分子的，第289条除判令退赔外，依照第263条的规定定罪处罚的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第289条第二句的构成要件（除判令退赔外，对首要分子依照第263条定罪处罚）：“毁坏或者抢走公私财物”“首要分子”的认定由外部事实或有权解释核定；第263条的构成要件与量刑不在本模型。"
     externalFacts := ["是否聚众“打砸抢”，是否毁坏或者抢走公私财物，是否首要分子。"] },
   fun f =>
     (f.gathersCrowdForSmashingAndLooting.and
        f.destroysOrSeizesPublicOrPrivateProperty).and
       f.isRingleader⟩

theorem art289_property_referral_iff (f : SmashingAndLootingPropertyFacts) :
    art289PropertyReferral.expected f = .established ↔
      (f.gathersCrowdForSmashingAndLooting = .established ∧
        f.destroysOrSeizesPublicOrPrivateProperty = .established ∧
        f.isRingleader = .established) := by
  unfold art289PropertyReferral
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art289_property_referral_negated_iff (f : SmashingAndLootingPropertyFacts) :
    art289PropertyReferral.expected f = .negated ↔
      (f.gathersCrowdForSmashingAndLooting = .negated ∨
        f.destroysOrSeizesPublicOrPrivateProperty = .negated ∨
        f.isRingleader = .negated) := by
  unfold art289PropertyReferral
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art289_property_referral_edges :
    art289PropertyReferral.expected ⟨.established, .established, .established⟩ = .established ∧
    art289PropertyReferral.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art289PropertyReferral.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art289PropertyReferral.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art289PropertyReferral.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art289PropertyReferral.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art289InjuryReferral.reading.source.provision.article.base,
        art289InjuryReferral.reading.source.provision.paragraph),
      (art289PropertyReferral.reading.source.provision.article.base,
        art289PropertyReferral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(289, "1"), (289, "1")] := rfl

end CnLaw.Semantics.CriminalSmashingAndLooting
