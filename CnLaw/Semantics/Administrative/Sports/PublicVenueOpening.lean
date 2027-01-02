import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八十四条：公共体育场地设施开放办法、优惠与补助

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八十四条：

公共体育场地设施管理单位应当公开向社会开放的办法，并对未成年人、老年人、残疾人等实行优惠。

免费和低收费开放的体育场地设施，按照有关规定享受补助。

本模块核验第84条：公共体育场地设施管理单位公开向社会开放的办法 ∧ 对未成年人、老年人、残疾人等实行优惠 ∧ 免费和低收费开放的体育场地设施按照有关规定享受补助 → 第84条要求成立。
开放办法、优惠与补助的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.PublicVenueOpening

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 84, "1"⟩
  quotation := "公共体育场地设施管理单位应当公开向社会开放的办法，并对未成年人、老年人、残疾人等实行优惠。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 84, "2"⟩
  quotation := "免费和低收费开放的体育场地设施，按照有关规定享受补助。"

@[legal_model] structure PublicVenueOpeningFacts where
  /-- 公共体育场地设施管理单位公开向社会开放的办法。 -/
  disclosesMeasuresForOpeningToSociety : FactStatus
  /-- 对未成年人、老年人、残疾人等实行优惠。 -/
  providesPreferentialTreatmentForSpecificGroups : FactStatus
  /-- 免费和低收费开放的体育场地设施按照有关规定享受补助。 -/
  freeAndLowFeeVenuesEnjoySubsidiesPerProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84PublicVenueOpening :
    LegalModel (PublicVenueOpeningFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定免费和低收费开放的体育场地设施按照有关规定享受补助。"⟩]
     conclusion := "公开向社会开放的办法 ∧ 对未成年人、老年人、残疾人等实行优惠 ∧ 免费和低收费开放设施按有关规定享受补助的，第84条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第84条三要件：开放办法公开、优惠对象与补助的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否公开向社会开放的办法，是否对未成年人、老年人、残疾人等实行优惠，是否免费和低收费开放设施按照有关规定享受补助。"] },
   fun f =>
     (f.disclosesMeasuresForOpeningToSociety.and
        f.providesPreferentialTreatmentForSpecificGroups).and
        f.freeAndLowFeeVenuesEnjoySubsidiesPerProvisions⟩

theorem art84_public_venue_opening_iff (f : PublicVenueOpeningFacts) :
    art84PublicVenueOpening.expected f = .established ↔
      (f.disclosesMeasuresForOpeningToSociety = .established ∧
        f.providesPreferentialTreatmentForSpecificGroups = .established ∧
        f.freeAndLowFeeVenuesEnjoySubsidiesPerProvisions = .established) := by
  unfold art84PublicVenueOpening
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art84_public_venue_opening_negated_iff (f : PublicVenueOpeningFacts) :
    art84PublicVenueOpening.expected f = .negated ↔
      (f.disclosesMeasuresForOpeningToSociety = .negated ∨
        f.providesPreferentialTreatmentForSpecificGroups = .negated ∨
        f.freeAndLowFeeVenuesEnjoySubsidiesPerProvisions = .negated) := by
  unfold art84PublicVenueOpening
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art84_public_venue_opening_edges :
    art84PublicVenueOpening.expected ⟨.established, .established, .established⟩ = .established ∧
    art84PublicVenueOpening.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art84PublicVenueOpening.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art84PublicVenueOpening.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art84PublicVenueOpening.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art84_supporting_provision :
    paragraph2Text.provision.article.base = 84 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art84PublicVenueOpening.reading.source.provision.article.base,
        art84PublicVenueOpening.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(84, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.PublicVenueOpening
