import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第十七条：施行日期

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第十七条：

本法自公布之日起施行。

本模块核验第17条：本法自公布之日起施行的，第17条要求成立。
公布日期与施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure TerritorialSeaCommencementFacts where
  /-- 本法自公布之日起施行。 -/
  lawTakesEffectFromDateOfPromulgation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17TerritorialSeaCommencement :
    LegalModel (TerritorialSeaCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 17 "1"
       "本法自公布之日起施行。"
     methods := [.literal]
     conclusion := "本法自公布之日起施行的，第17条要求成立；否则不成立。"
     scopeNote := "只核第17条施行日期要件；公布日期与施行日期认定由外部事实或有权解释核定。"
     externalFacts := ["本法是否自公布之日起施行。"] },
   fun f => f.lawTakesEffectFromDateOfPromulgation⟩

theorem art17_territorial_sea_commencement_iff (f : TerritorialSeaCommencementFacts) :
    art17TerritorialSeaCommencement.expected f = .established ↔
      f.lawTakesEffectFromDateOfPromulgation = .established := by
  unfold art17TerritorialSeaCommencement
  rfl

theorem art17_territorial_sea_commencement_negated_iff (f : TerritorialSeaCommencementFacts) :
    art17TerritorialSeaCommencement.expected f = .negated ↔
      f.lawTakesEffectFromDateOfPromulgation = .negated := by
  unfold art17TerritorialSeaCommencement
  rfl

theorem art17_territorial_sea_commencement_edges :
    art17TerritorialSeaCommencement.expected ⟨.established⟩ = .established ∧
    art17TerritorialSeaCommencement.expected ⟨.negated⟩ = .negated ∧
    art17TerritorialSeaCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17TerritorialSeaCommencement.reading.source.provision.article.base,
        art17TerritorialSeaCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement
