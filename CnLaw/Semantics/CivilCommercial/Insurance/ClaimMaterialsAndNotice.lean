import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十二条：索赔证明资料的提供与补正通知

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十二条：

保险事故发生后，按照保险合同请求保险人赔偿或者给付保险金时，投保人、被保险人或者受益人应当向保险人提供其所能提供的与确认保险事故的性质、原因、损失程度等有关的证明和资料。

保险人按照合同的约定，认为有关的证明和资料不完整的，应当及时一次性通知投保人、被保险人或者受益人补充提供。

本模块分款核验第22条：
- 第1款：保险事故发生 ∧ 按照保险合同请求赔偿或者给付保险金 ∧ 提供其所能提供的有关证明和资料 → 第1款要求成立。
- 第2款：保险人按照合同约定认为证明和资料不完整 ∧ 及时一次性通知补充提供 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 22, "1"⟩
  quotation := "保险事故发生后，按照保险合同请求保险人赔偿或者给付保险金时，投保人、被保险人或者受益人应当向保险人提供其所能提供的与确认保险事故的性质、原因、损失程度等有关的证明和资料。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 22, "2"⟩
  quotation := "保险人按照合同的约定，认为有关的证明和资料不完整的，应当及时一次性通知投保人、被保险人或者受益人补充提供。"

@[legal_model] structure ClaimMaterialsFacts where
  /-- 保险事故发生。 -/
  insuranceAccidentOccurred : FactStatus
  /-- 按照保险合同请求保险人赔偿或者给付保险金。 -/
  requestsIndemnityOrBenefitPerContract : FactStatus
  /-- 提供其所能提供的与确认保险事故的性质、原因、损失程度等有关的证明和资料。 -/
  providesAvailableRelevantEvidenceAndMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22ClaimMaterials :
    LegalModel (ClaimMaterialsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "保险事故发生 ∧ 按照保险合同请求保险人赔偿或者给付保险金 ∧ 提供其所能提供的有关证明和资料的，第22条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第22条第1款三要件：保险事故、请求与所提供证明资料的认定由外部事实或有权解释核定。"
     externalFacts := ["是否发生保险事故，是否按照保险合同请求赔偿或者给付保险金，是否提供其所能提供的与确认事故性质、原因、损失程度等有关的证明和资料。"] },
   fun f =>
     (f.insuranceAccidentOccurred.and f.requestsIndemnityOrBenefitPerContract).and
       f.providesAvailableRelevantEvidenceAndMaterials⟩

theorem art22_claim_materials_iff (f : ClaimMaterialsFacts) :
    art22ClaimMaterials.expected f = .established ↔
      (f.insuranceAccidentOccurred = .established ∧
        f.requestsIndemnityOrBenefitPerContract = .established ∧
        f.providesAvailableRelevantEvidenceAndMaterials = .established) := by
  unfold art22ClaimMaterials
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_claim_materials_negated_iff (f : ClaimMaterialsFacts) :
    art22ClaimMaterials.expected f = .negated ↔
      (f.insuranceAccidentOccurred = .negated ∨
        f.requestsIndemnityOrBenefitPerContract = .negated ∨
        f.providesAvailableRelevantEvidenceAndMaterials = .negated) := by
  unfold art22ClaimMaterials
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_claim_materials_edges :
    art22ClaimMaterials.expected ⟨.established, .established, .established⟩ = .established ∧
    art22ClaimMaterials.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art22ClaimMaterials.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art22ClaimMaterials.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22ClaimMaterials.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SupplementNoticeFacts where
  /-- 保险人按照合同的约定，认为有关的证明和资料不完整。 -/
  insurerDeemsMaterialsIncompletePerContract : FactStatus
  /-- 及时一次性通知投保人、被保险人或者受益人补充提供。 -/
  promptOneTimeSupplementNotice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22SupplementNotice :
    LegalModel (SupplementNoticeFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "保险人按照合同约定认为证明和资料不完整 ∧ 及时一次性通知补充提供的，第22条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第22条第2款两要件：资料不完整之认为及及时一次性通知的认定由外部事实或有权解释核定。"
     externalFacts := ["保险人是否按照合同约定认为有关证明和资料不完整，是否及时一次性通知补充提供。"] },
   fun f =>
     f.insurerDeemsMaterialsIncompletePerContract.and f.promptOneTimeSupplementNotice⟩

theorem art22_supplement_notice_iff (f : SupplementNoticeFacts) :
    art22SupplementNotice.expected f = .established ↔
      (f.insurerDeemsMaterialsIncompletePerContract = .established ∧
        f.promptOneTimeSupplementNotice = .established) := by
  unfold art22SupplementNotice
  simp only [FactStatus.and_eq_established_iff]

theorem art22_supplement_notice_negated_iff (f : SupplementNoticeFacts) :
    art22SupplementNotice.expected f = .negated ↔
      (f.insurerDeemsMaterialsIncompletePerContract = .negated ∨
        f.promptOneTimeSupplementNotice = .negated) := by
  unfold art22SupplementNotice
  simp only [FactStatus.and_eq_negated_iff]

theorem art22_supplement_notice_edges :
    art22SupplementNotice.expected ⟨.established, .established⟩ = .established ∧
    art22SupplementNotice.expected ⟨.negated, .established⟩ = .negated ∧
    art22SupplementNotice.expected ⟨.established, .negated⟩ = .negated ∧
    art22SupplementNotice.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22ClaimMaterials.reading.source.provision.article.base,
        art22ClaimMaterials.reading.source.provision.paragraph),
     (art22SupplementNotice.reading.source.provision.article.base,
        art22SupplementNotice.reading.source.provision.paragraph)] =
      [(22, "1"), (22, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice
