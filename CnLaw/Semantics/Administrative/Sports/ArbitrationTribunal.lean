import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第九十四条：体育仲裁庭制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第九十四条：

体育仲裁委员会裁决体育纠纷实行仲裁庭制。仲裁庭组成人数应当是单数，具体组成办法由体育仲裁规则规定。

本模块核验第94条：体育仲裁委员会裁决体育纠纷实行仲裁庭制 ∧ 仲裁庭组成人数为单数 ∧ 具体组成办法由体育仲裁规则规定 → 第94条要求成立。
仲裁庭组成与人数要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal

open CnLaw CnLaw.Organization

@[legal_model] structure ArbitrationTribunalFacts where
  /-- 体育仲裁委员会裁决体育纠纷实行仲裁庭制。 -/
  adjudicatesThroughArbitralTribunalSystem : FactStatus
  /-- 仲裁庭组成人数应当是单数。 -/
  tribunalCompositionNumberIsOdd : FactStatus
  /-- 具体组成办法由体育仲裁规则规定。 -/
  specificCompositionMethodPrescribedByRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94ArbitrationTribunal :
    LegalModel (ArbitrationTribunalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 94 "1"
       "体育仲裁委员会裁决体育纠纷实行仲裁庭制。仲裁庭组成人数应当是单数，具体组成办法由体育仲裁规则规定。"
     methods := [.literal]
     conclusion := "实行仲裁庭制 ∧ 仲裁庭组成人数为单数 ∧ 具体组成办法由体育仲裁规则规定的，第94条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第94条三要件：仲裁庭制、人数单数与组成办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行仲裁庭制，仲裁庭组成人数是否为单数，具体组成办法是否由体育仲裁规则规定。"] },
   fun f =>
     (f.adjudicatesThroughArbitralTribunalSystem.and
        f.tribunalCompositionNumberIsOdd).and
        f.specificCompositionMethodPrescribedByRules⟩

theorem art94_arbitration_tribunal_iff (f : ArbitrationTribunalFacts) :
    art94ArbitrationTribunal.expected f = .established ↔
      (f.adjudicatesThroughArbitralTribunalSystem = .established ∧
        f.tribunalCompositionNumberIsOdd = .established ∧
        f.specificCompositionMethodPrescribedByRules = .established) := by
  unfold art94ArbitrationTribunal
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art94_arbitration_tribunal_negated_iff (f : ArbitrationTribunalFacts) :
    art94ArbitrationTribunal.expected f = .negated ↔
      (f.adjudicatesThroughArbitralTribunalSystem = .negated ∨
        f.tribunalCompositionNumberIsOdd = .negated ∨
        f.specificCompositionMethodPrescribedByRules = .negated) := by
  unfold art94ArbitrationTribunal
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art94_arbitration_tribunal_edges :
    art94ArbitrationTribunal.expected ⟨.established, .established, .established⟩ = .established ∧
    art94ArbitrationTribunal.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art94ArbitrationTribunal.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art94ArbitrationTribunal.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art94ArbitrationTribunal.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art94ArbitrationTribunal.reading.source.provision.article.base,
        art94ArbitrationTribunal.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(94, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ArbitrationTribunal
