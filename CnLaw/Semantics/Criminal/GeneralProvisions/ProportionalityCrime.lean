import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第五条：罪责刑相适应原则

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第五条：

刑罚的轻重，应当与犯罪分子所犯罪行和承担的刑事责任相适应。

本模块核验第5条的二要件：刑罚的轻重与犯罪分子所犯罪行相适应 ∧ 与犯罪分子所承担的刑事责任相适应 → 第5条罪责刑相适应的要求获得满足。
“所犯罪行”“所承担的刑事责任”的认定与宣告刑裁量，第61条量刑根据与具体罪名法定刑，不在本模型。

本模块不认定立法缺陷。“所犯罪行”“所承担的刑事责任”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProportionality

open CnLaw CnLaw.Organization

/-! ## 第5条：罪责刑相适应的二要件 -/

@[legal_model] structure ProportionalityFacts where
  /-- 刑罚的轻重与犯罪分子所犯罪行相适应。 -/
  punishmentMatchesCrimeCommitted : FactStatus
  /-- 刑罚的轻重与犯罪分子所承担的刑事责任相适应。 -/
  punishmentMatchesCriminalResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Proportionality :
    LegalModel (ProportionalityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 5 "1"
       "刑罚的轻重，应当与犯罪分子所犯罪行和承担的刑事责任相适应。"
     methods := [.literal]
     conclusion := "刑罚的轻重与犯罪分子所犯罪行相适应 ∧ 与犯罪分子所承担的刑事责任相适应的，第5条罪责刑相适应的要求获得满足；二要件之一不成立的不满足。"
     scopeNote := "只核第5条罪责刑相适应的二要件：“所犯罪行”“所承担的刑事责任”的认定与宣告刑裁量由外部事实或有权解释核定。"
     externalFacts := ["刑罚的轻重是否与犯罪分子所犯罪行相适应，是否与犯罪分子所承担的刑事责任相适应。"] },
   fun f =>
     f.punishmentMatchesCrimeCommitted.and
       f.punishmentMatchesCriminalResponsibility⟩

theorem art5_proportionality_iff (f : ProportionalityFacts) :
    art5Proportionality.expected f = .established ↔
      f.punishmentMatchesCrimeCommitted = .established ∧
        f.punishmentMatchesCriminalResponsibility = .established := by
  unfold art5Proportionality
  simp only [FactStatus.and_eq_established_iff]

theorem art5_proportionality_negated_iff (f : ProportionalityFacts) :
    art5Proportionality.expected f = .negated ↔
      f.punishmentMatchesCrimeCommitted = .negated ∨
        f.punishmentMatchesCriminalResponsibility = .negated := by
  unfold art5Proportionality
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_proportionality_edges :
    art5Proportionality.expected ⟨.established, .established⟩ = .established ∧
    art5Proportionality.expected ⟨.negated, .established⟩ = .negated ∧
    art5Proportionality.expected ⟨.established, .negated⟩ = .negated ∧
    art5Proportionality.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5Proportionality.reading.source.provision.article.base,
        art5Proportionality.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1")] := rfl

end CnLaw.Semantics.CriminalProportionality
