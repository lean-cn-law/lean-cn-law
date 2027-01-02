import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第一条：立法目的

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第一条：

为了加强计量监督管理，保障国家计量单位制的统一和量值的准确可靠，有利于生产、贸易和科学技术的发展，适应社会主义现代化建设的需要，维护国家、人民的利益，制定本法。

本模块核验第1条：加强计量监督管理 ∧ 保障国家计量单位制的统一和量值的准确可靠 ∧ 有利于生产贸易科学技术发展 ∧ 适应社会主义现代化建设需要 ∧ 维护国家和人民利益 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.MetrologyPurpose

open CnLaw CnLaw.Organization

@[legal_model] structure MetrologyPurposeFacts where
  /-- 加强计量监督管理。 -/
  strengthensMetrologySupervisionAndManagement : FactStatus
  /-- 保障国家计量单位制的统一和量值的准确可靠。 -/
  safeguardsUnificationOfUnitsAndAccuracyOfValues : FactStatus
  /-- 有利于生产、贸易和科学技术的发展。 -/
  benefitsProductionTradeAndScienceTechnology : FactStatus
  /-- 适应社会主义现代化建设的需要。 -/
  meetsSocialistModernizationNeeds : FactStatus
  /-- 维护国家、人民的利益。 -/
  protectsStateAndPeoplesInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1MetrologyPurpose :
    LegalModel (MetrologyPurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 1 "1"
       "为了加强计量监督管理，保障国家计量单位制的统一和量值的准确可靠，有利于生产、贸易和科学技术的发展，适应社会主义现代化建设的需要，维护国家、人民的利益，制定本法。"
     methods := [.literal]
     conclusion := "加强计量监督管理 ∧ 保障国家计量单位制统一和量值准确可靠 ∧ 有利于生产贸易科学技术发展 ∧ 适应社会主义现代化建设需要 ∧ 维护国家和人民利益的，第1条立法目的成立；五要件之一不成立的不成立。"
     scopeNote := "只核第1条五项目的；各项内涵的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强计量监督管理，是否保障国家计量单位制的统一和量值的准确可靠，是否有利于生产、贸易和科学技术的发展，是否适应社会主义现代化建设的需要，是否维护国家、人民的利益。"] },
   fun f =>
     ((((f.strengthensMetrologySupervisionAndManagement.and
        f.safeguardsUnificationOfUnitsAndAccuracyOfValues).and
        f.benefitsProductionTradeAndScienceTechnology).and
        f.meetsSocialistModernizationNeeds).and
        f.protectsStateAndPeoplesInterests)⟩

theorem art1_metrology_purpose_iff (f : MetrologyPurposeFacts) :
    art1MetrologyPurpose.expected f = .established ↔
      (f.strengthensMetrologySupervisionAndManagement = .established ∧
        f.safeguardsUnificationOfUnitsAndAccuracyOfValues = .established ∧
        f.benefitsProductionTradeAndScienceTechnology = .established ∧
        f.meetsSocialistModernizationNeeds = .established ∧
        f.protectsStateAndPeoplesInterests = .established) := by
  unfold art1MetrologyPurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_metrology_purpose_negated_iff (f : MetrologyPurposeFacts) :
    art1MetrologyPurpose.expected f = .negated ↔
      (f.strengthensMetrologySupervisionAndManagement = .negated ∨
        f.safeguardsUnificationOfUnitsAndAccuracyOfValues = .negated ∨
        f.benefitsProductionTradeAndScienceTechnology = .negated ∨
        f.meetsSocialistModernizationNeeds = .negated ∨
        f.protectsStateAndPeoplesInterests = .negated) := by
  unfold art1MetrologyPurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_metrology_purpose_edges :
    art1MetrologyPurpose.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1MetrologyPurpose.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1MetrologyPurpose.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1MetrologyPurpose.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1MetrologyPurpose.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1MetrologyPurpose.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1MetrologyPurpose.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1MetrologyPurpose.reading.source.provision.article.base,
        art1MetrologyPurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.MetrologyPurpose
