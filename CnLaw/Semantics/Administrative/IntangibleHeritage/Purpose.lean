import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第一条：立法目的

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第一条：

为了继承和弘扬中华民族优秀传统文化，促进社会主义精神文明建设，加强非物质文化遗产保护、保存工作，制定本法。

本模块核验第1条：继承和弘扬中华民族优秀传统文化 ∧ 促进社会主义精神文明建设 ∧ 加强非物质文化遗产保护、保存工作 → 第1条要求成立。
上述目的的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 继承和弘扬中华民族优秀传统文化。 -/
  inheritsAndCarriesForwardFineTraditionalCulture : FactStatus
  /-- 促进社会主义精神文明建设。 -/
  promotesSocialistSpiritualCivilization : FactStatus
  /-- 加强非物质文化遗产保护、保存工作。 -/
  strengthensProtectionAndPreservation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 1 "1"
       "为了继承和弘扬中华民族优秀传统文化，促进社会主义精神文明建设，加强非物质文化遗产保护、保存工作，制定本法。"
     methods := [.literal]
     conclusion := "继承和弘扬中华民族优秀传统文化 ∧ 促进社会主义精神文明建设 ∧ 加强非物质文化遗产保护、保存工作的，第1条要求成立；三项目的之一不成立的不成立。"
     scopeNote := "只核第1条三项目的：传统文化继承弘扬、精神文明建设及非遗保护保存的认定由外部事实或有权解释核定。"
     externalFacts := ["是否继承和弘扬中华民族优秀传统文化，是否促进社会主义精神文明建设，是否加强非物质文化遗产保护、保存工作。"] },
   fun f =>
     (f.inheritsAndCarriesForwardFineTraditionalCulture.and
        f.promotesSocialistSpiritualCivilization).and
        f.strengthensProtectionAndPreservation⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.inheritsAndCarriesForwardFineTraditionalCulture = .established ∧
        f.promotesSocialistSpiritualCivilization = .established ∧
        f.strengthensProtectionAndPreservation = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.inheritsAndCarriesForwardFineTraditionalCulture = .negated ∨
        f.promotesSocialistSpiritualCivilization = .negated ∨
        f.strengthensProtectionAndPreservation = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.Purpose
