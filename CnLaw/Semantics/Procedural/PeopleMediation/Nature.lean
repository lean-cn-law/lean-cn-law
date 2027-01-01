import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第七条：人民调解委员会的群众性组织性质

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第七条：

人民调解委员会是依法设立的调解民间纠纷的群众性组织。

本模块核验第7条：依法设立 ∧ 调解民间纠纷 ∧ 群众性组织 → 人民调解委员会性质要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.Nature

open CnLaw CnLaw.Organization

@[legal_model] structure NatureFacts where
  /-- 依法设立。 -/
  establishedInAccordanceWithLaw : FactStatus
  /-- 调解民间纠纷。 -/
  mediatesCivilDisputes : FactStatus
  /-- 群众性组织。 -/
  isMassOrganization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Nature :
    LegalModel (NatureFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 7 "1"
       "人民调解委员会是依法设立的调解民间纠纷的群众性组织。"
     methods := [.literal]
     conclusion := "人民调解委员会依法设立 ∧ 调解民间纠纷 ∧ 群众性组织的，第7条性质要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第7条三要件：依法设立、调解民间纠纷及群众性组织的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解委员会是否依法设立，是否调解民间纠纷，是否群众性组织。"] },
   fun f =>
     (f.establishedInAccordanceWithLaw.and f.mediatesCivilDisputes).and
        f.isMassOrganization⟩

theorem art7_nature_iff (f : NatureFacts) :
    art7Nature.expected f = .established ↔
      (f.establishedInAccordanceWithLaw = .established ∧
        f.mediatesCivilDisputes = .established ∧
        f.isMassOrganization = .established) := by
  unfold art7Nature
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_nature_negated_iff (f : NatureFacts) :
    art7Nature.expected f = .negated ↔
      (f.establishedInAccordanceWithLaw = .negated ∨
        f.mediatesCivilDisputes = .negated ∨
        f.isMassOrganization = .negated) := by
  unfold art7Nature
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_nature_edges :
    art7Nature.expected ⟨.established, .established, .established⟩ = .established ∧
    art7Nature.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art7Nature.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7Nature.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7Nature.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7Nature.reading.source.provision.article.base,
        art7Nature.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.Nature
