import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十四条：享有领事特权与豁免人员的义务

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十四条：

享有领事特权与豁免的人员：

（一）应当尊重中国的法律、法规；

（二）不得干涉中国的内政；

（三）不得将领馆馆舍和领馆成员的寓所充作与执行领事职务不相符合的用途。

本模块核验第24条三项义务：尊重中国法律法规 ∧ 不干涉中国内政 ∧ 不将馆舍寓所充作与执行领事职务不相符合用途 → 第24条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges

open CnLaw CnLaw.Organization

@[legal_model] structure DutiesFacts where
  /-- 第(一)项：尊重中国的法律、法规。 -/
  respectsPRCLawsAndRegulations : FactStatus
  /-- 第(二)项：不得干涉中国的内政。 -/
  doesNotInterfereInPRCInternalAffairs : FactStatus
  /-- 第(三)项：不得将领馆馆舍和领馆成员寓所充作与执行领事职务不相符合的用途。 -/
  doesNotUsePremisesOrResidencesForPurposeInconsistentWithConsularFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24Duties :
    LegalModel (DutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 24 "1"
       "享有领事特权与豁免的人员：\n（一）应当尊重中国的法律、法规；\n（二）不得干涉中国的内政；\n（三）不得将领馆馆舍和领馆成员的寓所充作与执行领事职务不相符合的用途。"
     methods := [.literal]
     conclusion := "尊重中国法律法规 ∧ 不干涉中国内政 ∧ 不将馆舍寓所充作与执行领事职务不相符合用途的，第24条要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第24条三项义务：尊重法律法规、不干涉内政及不充作不相符用途的认定由外部事实或有权解释核定。"
     externalFacts := ["是否尊重中国的法律、法规，是否干涉中国的内政，是否将领馆馆舍和领馆成员寓所充作与执行领事职务不相符合的用途。"] },
   fun f =>
     (f.respectsPRCLawsAndRegulations.and
        f.doesNotInterfereInPRCInternalAffairs).and
        f.doesNotUsePremisesOrResidencesForPurposeInconsistentWithConsularFunctions⟩

theorem art24_duties_iff (f : DutiesFacts) :
    art24Duties.expected f = .established ↔
      (f.respectsPRCLawsAndRegulations = .established ∧
        f.doesNotInterfereInPRCInternalAffairs = .established ∧
        f.doesNotUsePremisesOrResidencesForPurposeInconsistentWithConsularFunctions = .established) := by
  unfold art24Duties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_duties_negated_iff (f : DutiesFacts) :
    art24Duties.expected f = .negated ↔
      (f.respectsPRCLawsAndRegulations = .negated ∨
        f.doesNotInterfereInPRCInternalAffairs = .negated ∨
        f.doesNotUsePremisesOrResidencesForPurposeInconsistentWithConsularFunctions = .negated) := by
  unfold art24Duties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_duties_edges :
    art24Duties.expected ⟨.established, .established, .established⟩ = .established ∧
    art24Duties.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art24Duties.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art24Duties.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art24Duties.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24Duties.reading.source.provision.article.base,
        art24Duties.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.DutiesOfPersonsEnjoyingPrivileges
