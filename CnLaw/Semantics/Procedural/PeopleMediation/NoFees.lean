import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第四条：调解民间纠纷不收取任何费用

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第四条：

人民调解委员会调解民间纠纷，不收取任何费用。

本模块核验第4条：人民调解委员会调解民间纠纷不收取任何费用的，第4条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.NoFees

open CnLaw CnLaw.Organization

@[legal_model] structure NoFeesFacts where
  /-- 人民调解委员会调解民间纠纷不收取任何费用。 -/
  committeeChargesNoFeesForMediatingCivilDisputes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4NoFees :
    LegalModel (NoFeesFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 4 "1"
       "人民调解委员会调解民间纠纷，不收取任何费用。"
     methods := [.literal]
     conclusion := "人民调解委员会调解民间纠纷不收取任何费用的，第4条要求成立；否则不成立。"
     scopeNote := "只核第4条：人民调解委员会调解民间纠纷及不收取任何费用的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解委员会调解民间纠纷是否不收取任何费用。"] },
   fun f => f.committeeChargesNoFeesForMediatingCivilDisputes⟩

theorem art4_no_fees_iff (f : NoFeesFacts) :
    art4NoFees.expected f = .established ↔
      f.committeeChargesNoFeesForMediatingCivilDisputes = .established := by
  unfold art4NoFees
  rfl

theorem art4_no_fees_negated_iff (f : NoFeesFacts) :
    art4NoFees.expected f = .negated ↔
      f.committeeChargesNoFeesForMediatingCivilDisputes = .negated := by
  unfold art4NoFees
  rfl

theorem art4_no_fees_edges :
    art4NoFees.expected ⟨.established⟩ = .established ∧
    art4NoFees.expected ⟨.negated⟩ = .negated ∧
    art4NoFees.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4NoFees.reading.source.provision.article.base,
        art4NoFees.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.NoFees
