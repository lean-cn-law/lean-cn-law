import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第七十二条：重整期间

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第七十二条：

自人民法院裁定债务人重整之日起至重整程序终止，为重整期间。

本模块核验第72条：自人民法院裁定债务人重整之日起至重整程序终止为重整期间 → 第72条要求成立。
重整裁定与程序终止的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Bankruptcy.ReorganizationPeriod

open CnLaw CnLaw.Organization

@[legal_model] structure ReorganizationPeriodFacts where
  /-- 自人民法院裁定债务人重整之日起至重整程序终止为重整期间。 -/
  reorganizationPeriodRunsFromRulingToTermination : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72ReorganizationPeriod :
    LegalModel (ReorganizationPeriodFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_020", "2007-06-01"⟩ 72 "1"
       "自人民法院裁定债务人重整之日起至重整程序终止，为重整期间。"
     methods := [.literal]
     conclusion := "自人民法院裁定债务人重整之日起至重整程序终止为重整期间的，第72条要求成立；否则不成立。"
     scopeNote := "只核第72条重整期间范围要件；重整裁定日与程序终止日的认定由外部事实或有权解释核定。"
     externalFacts := ["是否自人民法院裁定债务人重整之日起至重整程序终止为重整期间。"] },
   fun f => f.reorganizationPeriodRunsFromRulingToTermination⟩

theorem art72_reorganization_period_iff (f : ReorganizationPeriodFacts) :
    art72ReorganizationPeriod.expected f = .established ↔
      f.reorganizationPeriodRunsFromRulingToTermination = .established := by
  unfold art72ReorganizationPeriod
  rfl

theorem art72_reorganization_period_negated_iff (f : ReorganizationPeriodFacts) :
    art72ReorganizationPeriod.expected f = .negated ↔
      f.reorganizationPeriodRunsFromRulingToTermination = .negated := by
  unfold art72ReorganizationPeriod
  rfl

theorem art72_reorganization_period_edges :
    art72ReorganizationPeriod.expected ⟨.established⟩ = .established ∧
    art72ReorganizationPeriod.expected ⟨.negated⟩ = .negated ∧
    art72ReorganizationPeriod.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art72ReorganizationPeriod.reading.source.provision.article.base,
        art72ReorganizationPeriod.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(72, "1")] := rfl

end CnLaw.Semantics.Bankruptcy.ReorganizationPeriod
