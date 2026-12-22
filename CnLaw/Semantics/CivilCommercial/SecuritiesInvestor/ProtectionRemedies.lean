import CnLaw.Semantics.CivilCommercial.SecuritiesInvestorProtection.DisputeRemedies

/-!
# 《中华人民共和国证券法》第92条第3款的分程序委托
2019-12-28 修订公布，2020-03-01 施行。固定镜像 CnLawNational/N/CivilCommercial/S013/Part002.lean 第52行。
-/

namespace CnLaw.Semantics.SecuritiesInvestor.TrusteeMandates
open CnLaw CnLaw.Organization CnLaw.Semantics.SecuritiesInvestorProtection.DisputeRemedies

/-- 对同一持有人范围依次返回民事诉讼、清算程序的代表条件。 -/
@[legal_model] def representationByProcedure : LegalModel
    (FactStatus → FactStatus → Mandate → (Mandate → FactStatus) → (Mandate → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 92 "3"
       "债券发行人未能按期兑付债券本息的，债券受托管理人可以接受全部或者部分债券持有人的委托，以自己名义代表债券持有人提起、参加民事诉讼或者清算程序。"
     methods := [.literal]
     conclusion := "全部或部分持有人均可委托。受托管理人以自己名义代表委托人时，分别核对委托是否覆盖民事诉讼和清算程序。"
     scopeNote := "按授权内容区分程序，不要求分别出具委托书。授权范围有争议时待核，不判断受理及对未委托人的效力。"
     externalFacts := ["受托管理人身份、本息未按期兑付、对所查持有人范围已接受的委托在两种程序中的效力。"] },
   fun trustee defaulted group civil liquidation =>
     ((trusteeProceedings.expected trustee defaulted group civil).2,
      (trusteeProceedings.expected trustee defaulted group liquidation).2)⟩

theorem securities_trustee_by_procedure (s d : FactStatus) (g : Mandate)
    (civil liquidation : Mandate → FactStatus) :
    representationByProcedure.expected s d g civil liquidation =
      let status := fun (accepted : FactStatus) =>
        if s ≠ .established then FactStatus.undetermined
        else if d = .negated ∨ accepted = .negated then .negated
        else if d = .established ∧ accepted = .established then .established
        else .undetermined
      (status (civil g), status (liquidation g)) := by
  change ((trusteeProceedings.expected s d g civil).2,
    (trusteeProceedings.expected s d g liquidation).2) = _
  rw [securities_trustee_representation, securities_trustee_representation]

-- 只有部分持有人委托诉讼，清算授权被排除。
example : representationByProcedure.expected .established .established .someHolders
    (fun g => if g = .someHolders then .established else .negated) (fun _ => .negated) =
    (.established, .negated) := rfl

-- 清算委托已核，不能据此补足待核的诉讼授权。
example : representationByProcedure.expected .established .established .someHolders
    (fun _ => .undetermined) (fun _ => .established) = (.undetermined, .established) := rfl

example : representationByProcedure.expected .undetermined .negated .allHolders
    (fun _ => .negated) (fun _ => .established) = (.undetermined, .undetermined) := rfl

example : (representationByProcedure.reading.source.provision.article,
    representationByProcedure.reading.source.provision.paragraph) = (92, "3") := rfl

end CnLaw.Semantics.SecuritiesInvestor.TrusteeMandates
