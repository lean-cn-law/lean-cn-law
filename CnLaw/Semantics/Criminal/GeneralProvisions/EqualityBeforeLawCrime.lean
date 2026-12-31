import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四条：适用法律一律平等

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第四条：

对任何人犯罪，在适用法律上一律平等。不允许任何人有超越法律的特权。

本模块核验第4条的两项规则：
第一款：对任何人犯罪的，在适用法律上一律平等（不因身份而差别适用）；
第二款：不允许任何人有超越法律的特权（无有任何超越法律的特权，本款要求成立；有超越法律特权的，违反本款）。
“对任何人犯罪”“适用法律上一律平等”“超越法律的特权”的认定，第3条、第5条与具体罪名的构成要件，不在本模型。

本模块不认定立法缺陷。“对任何人犯罪”“适用法律上一律平等”“超越法律的特权”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEqualityBeforeLaw

open CnLaw CnLaw.Organization

/-! ## 一、第4条第一款：对任何人犯罪，在适用法律上一律平等 -/

@[legal_model] structure EqualApplicationFacts where
  /-- 对任何人犯罪。 -/
  personCommitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4EqualApplication :
    LegalModel (EqualApplicationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 4 "1"
       "对任何人犯罪，在适用法律上一律平等。"
     methods := [.literal]
     conclusion := "对任何人犯罪的，第4条第一款在适用法律上一律平等的适用对象成立（不因身份而差别适用）；否则不适用。"
     scopeNote := "只核第4条第一款“对任何人犯罪，在适用法律上一律平等”的适用对象；平等适用的具体体现由外部事实或有权解释核定。"
     externalFacts := ["是否对任何人犯罪。"] },
   fun f => f.personCommitsCrime⟩

theorem art4_equal_application_iff (f : EqualApplicationFacts) :
    art4EqualApplication.expected f = .established ↔
      f.personCommitsCrime = .established := by
  unfold art4EqualApplication
  rfl

theorem art4_equal_application_negated_iff (f : EqualApplicationFacts) :
    art4EqualApplication.expected f = .negated ↔
      f.personCommitsCrime = .negated := by
  unfold art4EqualApplication
  rfl

theorem art4_equal_application_edges :
    art4EqualApplication.expected ⟨.established⟩ = .established ∧
    art4EqualApplication.expected ⟨.negated⟩ = .negated ∧
    art4EqualApplication.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第4条第二款：不允许任何人有超越法律的特权 -/

@[legal_model] structure PrivilegeBeyondLawFacts where
  /-- 有超越法律的特权。 -/
  hasPrivilegeBeyondLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4NoPrivilegeBeyondLaw :
    LegalModel (PrivilegeBeyondLawFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 4 "1"
       "不允许任何人有超越法律的特权。"
     methods := [.literal]
     conclusion := "不享有超越法律的特权的（“有超越法律的特权”之否定），第4条第二款要求成立；享有超越法律特权的，违反本款。"
     scopeNote := "只核第4条第二款“不允许任何人有超越法律的特权”的否定式刻画：“超越法律的特权”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有人有超越法律的特权。"] },
   fun f => f.hasPrivilegeBeyondLaw.not⟩

theorem art4_no_privilege_beyond_law_iff (f : PrivilegeBeyondLawFacts) :
    art4NoPrivilegeBeyondLaw.expected f = .established ↔
      f.hasPrivilegeBeyondLaw = .negated := by
  unfold art4NoPrivilegeBeyondLaw
  simp only [FactStatus.not_eq_established_iff]

theorem art4_no_privilege_beyond_law_negated_iff (f : PrivilegeBeyondLawFacts) :
    art4NoPrivilegeBeyondLaw.expected f = .negated ↔
      f.hasPrivilegeBeyondLaw = .established := by
  unfold art4NoPrivilegeBeyondLaw
  simp only [FactStatus.not_eq_negated_iff]

theorem art4_no_privilege_beyond_law_edges :
    art4NoPrivilegeBeyondLaw.expected ⟨.negated⟩ = .established ∧
    art4NoPrivilegeBeyondLaw.expected ⟨.established⟩ = .negated ∧
    art4NoPrivilegeBeyondLaw.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4EqualApplication.reading.source.provision.article.base,
        art4EqualApplication.reading.source.provision.paragraph),
      (art4NoPrivilegeBeyondLaw.reading.source.provision.article.base,
        art4NoPrivilegeBeyondLaw.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(4, "1"), (4, "1")] := rfl

end CnLaw.Semantics.CriminalEqualityBeforeLaw
