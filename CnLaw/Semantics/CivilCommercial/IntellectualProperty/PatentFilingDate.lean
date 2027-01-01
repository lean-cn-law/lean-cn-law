import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第二十八条：申请日的确定

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第二十八条：

国务院专利行政部门收到专利申请文件之日为申请日。如果申请文件是邮寄的，以寄出的邮戳日为申请日。

本模块核验第28条两项申请日确定规则：一般以国务院专利行政部门收到申请文件之日为申请日；邮寄的以寄出的邮戳日为申请日。
本模块不认定立法缺陷；收到日期、邮寄及邮戳日期的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate

open CnLaw CnLaw.Organization

@[legal_model] structure Art28Facts where
  /-- 以国务院专利行政部门收到专利申请文件之日为申请日。 -/
  filingDateIsDateOfReceiptByStateCouncilPatentAdministrationDepartment : FactStatus
  /-- 申请文件邮寄的，以寄出的邮戳日为申请日。 -/
  mailedApplicationFilingDateIsPostmarkDateOfDispatch : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28 :
    LegalModel (Art28Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 28 "1"
       "国务院专利行政部门收到专利申请文件之日为申请日。如果申请文件是邮寄的，以寄出的邮戳日为申请日。"
     methods := [.literal]
     conclusion := "收到申请文件之日为申请日 ∧ 邮寄以寄出邮戳日为申请日 两项均确定的，第28条申请日规则要求成立。"
     scopeNote := "只核第28条申请日确定规则：收到日、是否邮寄、寄出邮戳日及邮戳不清时的处理由外部事实或有权解释核定。"
     externalFacts := ["是否以国务院专利行政部门收到专利申请文件之日为申请日", "申请文件邮寄时是否以寄出的邮戳日为申请日"] },
   fun f =>
     f.filingDateIsDateOfReceiptByStateCouncilPatentAdministrationDepartment.and
       f.mailedApplicationFilingDateIsPostmarkDateOfDispatch⟩

theorem art28_iff (f : Art28Facts) :
    art28.expected f = .established ↔
      (f.filingDateIsDateOfReceiptByStateCouncilPatentAdministrationDepartment = .established ∧
        f.mailedApplicationFilingDateIsPostmarkDateOfDispatch = .established) := by
  unfold art28
  simp only [FactStatus.and_eq_established_iff]

theorem art28_negated_iff (f : Art28Facts) :
    art28.expected f = .negated ↔
      (f.filingDateIsDateOfReceiptByStateCouncilPatentAdministrationDepartment = .negated ∨
        f.mailedApplicationFilingDateIsPostmarkDateOfDispatch = .negated) := by
  unfold art28
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_edges :
    art28.expected ⟨.established, .established⟩ = .established ∧
    art28.expected ⟨.negated, .established⟩ = .negated ∧
    art28.expected ⟨.established, .negated⟩ = .negated ∧
    art28.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art28.reading.source.provision.article.base,
      art28.reading.source.provision.paragraph) = (28, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFilingDate
