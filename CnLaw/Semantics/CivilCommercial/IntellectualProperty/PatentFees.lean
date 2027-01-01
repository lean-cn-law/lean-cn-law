import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第八十一条：申请专利及办理其他手续的缴费义务

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第八十一条：

向国务院专利行政部门申请专利和办理其他手续，应当按照规定缴纳费用。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第81条：向国务院专利行政部门申请专利和办理其他手续的，应当按照规定缴纳费用。
本模块不认定立法缺陷；申请、办理手续及规定费用数额，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees

open CnLaw CnLaw.Organization

@[legal_model] structure Art81Facts where
  /-- 向国务院专利行政部门申请专利和办理其他手续。 -/
  appliesForPatentOrHandlesOtherFormalities : FactStatus
  /-- 按照规定缴纳费用。 -/
  paysFeesAccordingToRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art81 :
    LegalModel (Art81Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 81 "1"
       "向国务院专利行政部门申请专利和办理其他手续，应当按照规定缴纳费用。"
     methods := [.literal]
     conclusion := "向国务院专利行政部门申请专利和办理其他手续的，应当按照规定缴纳费用；未申请或未办理手续视为未触发。"
     scopeNote := "只核第81条缴费义务：申请专利、办理其他手续及规定费用的认定由外部事实或有权解释核定；未办理手续不触发缴费要求。"
     externalFacts := ["是否向国务院专利行政部门申请专利和办理其他手续", "是否按照规定缴纳费用"] },
   fun f =>
     f.appliesForPatentOrHandlesOtherFormalities.not.or
       f.paysFeesAccordingToRegulations⟩

theorem art81_iff (f : Art81Facts) :
    art81.expected f = .established ↔
      (f.appliesForPatentOrHandlesOtherFormalities = .negated ∨
        f.paysFeesAccordingToRegulations = .established) := by
  unfold art81
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art81_negated_iff (f : Art81Facts) :
    art81.expected f = .negated ↔
      (f.appliesForPatentOrHandlesOtherFormalities = .established ∧
        f.paysFeesAccordingToRegulations = .negated) := by
  unfold art81
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art81_edges :
    art81.expected ⟨.negated, .negated⟩ = .established ∧
    art81.expected ⟨.established, .established⟩ = .established ∧
    art81.expected ⟨.established, .negated⟩ = .negated ∧
    art81.expected ⟨.undetermined, .established⟩ = .established ∧
    art81.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art81.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art81.reading.source.provision.article.base,
      art81.reading.source.provision.paragraph) = (81, "1") := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees
