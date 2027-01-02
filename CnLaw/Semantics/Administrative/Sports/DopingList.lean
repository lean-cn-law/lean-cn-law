import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十六条：兴奋剂目录

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十六条：

国务院体育行政部门会同国务院药品监管、卫生健康、商务、海关等部门制定、公布兴奋剂目录，并动态调整。

本模块核验第56条：国务院体育行政部门会同有关部门制定、公布兴奋剂目录 ∧ 动态调整兴奋剂目录 → 第56条要求成立。
目录内容与动态调整的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.DopingList

open CnLaw CnLaw.Organization

@[legal_model] structure DopingListFacts where
  /-- 国务院体育行政部门会同有关部门制定、公布兴奋剂目录。 -/
  formulatesAndPublishesDopingList : FactStatus
  /-- 动态调整兴奋剂目录。 -/
  dynamicallyAdjustsDopingList : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56DopingList :
    LegalModel (DopingListFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 56 "1"
       "国务院体育行政部门会同国务院药品监管、卫生健康、商务、海关等部门制定、公布兴奋剂目录，并动态调整。"
     methods := [.literal]
     conclusion := "国务院体育行政部门会同有关部门制定、公布兴奋剂目录 ∧ 动态调整兴奋剂目录的，第56条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第56条两要件：兴奋剂目录内容与动态调整方式的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院体育行政部门会同有关部门制定、公布兴奋剂目录，是否动态调整兴奋剂目录。"] },
   fun f =>
     f.formulatesAndPublishesDopingList.and f.dynamicallyAdjustsDopingList⟩

theorem art56_doping_list_iff (f : DopingListFacts) :
    art56DopingList.expected f = .established ↔
      (f.formulatesAndPublishesDopingList = .established ∧
        f.dynamicallyAdjustsDopingList = .established) := by
  unfold art56DopingList
  simp only [FactStatus.and_eq_established_iff]

theorem art56_doping_list_negated_iff (f : DopingListFacts) :
    art56DopingList.expected f = .negated ↔
      (f.formulatesAndPublishesDopingList = .negated ∨
        f.dynamicallyAdjustsDopingList = .negated) := by
  unfold art56DopingList
  simp only [FactStatus.and_eq_negated_iff]

theorem art56_doping_list_edges :
    art56DopingList.expected ⟨.established, .established⟩ = .established ∧
    art56DopingList.expected ⟨.negated, .established⟩ = .negated ∧
    art56DopingList.expected ⟨.established, .negated⟩ = .negated ∧
    art56DopingList.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art56DopingList.reading.source.provision.article.base,
        art56DopingList.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(56, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.DopingList
