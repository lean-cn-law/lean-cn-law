import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第四十五条：社区矫正的终止

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第四十五条：

社区矫正对象被裁定撤销缓刑、假释，被决定收监执行，或者社区矫正对象死亡的，社区矫正终止。

本模块核验第45条：被裁定撤销缓刑、假释 ∨ 被决定收监执行 ∨ 社区矫正对象死亡 → 第45条社区矫正终止事由成立。
“撤销缓刑、假释”“收监执行”“死亡”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.Termination

open CnLaw CnLaw.Organization

@[legal_model] structure TerminationFacts where
  /-- 被裁定撤销缓刑、假释。 -/
  revocationOfSuspensionOrParole : FactStatus
  /-- 被决定收监执行。 -/
  decidedReincarceration : FactStatus
  /-- 社区矫正对象死亡。 -/
  subjectDies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45Termination :
    LegalModel (TerminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 45 "1"
       "社区矫正对象被裁定撤销缓刑、假释，被决定收监执行，或者社区矫正对象死亡的，社区矫正终止。"
     methods := [.literal]
     conclusion := "被裁定撤销缓刑、假释 ∨ 被决定收监执行 ∨ 社区矫正对象死亡的，第45条社区矫正终止事由成立；三类均不成立的不成立。"
     scopeNote := "只核第45条三类终止事由的择一：“撤销缓刑、假释”“收监执行”“死亡”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被裁定撤销缓刑、假释，是否被决定收监执行，社区矫正对象是否死亡。"] },
   fun f =>
     (f.revocationOfSuspensionOrParole.or f.decidedReincarceration).or
       f.subjectDies⟩

theorem art45_termination_iff (f : TerminationFacts) :
    art45Termination.expected f = .established ↔
      (f.revocationOfSuspensionOrParole = .established ∨
        f.decidedReincarceration = .established ∨
        f.subjectDies = .established) := by
  unfold art45Termination
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art45_termination_negated_iff (f : TerminationFacts) :
    art45Termination.expected f = .negated ↔
      (f.revocationOfSuspensionOrParole = .negated ∧
        f.decidedReincarceration = .negated ∧
        f.subjectDies = .negated) := by
  unfold art45Termination
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art45_termination_edges :
    art45Termination.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art45Termination.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art45Termination.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art45Termination.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art45Termination.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art45Termination.reading.source.provision.article.base,
        art45Termination.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(45, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.Termination
