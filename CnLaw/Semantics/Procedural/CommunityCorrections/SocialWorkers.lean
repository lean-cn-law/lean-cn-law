import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十一条：社会工作者的组织与参与

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十一条：

社区矫正机构根据需要，组织具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者开展社区矫正相关工作。

本模块核验第11条：社区矫正机构根据需要 ∧ 具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者 ∧ 组织其开展社区矫正相关工作 → 第11条要求成立。
“根据需要”“具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者”“社区矫正相关工作”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.SocialWorkers

open CnLaw CnLaw.Organization

@[legal_model] structure SocialWorkersFacts where
  /-- 根据需要。 -/
  asNeeded : FactStatus
  /-- 具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者。 -/
  isQualifiedSocialWorker : FactStatus
  /-- 组织其开展社区矫正相关工作。 -/
  organizesToCarryOutWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11SocialWorkers :
    LegalModel (SocialWorkersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 11 "1"
       "社区矫正机构根据需要，组织具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者开展社区矫正相关工作。"
     methods := [.literal]
     conclusion := "根据需要 ∧ 具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者 ∧ 组织其开展社区矫正相关工作的，第11条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条组织社会工作者参与的三要件：“根据需要”“具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者”“社区矫正相关工作”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正机构是否根据需要，是否具有法律、教育、心理、社会工作等专业知识或者实践经验的社会工作者，是否组织其开展社区矫正相关工作。"] },
   fun f =>
     (f.asNeeded.and f.isQualifiedSocialWorker).and f.organizesToCarryOutWork⟩

theorem art11_social_workers_iff (f : SocialWorkersFacts) :
    art11SocialWorkers.expected f = .established ↔
      (f.asNeeded = .established ∧
        f.isQualifiedSocialWorker = .established ∧
        f.organizesToCarryOutWork = .established) := by
  unfold art11SocialWorkers
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_social_workers_negated_iff (f : SocialWorkersFacts) :
    art11SocialWorkers.expected f = .negated ↔
      (f.asNeeded = .negated ∨
        f.isQualifiedSocialWorker = .negated ∨
        f.organizesToCarryOutWork = .negated) := by
  unfold art11SocialWorkers
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_social_workers_edges :
    art11SocialWorkers.expected ⟨.established, .established, .established⟩ = .established ∧
    art11SocialWorkers.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11SocialWorkers.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11SocialWorkers.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11SocialWorkers.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11SocialWorkers.reading.source.provision.article.base,
        art11SocialWorkers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(11, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.SocialWorkers
