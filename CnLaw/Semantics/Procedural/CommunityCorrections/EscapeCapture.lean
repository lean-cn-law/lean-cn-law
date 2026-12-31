import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十条：逃跑对象的追捕与协助

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十条：

被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑的，由公安机关追捕，社区矫正机构、有关单位和个人予以协助。

本模块核验第50条的两组要件：
公安机关追捕：被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑 ∧ 由公安机关追捕 → 第50条追捕要求成立；
协助追捕：被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑 ∧ 社区矫正机构、有关单位和个人予以协助 → 第50条协助要求成立。
“被裁定撤销缓刑、假释”“被决定收监执行”“逃跑”“追捕”“社区矫正机构、有关单位和个人”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EscapeCapture

open CnLaw CnLaw.Organization

@[legal_model] structure EscapeCaptureFacts where
  /-- 被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑。 -/
  subjectEscapes : FactStatus
  /-- 由公安机关追捕。 -/
  publicSecurityOrganPursuesAndCaptures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50Capture :
    LegalModel (EscapeCaptureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 50 "1"
       "被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑的，由公安机关追捕"
     methods := [.literal]
     conclusion := "对象逃跑 ∧ 由公安机关追捕的，第50条追捕要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第50条“由公安机关追捕”的二要件：“被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑”“公安机关”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑，是否由公安机关追捕。"] },
   fun f => f.subjectEscapes.and f.publicSecurityOrganPursuesAndCaptures⟩

theorem art50_capture_iff (f : EscapeCaptureFacts) :
    art50Capture.expected f = .established ↔
      (f.subjectEscapes = .established ∧
        f.publicSecurityOrganPursuesAndCaptures = .established) := by
  unfold art50Capture
  simp only [FactStatus.and_eq_established_iff]

theorem art50_capture_negated_iff (f : EscapeCaptureFacts) :
    art50Capture.expected f = .negated ↔
      (f.subjectEscapes = .negated ∨
        f.publicSecurityOrganPursuesAndCaptures = .negated) := by
  unfold art50Capture
  simp only [FactStatus.and_eq_negated_iff]

theorem art50_capture_edges :
    art50Capture.expected ⟨.established, .established⟩ = .established ∧
    art50Capture.expected ⟨.negated, .established⟩ = .negated ∧
    art50Capture.expected ⟨.established, .negated⟩ = .negated ∧
    art50Capture.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure EscapeAssistanceFacts where
  /-- 被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑。 -/
  subjectEscapes : FactStatus
  /-- 社区矫正机构、有关单位和个人予以协助。 -/
  communityCorrectionInstitutionAndOthersAssist : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art50Assistance :
    LegalModel (EscapeAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 50 "1"
       "社区矫正机构、有关单位和个人予以协助。"
     methods := [.literal]
     conclusion := "对象逃跑 ∧ 社区矫正机构、有关单位和个人予以协助的，第50条协助要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第50条“社区矫正机构、有关单位和个人予以协助”的二要件：“有关单位和个人”“协助”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑，社区矫正机构、有关单位和个人是否予以协助。"] },
   fun f => f.subjectEscapes.and f.communityCorrectionInstitutionAndOthersAssist⟩

theorem art50_assistance_iff (f : EscapeAssistanceFacts) :
    art50Assistance.expected f = .established ↔
      (f.subjectEscapes = .established ∧
        f.communityCorrectionInstitutionAndOthersAssist = .established) := by
  unfold art50Assistance
  simp only [FactStatus.and_eq_established_iff]

theorem art50_assistance_negated_iff (f : EscapeAssistanceFacts) :
    art50Assistance.expected f = .negated ↔
      (f.subjectEscapes = .negated ∨
        f.communityCorrectionInstitutionAndOthersAssist = .negated) := by
  unfold art50Assistance
  simp only [FactStatus.and_eq_negated_iff]

theorem art50_assistance_edges :
    art50Assistance.expected ⟨.established, .established⟩ = .established ∧
    art50Assistance.expected ⟨.negated, .established⟩ = .negated ∧
    art50Assistance.expected ⟨.established, .negated⟩ = .negated ∧
    art50Assistance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art50Capture.reading.source.provision.article.base,
        art50Capture.reading.source.provision.paragraph),
      (art50Assistance.reading.source.provision.article.base,
        art50Assistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(50, "1"), (50, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.EscapeCapture
