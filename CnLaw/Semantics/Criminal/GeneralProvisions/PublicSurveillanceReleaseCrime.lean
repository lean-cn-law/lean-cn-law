import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四十条：管制期满宣布解除管制

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第四十条：

被判处管制的犯罪分子，管制期满，执行机关应即向本人和其所在单位或者居住地的群众宣布解除管制。

本模块核验第40条解除管制宣布的三项条件：被判处管制的犯罪分子 ∧ 管制期满 ∧ 执行机关向本人和其所在单位或者居住地的群众宣布解除管制的，第40条解除管制的要求获得满足；三要件之一不成立的不满足。
“被判处管制的犯罪分子”“管制期满”“执行机关”“所在单位或者居住地的群众”的认定，第38条管制期限与第39条管制期间义务，不在本模型。

本模块不认定立法缺陷。“被判处管制的犯罪分子”“管制期满”“执行机关”“所在单位或者居住地的群众”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicSurveillanceRelease

open CnLaw CnLaw.Organization

/-! ## 第40条：管制期满宣布解除管制的三项要件 -/

@[legal_model] structure PublicSurveillanceReleaseFacts where
  /-- 被判处管制的犯罪分子。 -/
  sentencedToPublicSurveillance : FactStatus
  /-- 管制期满。 -/
  controlTermExpires : FactStatus
  /-- 执行机关向本人和其所在单位或者居住地的群众宣布解除管制。 -/
  announcesReleaseToPersonAndUnitOrCommunity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40ReleaseAnnouncement :
    LegalModel (PublicSurveillanceReleaseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 40 "1"
       "被判处管制的犯罪分子，管制期满，执行机关应即向本人和其所在单位或者居住地的群众宣布解除管制。"
     methods := [.literal]
     conclusion := "被判处管制的犯罪分子 ∧ 管制期满 ∧ 执行机关向本人和其所在单位或者居住地的群众宣布解除管制的，第40条解除管制的要求获得满足；三要件之一不成立的不满足。"
     scopeNote := "只核第40条解除管制宣布的三项要件：“被判处管制的犯罪分子”“管制期满”“执行机关”“所在单位或者居住地的群众”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被判处管制的犯罪分子，是否管制期满，执行机关是否向本人和其所在单位或者居住地的群众宣布解除管制。"] },
   fun f =>
     (f.sentencedToPublicSurveillance.and f.controlTermExpires).and
       f.announcesReleaseToPersonAndUnitOrCommunity⟩

theorem art40_release_announcement_iff (f : PublicSurveillanceReleaseFacts) :
    art40ReleaseAnnouncement.expected f = .established ↔
      (f.sentencedToPublicSurveillance = .established ∧
        f.controlTermExpires = .established ∧
        f.announcesReleaseToPersonAndUnitOrCommunity = .established) := by
  unfold art40ReleaseAnnouncement
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art40_release_announcement_negated_iff (f : PublicSurveillanceReleaseFacts) :
    art40ReleaseAnnouncement.expected f = .negated ↔
      (f.sentencedToPublicSurveillance = .negated ∨
        f.controlTermExpires = .negated ∨
        f.announcesReleaseToPersonAndUnitOrCommunity = .negated) := by
  unfold art40ReleaseAnnouncement
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art40_release_announcement_edges :
    art40ReleaseAnnouncement.expected ⟨.established, .established, .established⟩ = .established ∧
    art40ReleaseAnnouncement.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art40ReleaseAnnouncement.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art40ReleaseAnnouncement.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art40ReleaseAnnouncement.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art40ReleaseAnnouncement.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art40ReleaseAnnouncement.reading.source.provision.article.base,
        art40ReleaseAnnouncement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(40, "1")] := rfl

end CnLaw.Semantics.CriminalPublicSurveillanceRelease
