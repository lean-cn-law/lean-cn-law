import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五条：信息化建设与信息共享

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五条：

国家支持社区矫正机构提高信息化水平，运用现代信息技术开展监督管理和教育帮扶。社区矫正工作相关部门之间依法进行信息共享。

本模块核验第5条的两组要件：
信息化建设：国家支持 ∧ 提高信息化水平 ∧ 运用现代信息技术开展监督管理和教育帮扶 → 第5条第一句要求成立；
信息共享：社区矫正工作相关部门之间 ∧ 依法进行信息共享 → 第5条第二句要求成立。
“国家支持”“信息化水平”“现代信息技术”“社区矫正工作相关部门”“依法进行信息共享”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.InformationSharing

open CnLaw CnLaw.Organization

/-! ## 一、第5条第一句：信息化建设 -/

@[legal_model] structure InformatizationFacts where
  /-- 国家支持。 -/
  stateSupports : FactStatus
  /-- 提高信息化水平。 -/
  improvesInformatizationLevel : FactStatus
  /-- 运用现代信息技术开展监督管理和教育帮扶。 -/
  usesModernInformationTechnology : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Informatization :
    LegalModel (InformatizationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 5 "1"
       "国家支持社区矫正机构提高信息化水平，运用现代信息技术开展监督管理和教育帮扶。"
     methods := [.literal]
     conclusion := "国家支持 ∧ 提高信息化水平 ∧ 运用现代信息技术开展监督管理和教育帮扶的，第5条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第5条第一句信息化建设的三要件：“信息化水平”“现代信息技术”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否支持，是否提高信息化水平，是否运用现代信息技术开展监督管理和教育帮扶。"] },
   fun f =>
     (f.stateSupports.and f.improvesInformatizationLevel).and
       f.usesModernInformationTechnology⟩

theorem art5_informatization_iff (f : InformatizationFacts) :
    art5Informatization.expected f = .established ↔
      (f.stateSupports = .established ∧
        f.improvesInformatizationLevel = .established ∧
        f.usesModernInformationTechnology = .established) := by
  unfold art5Informatization
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_informatization_negated_iff (f : InformatizationFacts) :
    art5Informatization.expected f = .negated ↔
      (f.stateSupports = .negated ∨
        f.improvesInformatizationLevel = .negated ∨
        f.usesModernInformationTechnology = .negated) := by
  unfold art5Informatization
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_informatization_edges :
    art5Informatization.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Informatization.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5Informatization.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5Informatization.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Informatization.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第5条第二句：部门间信息共享 -/

@[legal_model] structure InformationSharingFacts where
  /-- 社区矫正工作相关部门之间。 -/
  isCommunityCorrectionRelatedDepartment : FactStatus
  /-- 依法进行信息共享。 -/
  sharesInformationAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5InformationSharing :
    LegalModel (InformationSharingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 5 "1"
       "社区矫正工作相关部门之间依法进行信息共享。"
     methods := [.literal]
     conclusion := "社区矫正工作相关部门之间 ∧ 依法进行信息共享的，第5条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第5条第二句信息共享的二要件：“社区矫正工作相关部门”“依法进行信息共享”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正工作相关部门之间，是否依法进行信息共享。"] },
   fun f =>
     f.isCommunityCorrectionRelatedDepartment.and
       f.sharesInformationAccordingToLaw⟩

theorem art5_information_sharing_iff (f : InformationSharingFacts) :
    art5InformationSharing.expected f = .established ↔
      (f.isCommunityCorrectionRelatedDepartment = .established ∧
        f.sharesInformationAccordingToLaw = .established) := by
  unfold art5InformationSharing
  simp only [FactStatus.and_eq_established_iff]

theorem art5_information_sharing_negated_iff (f : InformationSharingFacts) :
    art5InformationSharing.expected f = .negated ↔
      (f.isCommunityCorrectionRelatedDepartment = .negated ∨
        f.sharesInformationAccordingToLaw = .negated) := by
  unfold art5InformationSharing
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_information_sharing_edges :
    art5InformationSharing.expected ⟨.established, .established⟩ = .established ∧
    art5InformationSharing.expected ⟨.negated, .established⟩ = .negated ∧
    art5InformationSharing.expected ⟨.established, .negated⟩ = .negated ∧
    art5InformationSharing.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5Informatization.reading.source.provision.article.base,
        art5Informatization.reading.source.provision.paragraph),
      (art5InformationSharing.reading.source.provision.article.base,
        art5InformationSharing.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1"), (5, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.InformationSharing
