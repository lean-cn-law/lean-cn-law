import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十四条：未成年人身份信息与档案信息的保密

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十四条：

社区矫正机构工作人员和其他依法参与社区矫正工作的人员对履行职责过程中获得的未成年人身份信息应当予以保密。

除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。依法进行查询的单位，应当对获得的信息予以保密。

本模块核验第54条的四组要件：
身份信息保密：社区矫正机构工作人员和其他依法参与社区矫正工作的人员 ∧ 履行职责过程中获得未成年人身份信息 ∧ 予以保密 → 第54条第一款要求成立；
档案信息例外提供：未成年社区矫正对象的档案信息 ∧ 司法机关办案需要或者有关单位根据国家规定查询 → 第54条第二款例外条件成立；
档案信息禁止提供：未成年社区矫正对象的档案信息 ∧ 不具有司法机关办案需要或者有关单位根据国家规定查询情形 → 第54条第二款禁止提供情形成立；
查询单位保密：依法进行查询的单位 ∧ 对获得的信息予以保密 → 第54条第二款保密义务成立。
“未成年人身份信息”“履行职责过程中获得”“司法机关办案需要”“有关单位根据国家规定查询”“档案信息”“依法进行查询的单位”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.MinorConfidentiality

open CnLaw CnLaw.Organization

/-! ## 一、第54条第一款：未成年人身份信息保密 -/

@[legal_model] structure IdentityConfidentialityFacts where
  /-- 社区矫正机构工作人员和其他依法参与社区矫正工作的人员。 -/
  isStaffOrOtherParticipant : FactStatus
  /-- 履行职责过程中获得未成年人身份信息。 -/
  obtainsMinorIdentityInfoInDuties : FactStatus
  /-- 予以保密。 -/
  keepsConfidential : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54IdentityConfidentiality :
    LegalModel (IdentityConfidentialityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 54 "1"
       "社区矫正机构工作人员和其他依法参与社区矫正工作的人员对履行职责过程中获得的未成年人身份信息应当予以保密。"
     methods := [.literal]
     conclusion := "属于工作人员或其他依法参与人员 ∧ 履行职责过程中获得未成年人身份信息 ∧ 予以保密的，第54条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第54条第一款身份信息保密的三要件：“未成年人身份信息”“履行职责过程中获得”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正机构工作人员和其他依法参与社区矫正工作的人员，是否履行职责过程中获得未成年人身份信息，是否予以保密。"] },
   fun f =>
     (f.isStaffOrOtherParticipant.and f.obtainsMinorIdentityInfoInDuties).and
       f.keepsConfidential⟩

theorem art54_identity_confidentiality_iff (f : IdentityConfidentialityFacts) :
    art54IdentityConfidentiality.expected f = .established ↔
      (f.isStaffOrOtherParticipant = .established ∧
        f.obtainsMinorIdentityInfoInDuties = .established ∧
        f.keepsConfidential = .established) := by
  unfold art54IdentityConfidentiality
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art54_identity_confidentiality_negated_iff (f : IdentityConfidentialityFacts) :
    art54IdentityConfidentiality.expected f = .negated ↔
      (f.isStaffOrOtherParticipant = .negated ∨
        f.obtainsMinorIdentityInfoInDuties = .negated ∨
        f.keepsConfidential = .negated) := by
  unfold art54IdentityConfidentiality
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art54_identity_confidentiality_edges :
    art54IdentityConfidentiality.expected ⟨.established, .established, .established⟩ = .established ∧
    art54IdentityConfidentiality.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art54IdentityConfidentiality.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art54IdentityConfidentiality.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art54IdentityConfidentiality.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第54条第二款第一句：档案信息提供的例外 -/

@[legal_model] structure ArchiveExceptionFacts where
  /-- 未成年社区矫正对象的档案信息。 -/
  isMinorArchiveInfo : FactStatus
  /-- 司法机关办案需要或者有关单位根据国家规定查询。 -/
  hasJudicialCaseNeedOrAuthorizedQuery : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54ArchiveInfoException :
    LegalModel (ArchiveExceptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 54 "2"
       "除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。"
     methods := [.literal]
     conclusion := "未成年社区矫正对象的档案信息 ∧ 司法机关办案需要或者有关单位根据国家规定查询的，第54条第二款例外条件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第54条第二款第一句例外提供的二要件：“司法机关办案需要”“有关单位根据国家规定查询”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未成年社区矫正对象的档案信息，是否司法机关办案需要或者有关单位根据国家规定查询。"] },
   fun f =>
     f.isMinorArchiveInfo.and f.hasJudicialCaseNeedOrAuthorizedQuery⟩

theorem art54_archive_exception_iff (f : ArchiveExceptionFacts) :
    art54ArchiveInfoException.expected f = .established ↔
      (f.isMinorArchiveInfo = .established ∧
        f.hasJudicialCaseNeedOrAuthorizedQuery = .established) := by
  unfold art54ArchiveInfoException
  simp only [FactStatus.and_eq_established_iff]

theorem art54_archive_exception_negated_iff (f : ArchiveExceptionFacts) :
    art54ArchiveInfoException.expected f = .negated ↔
      (f.isMinorArchiveInfo = .negated ∨
        f.hasJudicialCaseNeedOrAuthorizedQuery = .negated) := by
  unfold art54ArchiveInfoException
  simp only [FactStatus.and_eq_negated_iff]

theorem art54_archive_exception_edges :
    art54ArchiveInfoException.expected ⟨.established, .established⟩ = .established ∧
    art54ArchiveInfoException.expected ⟨.negated, .established⟩ = .negated ∧
    art54ArchiveInfoException.expected ⟨.established, .negated⟩ = .negated ∧
    art54ArchiveInfoException.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第54条第二款第一句：禁止提供档案信息 -/

@[legal_model] structure ArchiveProhibitionFacts where
  /-- 未成年社区矫正对象的档案信息。 -/
  isMinorArchiveInfo : FactStatus
  /-- 不具有司法机关办案需要或者有关单位根据国家规定查询情形。 -/
  lacksException : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54ArchiveInfoProhibition :
    LegalModel (ArchiveProhibitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 54 "2"
       "除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。"
     methods := [.literal]
     conclusion := "未成年社区矫正对象的档案信息 ∧ 不具有例外情形的，第54条第二款禁止提供情形成立；二要件之一不成立的不成立。"
     scopeNote := "只核第54条第二款第一句禁止提供的二要件：“不具有司法机关办案需要或者有关单位根据国家规定查询情形”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未成年社区矫正对象的档案信息，是否不具有司法机关办案需要或者有关单位根据国家规定查询情形。"] },
   fun f => f.isMinorArchiveInfo.and f.lacksException⟩

theorem art54_archive_prohibition_iff (f : ArchiveProhibitionFacts) :
    art54ArchiveInfoProhibition.expected f = .established ↔
      (f.isMinorArchiveInfo = .established ∧ f.lacksException = .established) := by
  unfold art54ArchiveInfoProhibition
  simp only [FactStatus.and_eq_established_iff]

theorem art54_archive_prohibition_negated_iff (f : ArchiveProhibitionFacts) :
    art54ArchiveInfoProhibition.expected f = .negated ↔
      (f.isMinorArchiveInfo = .negated ∨ f.lacksException = .negated) := by
  unfold art54ArchiveInfoProhibition
  simp only [FactStatus.and_eq_negated_iff]

theorem art54_archive_prohibition_edges :
    art54ArchiveInfoProhibition.expected ⟨.established, .established⟩ = .established ∧
    art54ArchiveInfoProhibition.expected ⟨.negated, .established⟩ = .negated ∧
    art54ArchiveInfoProhibition.expected ⟨.established, .negated⟩ = .negated ∧
    art54ArchiveInfoProhibition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第54条第二款第二句：依法查询单位的保密义务 -/

@[legal_model] structure QueryingUnitConfidentialityFacts where
  /-- 依法进行查询的单位。 -/
  isLawfullyQueryingUnit : FactStatus
  /-- 对获得的信息予以保密。 -/
  keepsObtainedInfoConfidential : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art54QueryingUnitConfidentiality :
    LegalModel (QueryingUnitConfidentialityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 54 "2"
       "依法进行查询的单位，应当对获得的信息予以保密。"
     methods := [.literal]
     conclusion := "依法进行查询的单位 ∧ 对获得的信息予以保密的，第54条第二款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第54条第二款第二句查询单位保密义务的二要件：“依法进行查询的单位”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法进行查询的单位，是否对获得的信息予以保密。"] },
   fun f =>
     f.isLawfullyQueryingUnit.and f.keepsObtainedInfoConfidential⟩

theorem art54_querying_unit_confidentiality_iff (f : QueryingUnitConfidentialityFacts) :
    art54QueryingUnitConfidentiality.expected f = .established ↔
      (f.isLawfullyQueryingUnit = .established ∧
        f.keepsObtainedInfoConfidential = .established) := by
  unfold art54QueryingUnitConfidentiality
  simp only [FactStatus.and_eq_established_iff]

theorem art54_querying_unit_confidentiality_negated_iff
    (f : QueryingUnitConfidentialityFacts) :
    art54QueryingUnitConfidentiality.expected f = .negated ↔
      (f.isLawfullyQueryingUnit = .negated ∨
        f.keepsObtainedInfoConfidential = .negated) := by
  unfold art54QueryingUnitConfidentiality
  simp only [FactStatus.and_eq_negated_iff]

theorem art54_querying_unit_confidentiality_edges :
    art54QueryingUnitConfidentiality.expected ⟨.established, .established⟩ = .established ∧
    art54QueryingUnitConfidentiality.expected ⟨.negated, .established⟩ = .negated ∧
    art54QueryingUnitConfidentiality.expected ⟨.established, .negated⟩ = .negated ∧
    art54QueryingUnitConfidentiality.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art54IdentityConfidentiality.reading.source.provision.article.base,
        art54IdentityConfidentiality.reading.source.provision.paragraph),
      (art54ArchiveInfoException.reading.source.provision.article.base,
        art54ArchiveInfoException.reading.source.provision.paragraph),
      (art54ArchiveInfoProhibition.reading.source.provision.article.base,
        art54ArchiveInfoProhibition.reading.source.provision.paragraph),
      (art54QueryingUnitConfidentiality.reading.source.provision.article.base,
        art54QueryingUnitConfidentiality.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(54, "1"), (54, "2"), (54, "2"), (54, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.MinorConfidentiality
