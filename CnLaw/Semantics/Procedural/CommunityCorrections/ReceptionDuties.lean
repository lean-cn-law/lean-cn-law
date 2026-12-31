import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十二条：接收、核对与宣告义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十二条：

社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。

本模块核验第22条的两组要求：
接收建档义务：依法接收社区矫正对象 ∧ 核对法律文书 ∧ 核实身份 ∧ 办理接收登记 ∧ 建立档案 ∧ 宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定 → 第22条接收建档义务成立；
宣告内容：宣告犯罪事实 ∧ 宣告执行社区矫正的期限 ∧ 宣告应当遵守的规定 → 第22条宣告内容要求成立。
“依法接收社区矫正对象”“法律文书”“身份”“接收登记”“档案”“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定，不在本模型。

本模块不认定立法缺陷。“依法接收社区矫正对象”“法律文书”“身份”“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.ReceptionDuties

open CnLaw CnLaw.Organization

/-! ## 一、第22条：接收、核对与建档义务 -/

@[legal_model] structure ReceptionDutiesFacts where
  /-- 依法接收社区矫正对象。 -/
  receivesSubjectAccordingToLaw : FactStatus
  /-- 核对法律文书。 -/
  checksLegalDocuments : FactStatus
  /-- 核实身份。 -/
  verifiesIdentity : FactStatus
  /-- 办理接收登记。 -/
  handlesReceptionRegistration : FactStatus
  /-- 建立档案。 -/
  establishesArchive : FactStatus
  /-- 宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定。 -/
  announcesFactsTermAndRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22ReceptionDuties :
    LegalModel (ReceptionDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 22 "1"
       "社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。"
     methods := [.literal]
     conclusion := "依法接收社区矫正对象 ∧ 核对法律文书 ∧ 核实身份 ∧ 办理接收登记 ∧ 建立档案 ∧ 宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定的，第22条接收建档义务成立；六要件之一不成立的不成立。"
     scopeNote := "只核第22条接收、核对、登记、建档与宣告的组合：“依法接收社区矫正对象”“法律文书”“身份”“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法接收社区矫正对象，是否核对法律文书，是否核实身份，是否办理接收登记，是否建立档案，是否宣告犯罪事实、执行社区矫正的期限以及应当遵守的规定。"] },
   fun f =>
     (((((f.receivesSubjectAccordingToLaw.and f.checksLegalDocuments).and
        f.verifiesIdentity).and f.handlesReceptionRegistration).and
       f.establishesArchive).and f.announcesFactsTermAndRules)⟩

theorem art22_reception_duties_iff (f : ReceptionDutiesFacts) :
    art22ReceptionDuties.expected f = .established ↔
      (f.receivesSubjectAccordingToLaw = .established ∧
        f.checksLegalDocuments = .established ∧
        f.verifiesIdentity = .established ∧
        f.handlesReceptionRegistration = .established ∧
        f.establishesArchive = .established ∧
        f.announcesFactsTermAndRules = .established) := by
  unfold art22ReceptionDuties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_reception_duties_negated_iff (f : ReceptionDutiesFacts) :
    art22ReceptionDuties.expected f = .negated ↔
      (f.receivesSubjectAccordingToLaw = .negated ∨
        f.checksLegalDocuments = .negated ∨
        f.verifiesIdentity = .negated ∨
        f.handlesReceptionRegistration = .negated ∨
        f.establishesArchive = .negated ∨
        f.announcesFactsTermAndRules = .negated) := by
  unfold art22ReceptionDuties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_reception_duties_edges :
    art22ReceptionDuties.expected
      ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art22ReceptionDuties.expected
      ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art22ReceptionDuties.expected
      ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第22条：宣告内容的三项 -/

@[legal_model] structure AnnouncementFacts where
  /-- 宣告犯罪事实。 -/
  announcesCriminalFacts : FactStatus
  /-- 宣告执行社区矫正的期限。 -/
  announcesTermOfCommunityCorrection : FactStatus
  /-- 宣告应当遵守的规定。 -/
  announcesRulesToBeObserved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22AnnouncementContent :
    LegalModel (AnnouncementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 22 "1"
       "宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。"
     methods := [.literal]
     conclusion := "宣告犯罪事实 ∧ 宣告执行社区矫正的期限 ∧ 宣告应当遵守的规定的，第22条宣告内容要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第22条宣告内容的三项：“犯罪事实”“执行社区矫正的期限”“应当遵守的规定”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否宣告犯罪事实，是否宣告执行社区矫正的期限，是否宣告应当遵守的规定。"] },
   fun f =>
     (f.announcesCriminalFacts.and f.announcesTermOfCommunityCorrection).and
       f.announcesRulesToBeObserved⟩

theorem art22_announcement_content_iff (f : AnnouncementFacts) :
    art22AnnouncementContent.expected f = .established ↔
      (f.announcesCriminalFacts = .established ∧
        f.announcesTermOfCommunityCorrection = .established ∧
        f.announcesRulesToBeObserved = .established) := by
  unfold art22AnnouncementContent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_announcement_content_negated_iff (f : AnnouncementFacts) :
    art22AnnouncementContent.expected f = .negated ↔
      (f.announcesCriminalFacts = .negated ∨
        f.announcesTermOfCommunityCorrection = .negated ∨
        f.announcesRulesToBeObserved = .negated) := by
  unfold art22AnnouncementContent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_announcement_content_edges :
    art22AnnouncementContent.expected ⟨.established, .established, .established⟩ = .established ∧
    art22AnnouncementContent.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art22AnnouncementContent.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art22AnnouncementContent.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22AnnouncementContent.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22ReceptionDuties.reading.source.provision.article.base,
        art22ReceptionDuties.reading.source.provision.paragraph),
      (art22AnnouncementContent.reading.source.provision.article.base,
        art22AnnouncementContent.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1"), (22, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.ReceptionDuties
