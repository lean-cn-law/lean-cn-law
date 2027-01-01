import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第五十六条：实施依赖型专利的交叉强制许可

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第五十六条分两款：

第一款：一项取得专利权的发明或者实用新型比前已经取得专利权的发明或者实用新型具有显著经济意义的重大技术进步，其实施又有赖于前一发明或者实用新型的实施的，国务院专利行政部门根据后一专利权人的申请，可以给予实施前一发明或者实用新型的强制许可。

第二款：在依照前款规定给予实施强制许可的情形下，国务院专利行政部门根据前一专利权人的申请，也可以给予实施后一发明或者实用新型的强制许可。

本模块按两款分别建模：第1款后一专利进步、实施依赖及后一专利权人申请条件下给予实施前一专利强制许可；第2款已给予实施前一专利强制许可及前一专利权人申请条件下给予实施后一专利强制许可。
本模块不认定立法缺陷；显著经济意义重大技术进步、实施依赖、申请及许可行为，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 后一发明或实用新型比前一发明或实用新型具有显著经济意义的重大技术进步。 -/
  laterPatentHasSignificantEconomicSignificanceMajorTechnologicalProgressOverEarlier : FactStatus
  /-- 后一发明或实用新型的实施有赖于前一发明或实用新型的实施。 -/
  implementationOfLaterDependsOnImplementationOfEarlier : FactStatus
  /-- 后一专利权人向国务院专利行政部门提出申请。 -/
  laterPatenteeApplies : FactStatus
  /-- 国务院专利行政部门可以给予实施前一发明或实用新型的强制许可。 -/
  mayGrantCompulsoryLicenseToImplementEarlier : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 56 "1"
       "一项取得专利权的发明或者实用新型比前已经取得专利权的发明或者实用新型具有显著经济意义的重大技术进步，其实施又有赖于前一发明或者实用新型的实施的，国务院专利行政部门根据后一专利权人的申请，可以给予实施前一发明或者实用新型的强制许可。"
     methods := [.literal]
     conclusion := "后一专利具有显著经济意义重大技术进步 ∧ 实施依赖前一专利 ∧ 后一专利权人申请时，可以给予实施前一专利的强制许可；前提不成立视为未触发。"
     scopeNote := "只核第56条第1款后一专利权人申请的实施前一专利强制许可：显著经济意义重大技术进步、实施依赖、申请及授权认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["后一专利是否具有显著经济意义的重大技术进步", "后一专利实施是否有赖于前一专利实施", "后一专利权人是否提出申请", "是否给予实施前一专利的强制许可"] },
   fun f =>
     ((f.laterPatentHasSignificantEconomicSignificanceMajorTechnologicalProgressOverEarlier.and
        f.implementationOfLaterDependsOnImplementationOfEarlier).and
        f.laterPatenteeApplies).not.or
        f.mayGrantCompulsoryLicenseToImplementEarlier⟩

theorem art56_paragraph1_iff (f : Paragraph1Facts) :
    art56Paragraph1.expected f = .established ↔
      ((f.laterPatentHasSignificantEconomicSignificanceMajorTechnologicalProgressOverEarlier = .negated ∨
          f.implementationOfLaterDependsOnImplementationOfEarlier = .negated) ∨
        f.laterPatenteeApplies = .negated ∨
        f.mayGrantCompulsoryLicenseToImplementEarlier = .established) := by
  unfold art56Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art56_paragraph1_negated_iff (f : Paragraph1Facts) :
    art56Paragraph1.expected f = .negated ↔
      (f.laterPatentHasSignificantEconomicSignificanceMajorTechnologicalProgressOverEarlier = .established ∧
        f.implementationOfLaterDependsOnImplementationOfEarlier = .established ∧
        f.laterPatenteeApplies = .established ∧
        f.mayGrantCompulsoryLicenseToImplementEarlier = .negated) := by
  unfold art56Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art56_paragraph1_edges :
    art56Paragraph1.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art56Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art56Paragraph1.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art56Paragraph1.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art56Paragraph1.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art56Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art56Paragraph1.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 依照前款规定已经给予实施前一专利的强制许可。 -/
  compulsoryLicenseToImplementEarlierGrantedUnderPrecedingParagraph : FactStatus
  /-- 前一专利权人向国务院专利行政部门提出申请。 -/
  earlierPatenteeApplies : FactStatus
  /-- 国务院专利行政部门可以给予实施后一发明或实用新型的强制许可。 -/
  mayGrantCompulsoryLicenseToImplementLater : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art56Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 56 "2"
       "在依照前款规定给予实施强制许可的情形下，国务院专利行政部门根据前一专利权人的申请，也可以给予实施后一发明或者实用新型的强制许可。"
     methods := [.literal]
     conclusion := "已依前款给予实施前一专利强制许可 ∧ 前一专利权人申请时，可以给予实施后一专利的强制许可；前提不成立视为未触发。"
     scopeNote := "只核第56条第2款前一专利权人申请的交叉强制许可：前款许可给予、前一专利权人申请及后一许可授权认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["是否已依照前款规定给予实施前一专利的强制许可", "前一专利权人是否提出申请", "是否给予实施后一专利的强制许可"] },
   fun f =>
     (f.compulsoryLicenseToImplementEarlierGrantedUnderPrecedingParagraph.and
        f.earlierPatenteeApplies).not.or
        f.mayGrantCompulsoryLicenseToImplementLater⟩

theorem art56_paragraph2_iff (f : Paragraph2Facts) :
    art56Paragraph2.expected f = .established ↔
      (f.compulsoryLicenseToImplementEarlierGrantedUnderPrecedingParagraph = .negated ∨
        f.earlierPatenteeApplies = .negated ∨
        f.mayGrantCompulsoryLicenseToImplementLater = .established) := by
  unfold art56Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art56_paragraph2_negated_iff (f : Paragraph2Facts) :
    art56Paragraph2.expected f = .negated ↔
      (f.compulsoryLicenseToImplementEarlierGrantedUnderPrecedingParagraph = .established ∧
        f.earlierPatenteeApplies = .established ∧
        f.mayGrantCompulsoryLicenseToImplementLater = .negated) := by
  unfold art56Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art56_paragraph2_edges :
    art56Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art56Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art56Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art56Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art56Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art56Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art56Paragraph1.reading.source.provision.article.base,
        art56Paragraph1.reading.source.provision.paragraph),
     (art56Paragraph2.reading.source.provision.article.base,
        art56Paragraph2.reading.source.provision.paragraph)] =
      [(56, "1"), (56, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentDependentCompulsoryLicense
