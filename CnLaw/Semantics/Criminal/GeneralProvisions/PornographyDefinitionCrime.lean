import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十七条：淫秽物品的定义与排除

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百六十七条：

第一款：本法所称淫秽物品，是指具体描绘性行为或者露骨宣扬色情的诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。

第二款：有关人体生理、医学知识的科学著作不是淫秽物品。

第三款：包含有色情内容的有艺术价值的文学、艺术作品不视为淫秽物品。

本模块核验第367条的三项规则：
第一款：具体描绘性行为或者露骨宣扬色情 ∧ 诲淫性的书刊、影片、录像带、录音带、图片及其他载体 → 淫秽物品；
第二款：有关人体生理、医学知识的科学著作 ∧ 科学著作属性 → 不是淫秽物品；
第三款：文学、艺术作品 ∧ 有艺术价值 ∧ 包含有色情内容 → 不视为淫秽物品。
“具体描绘性行为或者露骨宣扬色情”“诲淫性”“有关人体生理、医学知识”“有艺术价值”的认定，第363条至第366条各罪的构成要件与量刑，不在本模型。

本模块不认定立法缺陷。“具体描绘性行为或者露骨宣扬色情”“诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品”
“有关人体生理、医学知识的科学著作”“有艺术价值的文学、艺术作品”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPornographyDefinition

open CnLaw CnLaw.Organization

/-! ## 一、第367条第一款：淫秽物品的定义 -/

@[legal_model] structure PornographyDefinitionFacts where
  /-- 具体描绘性行为或者露骨宣扬色情。 -/
  depictsSexOrLewdlyPromotesPornography : FactStatus
  /-- 诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。 -/
  isLewdBookFilmTapePictureOrOther : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art367ParagraphOneDefinition :
    LegalModel (PornographyDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 367 "1"
       "本法所称淫秽物品，是指具体描绘性行为或者露骨宣扬色情的诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。"
     methods := [.literal]
     conclusion := "具体描绘性行为或者露骨宣扬色情 ∧ 诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品的，属于第367条第一款淫秽物品；二要件之一不成立的不属于。"
     scopeNote := "只核第367条第一款淫秽物品的定义：“具体描绘性行为或者露骨宣扬色情”“诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具体描绘性行为或者露骨宣扬色情，是否属于诲淫性的书刊、影片、录像带、录音带、图片及其他淫秽物品。"] },
   fun f => f.depictsSexOrLewdlyPromotesPornography.and f.isLewdBookFilmTapePictureOrOther⟩

theorem art367_paragraph_one_definition_iff (f : PornographyDefinitionFacts) :
    art367ParagraphOneDefinition.expected f = .established ↔
      f.depictsSexOrLewdlyPromotesPornography = .established ∧
        f.isLewdBookFilmTapePictureOrOther = .established := by
  unfold art367ParagraphOneDefinition
  simp only [FactStatus.and_eq_established_iff]

theorem art367_paragraph_one_definition_negated_iff (f : PornographyDefinitionFacts) :
    art367ParagraphOneDefinition.expected f = .negated ↔
      f.depictsSexOrLewdlyPromotesPornography = .negated ∨
        f.isLewdBookFilmTapePictureOrOther = .negated := by
  unfold art367ParagraphOneDefinition
  simp only [FactStatus.and_eq_negated_iff]

theorem art367_paragraph_one_definition_edges :
    art367ParagraphOneDefinition.expected ⟨.established, .established⟩ = .established ∧
    art367ParagraphOneDefinition.expected ⟨.negated, .established⟩ = .negated ∧
    art367ParagraphOneDefinition.expected ⟨.established, .negated⟩ = .negated ∧
    art367ParagraphOneDefinition.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第367条第二款：有关人体生理、医学知识的科学著作不是淫秽物品 -/

@[legal_model] structure ScientificWorkExemptionFacts where
  /-- 有关人体生理、医学知识。 -/
  concernsHumanPhysiologyOrMedicine : FactStatus
  /-- 科学著作。 -/
  isScientificWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art367ParagraphTwoExemption :
    LegalModel (ScientificWorkExemptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 367 "2"
       "有关人体生理、医学知识的科学著作不是淫秽物品。"
     methods := [.literal]
     conclusion := "有关人体生理、医学知识 ∧ 科学著作的，第367条第二款规定不是淫秽物品；二要件之一不成立的不适用本款规定。"
     scopeNote := "只核第367条第二款“不是淫秽物品”的要件：“有关人体生理、医学知识”“科学著作”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关人体生理、医学知识，是否科学著作。"] },
   fun f => f.concernsHumanPhysiologyOrMedicine.and f.isScientificWork⟩

theorem art367_paragraph_two_exemption_iff (f : ScientificWorkExemptionFacts) :
    art367ParagraphTwoExemption.expected f = .established ↔
      f.concernsHumanPhysiologyOrMedicine = .established ∧
        f.isScientificWork = .established := by
  unfold art367ParagraphTwoExemption
  simp only [FactStatus.and_eq_established_iff]

theorem art367_paragraph_two_exemption_negated_iff (f : ScientificWorkExemptionFacts) :
    art367ParagraphTwoExemption.expected f = .negated ↔
      f.concernsHumanPhysiologyOrMedicine = .negated ∨ f.isScientificWork = .negated := by
  unfold art367ParagraphTwoExemption
  simp only [FactStatus.and_eq_negated_iff]

theorem art367_paragraph_two_exemption_edges :
    art367ParagraphTwoExemption.expected ⟨.established, .established⟩ = .established ∧
    art367ParagraphTwoExemption.expected ⟨.negated, .established⟩ = .negated ∧
    art367ParagraphTwoExemption.expected ⟨.established, .negated⟩ = .negated ∧
    art367ParagraphTwoExemption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第367条第三款：有艺术价值的文学、艺术作品不视为淫秽物品 -/

@[legal_model] structure ArtisticWorkExemptionFacts where
  /-- 文学、艺术作品。 -/
  isLiteraryOrArtisticWork : FactStatus
  /-- 有艺术价值。 -/
  hasArtisticValue : FactStatus
  /-- 包含有色情内容。 -/
  containsPornographicContent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art367ParagraphThreeExemption :
    LegalModel (ArtisticWorkExemptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 367 "3"
       "包含有色情内容的有艺术价值的文学、艺术作品不视为淫秽物品。"
     methods := [.literal]
     conclusion := "文学、艺术作品 ∧ 有艺术价值 ∧ 包含有色情内容的，第367条第三款规定不视为淫秽物品；三要件之一不成立的不适用本款规定。"
     scopeNote := "只核第367条第三款“不视为淫秽物品”的要件：“文学、艺术作品”“有艺术价值”“包含有色情内容”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否文学、艺术作品，是否有艺术价值，是否包含有色情内容。"] },
   fun f =>
     (f.isLiteraryOrArtisticWork.and f.hasArtisticValue).and
       f.containsPornographicContent⟩

theorem art367_paragraph_three_exemption_iff (f : ArtisticWorkExemptionFacts) :
    art367ParagraphThreeExemption.expected f = .established ↔
      (f.isLiteraryOrArtisticWork = .established ∧
        f.hasArtisticValue = .established ∧
        f.containsPornographicContent = .established) := by
  unfold art367ParagraphThreeExemption
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art367_paragraph_three_exemption_negated_iff (f : ArtisticWorkExemptionFacts) :
    art367ParagraphThreeExemption.expected f = .negated ↔
      (f.isLiteraryOrArtisticWork = .negated ∨
        f.hasArtisticValue = .negated ∨
        f.containsPornographicContent = .negated) := by
  unfold art367ParagraphThreeExemption
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art367_paragraph_three_exemption_edges :
    art367ParagraphThreeExemption.expected ⟨.established, .established, .established⟩ = .established ∧
    art367ParagraphThreeExemption.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art367ParagraphThreeExemption.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art367ParagraphThreeExemption.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art367ParagraphThreeExemption.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art367ParagraphThreeExemption.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art367ParagraphOneDefinition.reading.source.provision.article.base,
        art367ParagraphOneDefinition.reading.source.provision.paragraph),
      (art367ParagraphTwoExemption.reading.source.provision.article.base,
        art367ParagraphTwoExemption.reading.source.provision.paragraph),
      (art367ParagraphThreeExemption.reading.source.provision.article.base,
        art367ParagraphThreeExemption.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(367, "1"), (367, "2"), (367, "3")] := rfl

end CnLaw.Semantics.CriminalPornographyDefinition
