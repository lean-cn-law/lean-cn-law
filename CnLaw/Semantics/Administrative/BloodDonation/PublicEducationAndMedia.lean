import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第五条：献血宣传教育与新闻媒介公益宣传

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第五条：

各级人民政府采取措施广泛宣传献血的意义，普及献血的科学知识，开展预防和控制经血液途径传播的疾病的教育。

新闻媒介应当开展献血的社会公益性宣传。

本模块分款核验第5条：
- 第1款：各级政府采取措施 ∧ 广泛宣传意义 ∧ 普及科学知识 ∧ 开展预防控制经血液途径传播疾病教育 → 第1款要求成立。
- 第2款：新闻媒介 ∧ 开展献血社会公益性宣传 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 5, "1"⟩
  quotation := "各级人民政府采取措施广泛宣传献血的意义，普及献血的科学知识，开展预防和控制经血液途径传播的疾病的教育。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 5, "2"⟩
  quotation := "新闻媒介应当开展献血的社会公益性宣传。"

@[legal_model] structure PublicEducationFacts where
  /-- 各级人民政府采取措施。 -/
  governmentsAtAllLevelsTakeMeasures : FactStatus
  /-- 广泛宣传献血的意义。 -/
  widelyPublicizesSignificanceOfBloodDonation : FactStatus
  /-- 普及献血的科学知识。 -/
  popularizesScientificKnowledgeOfBloodDonation : FactStatus
  /-- 开展预防和控制经血液途径传播的疾病的教育。 -/
  educatesOnPreventingBloodborneDiseases : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5PublicEducation :
    LegalModel (PublicEducationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "各级人民政府采取措施 ∧ 广泛宣传献血意义 ∧ 普及献血科学知识 ∧ 开展预防控制经血液途径传播疾病教育的，第5条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第5条第1款四要件：政府措施、宣传、知识普及与疾病教育的认定由外部事实或有权解释核定。"
     externalFacts := ["各级人民政府是否采取措施，是否广泛宣传献血意义，是否普及献血科学知识，是否开展预防和控制经血液途径传播疾病的教育。"] },
   fun f =>
     ((f.governmentsAtAllLevelsTakeMeasures.and f.widelyPublicizesSignificanceOfBloodDonation).and
        f.popularizesScientificKnowledgeOfBloodDonation).and
        f.educatesOnPreventingBloodborneDiseases⟩

theorem art5_public_education_iff (f : PublicEducationFacts) :
    art5PublicEducation.expected f = .established ↔
      (f.governmentsAtAllLevelsTakeMeasures = .established ∧
        f.widelyPublicizesSignificanceOfBloodDonation = .established ∧
        f.popularizesScientificKnowledgeOfBloodDonation = .established ∧
        f.educatesOnPreventingBloodborneDiseases = .established) := by
  unfold art5PublicEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_public_education_negated_iff (f : PublicEducationFacts) :
    art5PublicEducation.expected f = .negated ↔
      (f.governmentsAtAllLevelsTakeMeasures = .negated ∨
        f.widelyPublicizesSignificanceOfBloodDonation = .negated ∨
        f.popularizesScientificKnowledgeOfBloodDonation = .negated ∨
        f.educatesOnPreventingBloodborneDiseases = .negated) := by
  unfold art5PublicEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_public_education_edges :
    art5PublicEducation.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art5PublicEducation.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art5PublicEducation.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art5PublicEducation.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art5PublicEducation.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art5PublicEducation.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure MediaPublicityFacts where
  /-- 新闻媒介。 -/
  newsMedia : FactStatus
  /-- 开展献血的社会公益性宣传。 -/
  conductsPublicInterestBloodDonationPublicity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5MediaPublicity :
    LegalModel (MediaPublicityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "新闻媒介 ∧ 开展献血社会公益性宣传的，第5条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第5条第2款两要件：新闻媒介与公益性宣传的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为新闻媒介，是否开展献血的社会公益性宣传。"] },
   fun f =>
     f.newsMedia.and f.conductsPublicInterestBloodDonationPublicity⟩

theorem art5_media_publicity_iff (f : MediaPublicityFacts) :
    art5MediaPublicity.expected f = .established ↔
      (f.newsMedia = .established ∧
        f.conductsPublicInterestBloodDonationPublicity = .established) := by
  unfold art5MediaPublicity
  simp only [FactStatus.and_eq_established_iff]

theorem art5_media_publicity_negated_iff (f : MediaPublicityFacts) :
    art5MediaPublicity.expected f = .negated ↔
      (f.newsMedia = .negated ∨
        f.conductsPublicInterestBloodDonationPublicity = .negated) := by
  unfold art5MediaPublicity
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_media_publicity_edges :
    art5MediaPublicity.expected ⟨.established, .established⟩ = .established ∧
    art5MediaPublicity.expected ⟨.negated, .established⟩ = .negated ∧
    art5MediaPublicity.expected ⟨.established, .negated⟩ = .negated ∧
    art5MediaPublicity.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5PublicEducation.reading.source.provision.article.base,
        art5PublicEducation.reading.source.provision.paragraph),
     (art5MediaPublicity.reading.source.provision.article.base,
        art5MediaPublicity.reading.source.provision.paragraph)] =
      [(5, "1"), (5, "2")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia
