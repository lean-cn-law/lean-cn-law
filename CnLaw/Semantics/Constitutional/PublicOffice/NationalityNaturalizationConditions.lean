import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第七条：外国人加入中国国籍的条件

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第七条：

外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：

一、中国人的近亲属；

二、定居在中国的；

三、有其它正当理由。

本模块核验第7条：外国人或无国籍人 ∧ 愿意遵守中国宪法和法律 ∧ 具有下列三条件之一（中国人的近亲属／定居在中国／有其它正当理由）∧ 申请获得批准 → 第7条要求成立。
各项条件的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityNaturalizationConditionsFacts where
  /-- 外国人或无国籍人。 -/
  foreignerOrStatelessPerson : FactStatus
  /-- 愿意遵守中国宪法和法律。 -/
  willingToComplyWithPRCConstitutionAndLaws : FactStatus
  /-- 具有第7条列举三条件之一：中国人的近亲属／定居在中国的／有其它正当理由。 -/
  hasOneOfArticle7ListedConditions : FactStatus
  /-- 经申请批准加入中国国籍。 -/
  naturalizationApplicationApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7NaturalizationConditions :
    LegalModel (NationalityNaturalizationConditionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 7 "1"
       "外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：\n一、中国人的近亲属；\n二、定居在中国的；\n三、有其它正当理由。"
     methods := [.literal]
     conclusion := "外国人或无国籍人 ∧ 愿意遵守中国宪法和法律 ∧ 具有第7条列举三条件之一 ∧ 经申请批准加入中国国籍的，第7条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第7条四要件：三条件作为“之一”整体核定；外国人身份、遵守意愿、亲属或定居等条件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国人或无国籍人，是否愿意遵守中国宪法和法律，是否具有中国人的近亲属或定居在中国或有其它正当理由之一，是否经申请批准加入中国国籍。"] },
   fun f =>
     ((f.foreignerOrStatelessPerson.and
        f.willingToComplyWithPRCConstitutionAndLaws).and
        f.hasOneOfArticle7ListedConditions).and
        f.naturalizationApplicationApproved⟩

theorem art7_naturalization_conditions_iff (f : NationalityNaturalizationConditionsFacts) :
    art7NaturalizationConditions.expected f = .established ↔
      (f.foreignerOrStatelessPerson = .established ∧
        f.willingToComplyWithPRCConstitutionAndLaws = .established ∧
        f.hasOneOfArticle7ListedConditions = .established ∧
        f.naturalizationApplicationApproved = .established) := by
  unfold art7NaturalizationConditions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_naturalization_conditions_negated_iff (f : NationalityNaturalizationConditionsFacts) :
    art7NaturalizationConditions.expected f = .negated ↔
      (f.foreignerOrStatelessPerson = .negated ∨
        f.willingToComplyWithPRCConstitutionAndLaws = .negated ∨
        f.hasOneOfArticle7ListedConditions = .negated ∨
        f.naturalizationApplicationApproved = .negated) := by
  unfold art7NaturalizationConditions
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_naturalization_conditions_edges :
    art7NaturalizationConditions.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art7NaturalizationConditions.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art7NaturalizationConditions.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art7NaturalizationConditions.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art7NaturalizationConditions.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art7NaturalizationConditions.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7NaturalizationConditions.reading.source.provision.article.base,
        art7NaturalizationConditions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions
