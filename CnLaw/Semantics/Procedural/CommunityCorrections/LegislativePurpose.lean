import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第一条：立法目的

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第一条：

为了推进和规范社区矫正工作，保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，提高教育矫正质量，促进社区矫正对象顺利融入社会，预防和减少犯罪，根据宪法，制定本法。

本模块核验第1条的立法目的组合：推进和规范社区矫正工作 ∧ 保障刑事判决、刑事裁定和暂予监外执行决定的正确执行 ∧ 提高教育矫正质量 ∧ 促进社区矫正对象顺利融入社会 ∧ 预防和减少犯罪 → 第1条立法目的组合成立。
“推进和规范社区矫正工作”“刑事判决、刑事裁定和暂予监外执行决定的正确执行”“教育矫正质量”“顺利融入社会”“预防和减少犯罪”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.LegislativePurpose

open CnLaw CnLaw.Organization

@[legal_model] structure LegislativePurposeFacts where
  /-- 推进和规范社区矫正工作。 -/
  advancesAndStandardizesCommunityCorrection : FactStatus
  /-- 保障刑事判决、刑事裁定和暂予监外执行决定的正确执行。 -/
  ensuresCorrectExecutionOfDecisions : FactStatus
  /-- 提高教育矫正质量。 -/
  improvesQualityOfEducationAndCorrection : FactStatus
  /-- 促进社区矫正对象顺利融入社会。 -/
  promotesSmoothReintegration : FactStatus
  /-- 预防和减少犯罪。 -/
  preventsAndReducesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LegislativePurpose :
    LegalModel (LegislativePurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 1 "1"
       "为了推进和规范社区矫正工作，保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，提高教育矫正质量，促进社区矫正对象顺利融入社会，预防和减少犯罪，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "推进和规范社区矫正工作 ∧ 保障刑事判决、刑事裁定和暂予监外执行决定的正确执行 ∧ 提高教育矫正质量 ∧ 促进社区矫正对象顺利融入社会 ∧ 预防和减少犯罪的，第1条立法目的组合成立；五要件之一不成立的不成立。"
     scopeNote := "只核第1条立法目的组合的五要件：“推进和规范社区矫正工作”“刑事判决、刑事裁定和暂予监外执行决定的正确执行”“教育矫正质量”“顺利融入社会”“预防和减少犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否推进和规范社区矫正工作，是否保障刑事判决、刑事裁定和暂予监外执行决定的正确执行，是否提高教育矫正质量，是否促进社区矫正对象顺利融入社会，是否预防和减少犯罪。"] },
   fun f =>
     ((((f.advancesAndStandardizesCommunityCorrection.and
         f.ensuresCorrectExecutionOfDecisions).and
        f.improvesQualityOfEducationAndCorrection).and
       f.promotesSmoothReintegration).and
      f.preventsAndReducesCrime)⟩

theorem art1_legislative_purpose_iff (f : LegislativePurposeFacts) :
    art1LegislativePurpose.expected f = .established ↔
      (f.advancesAndStandardizesCommunityCorrection = .established ∧
        f.ensuresCorrectExecutionOfDecisions = .established ∧
        f.improvesQualityOfEducationAndCorrection = .established ∧
        f.promotesSmoothReintegration = .established ∧
        f.preventsAndReducesCrime = .established) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_legislative_purpose_negated_iff (f : LegislativePurposeFacts) :
    art1LegislativePurpose.expected f = .negated ↔
      (f.advancesAndStandardizesCommunityCorrection = .negated ∨
        f.ensuresCorrectExecutionOfDecisions = .negated ∨
        f.improvesQualityOfEducationAndCorrection = .negated ∨
        f.promotesSmoothReintegration = .negated ∨
        f.preventsAndReducesCrime = .negated) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_legislative_purpose_edges :
    art1LegislativePurpose.expected
      ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1LegislativePurpose.expected
      ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected
      ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected
      ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1LegislativePurpose.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1LegislativePurpose.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1LegislativePurpose.reading.source.provision.article.base,
        art1LegislativePurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.LegislativePurpose
