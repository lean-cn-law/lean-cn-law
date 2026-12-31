import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一条：立法目的与依据（宣示性条款）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第一条：

为了惩罚犯罪，保护人民，根据宪法，结合我国同犯罪作斗争的具体经验及实际情况，制定本法。

本模块为宣示性条款的条目化核验：惩罚犯罪 ∧ 保护人民 ∧ 根据宪法 ∧ 结合我国同犯罪作斗争的具体经验及实际情况 → 第1条规定制定本法的目的与依据要件成立。
本模块不产生具体罪名的定罪处刑后果；第1条与第2条、第3条至第5条及具体条文的衔接由法学解释核定。

本模块不认定立法缺陷。“惩罚犯罪”“保护人民”“根据宪法”“具体经验及实际情况”的解释性认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLegislativePurpose

open CnLaw CnLaw.Organization

/-! ## 第1条：立法目的与依据（宣示性条款）的四要件 -/

@[legal_model] structure LegislativePurposeFacts where
  /-- 惩罚犯罪。 -/
  punishesCrime : FactStatus
  /-- 保护人民。 -/
  protectsPeople : FactStatus
  /-- 根据宪法。 -/
  basedOnConstitution : FactStatus
  /-- 结合我国同犯罪作斗争的具体经验及实际情况。 -/
  combinesConcreteExperienceAndActualConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LegislativePurpose :
    LegalModel (LegislativePurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 1 "1"
       "为了惩罚犯罪，保护人民，根据宪法，结合我国同犯罪作斗争的具体经验及实际情况，制定本法。"
     methods := [.literal]
     conclusion := "惩罚犯罪 ∧ 保护人民 ∧ 根据宪法 ∧ 结合我国同犯罪作斗争的具体经验及实际情况的，第1条规定制定本法的目的与依据要件成立；四要件之一不成立的不成立。"
     scopeNote := "第1条为宣示性立法目的与依据条款，本模型仅核其四项目的与依据的合取，不产生定罪处刑后果；“惩罚犯罪”“保护人民”“根据宪法”“具体经验及实际情况”的解释性认定由外部事实或有权解释核定。"
     externalFacts := ["是否以惩罚犯罪为目的，是否以保护人民为目的，是否根据宪法，是否结合我国同犯罪作斗争的具体经验及实际情况。"] },
   fun f =>
     ((f.punishesCrime.and f.protectsPeople).and f.basedOnConstitution).and
       f.combinesConcreteExperienceAndActualConditions⟩

theorem art1_legislative_purpose_iff (f : LegislativePurposeFacts) :
    art1LegislativePurpose.expected f = .established ↔
      (f.punishesCrime = .established ∧
        f.protectsPeople = .established ∧
        f.basedOnConstitution = .established ∧
        f.combinesConcreteExperienceAndActualConditions = .established) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_legislative_purpose_negated_iff (f : LegislativePurposeFacts) :
    art1LegislativePurpose.expected f = .negated ↔
      (f.punishesCrime = .negated ∨
        f.protectsPeople = .negated ∨
        f.basedOnConstitution = .negated ∨
        f.combinesConcreteExperienceAndActualConditions = .negated) := by
  unfold art1LegislativePurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_legislative_purpose_edges :
    art1LegislativePurpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1LegislativePurpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1LegislativePurpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art1LegislativePurpose.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1LegislativePurpose.reading.source.provision.article.base,
        art1LegislativePurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.CriminalLegislativePurpose
