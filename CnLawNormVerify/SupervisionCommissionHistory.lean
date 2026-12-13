import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.SupervisionCommissions

/-! 2018年宪法修正案第52条的局部条号沿革。旧版以外部版本地址标注；
2018年版另从全国抽取数据回读。法源、手工核对范围及未决问题见专题说明。 -/
namespace NormSemanticsPilot.SupervisionCommissionHistory

open CnLaw CnLaw.Semantics.Constitution.SupervisionCommissions

-- An empty predecessor lookup also succeeds when the addition record is missing.
example : ⟨[], [firstParagraph after2018 124]⟩ ∈ amendment.changes := by decide

-- An empty predecessor lookup also succeeds when the addition record is missing.
example : ⟨[], [firstParagraph after2018 124]⟩ ∈ amendment.changes := by decide

private def sourceText (article : Nat) (path : String) : Option String :=
  match lookup ⟨"cn_01_001", "2018-03-11", ⟨article, 0⟩, path⟩ constitution with
  | .found [r] => some r.quote
  | _ => none

-- 路径 "7" 是全国数据的定位键，包含逐项拆分的列表行。
example : sourceText 124 "1" = some "中华人民共和国设立国家监察委员会和地方各级监察委员会。" ∧
    sourceText 124 "7" = some "监察委员会的组织和职权由法律规定。" ∧
    sourceText 129 "1" = some "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

example : sourceText 124 "6" = some
    "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example : ¬ directorTermWithinArt124 .national 5 5 3 ∧ directorTermWithinArt124 .local 5 5 3 := by
  rw [nationalTerm_iff, localTerm_iff]
  decide

end NormSemanticsPilot.SupervisionCommissionHistory
