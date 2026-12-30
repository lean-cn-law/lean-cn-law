import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十六条：本节单位犯罪的处罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百六十六条：

单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

本模块按「适用条件 → 双罚后果」分别核验第366条对第363条、第364条、第365条之罪的单位犯罪适用：
适用条件为“单位 ∧ 犯第363条（或第364条、第365条）规定之罪”；
后果为“对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚”。

本模块不认定立法缺陷。第363条、第364条、第365条各自的构成要件与法定刑不在本模块重复建模；
“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。
-/

namespace CnLaw.Semantics.CriminalUnitCrimesSection363To365

open CnLaw CnLaw.Organization

/-! ## 一、第366条：单位犯第363条规定之罪 -/

@[legal_model] structure UnitCrime363Facts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第363条规定之罪。 -/
  commitsArticle363Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art366UnitCrime363 :
    LegalModel (UnitCrime363Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 366 "1"
       "单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
         "以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的",
         .relatedProvision,
         "第363条第1款规定以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品之罪，属第366条“本节第三百六十三条规定之罪”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位犯第363条规定之罪的，第366条成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第363条的规定处罚。"
     scopeNote := "只核第366条对第363条之罪的单位犯罪适用：单位 ∧ 犯第363条规定之罪；第363条本身的构成要件与法定刑不在本模块，“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第363条规定之罪。"] },
   fun f => f.isUnit.and f.commitsArticle363Crime⟩

theorem art366_unit_crime_363_iff (f : UnitCrime363Facts) :
    art366UnitCrime363.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsArticle363Crime = .established := by
  unfold art366UnitCrime363
  simp only [FactStatus.and_eq_established_iff]

theorem art366_unit_crime_363_negated_iff (f : UnitCrime363Facts) :
    art366UnitCrime363.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsArticle363Crime = .negated := by
  unfold art366UnitCrime363
  simp only [FactStatus.and_eq_negated_iff]

theorem art366_unit_crime_363_edges :
    art366UnitCrime363.expected ⟨.established, .established⟩ = .established ∧
    art366UnitCrime363.expected ⟨.negated, .established⟩ = .negated ∧
    art366UnitCrime363.expected ⟨.established, .negated⟩ = .negated ∧
    art366UnitCrime363.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第366条：单位犯第364条规定之罪 -/

@[legal_model] structure UnitCrime364Facts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第364条规定之罪。 -/
  commitsArticle364Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art366UnitCrime364 :
    LegalModel (UnitCrime364Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 366 "1"
       "单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "1"
         "传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，情节严重的，处二年以下有期徒刑、拘役或者管制。",
         .relatedProvision,
         "第364条第1款规定传播淫秽物品之罪，属第366条“本节第三百六十四条规定之罪”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位犯第364条规定之罪的，第366条成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第364条的规定处罚。"
     scopeNote := "只核第366条对第364条之罪的单位犯罪适用：单位 ∧ 犯第364条规定之罪；第364条本身的构成要件与法定刑不在本模块，“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第364条规定之罪。"] },
   fun f => f.isUnit.and f.commitsArticle364Crime⟩

theorem art366_unit_crime_364_iff (f : UnitCrime364Facts) :
    art366UnitCrime364.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsArticle364Crime = .established := by
  unfold art366UnitCrime364
  simp only [FactStatus.and_eq_established_iff]

theorem art366_unit_crime_364_negated_iff (f : UnitCrime364Facts) :
    art366UnitCrime364.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsArticle364Crime = .negated := by
  unfold art366UnitCrime364
  simp only [FactStatus.and_eq_negated_iff]

theorem art366_unit_crime_364_edges :
    art366UnitCrime364.expected ⟨.established, .established⟩ = .established ∧
    art366UnitCrime364.expected ⟨.negated, .established⟩ = .negated ∧
    art366UnitCrime364.expected ⟨.established, .negated⟩ = .negated ∧
    art366UnitCrime364.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第366条：单位犯第365条规定之罪 -/

@[legal_model] structure UnitCrime365Facts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第365条规定之罪。 -/
  commitsArticle365Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art366UnitCrime365 :
    LegalModel (UnitCrime365Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 366 "1"
       "单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 365 "1"
         "组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金",
         .relatedProvision,
         "第365条规定组织进行淫秽表演之罪，属第366条“本节第三百六十五条规定之罪”。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位犯第365条规定之罪的，第366条成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第365条的规定处罚。"
     scopeNote := "只核第366条对第365条之罪的单位犯罪适用：单位 ∧ 犯第365条规定之罪；第365条本身的构成要件与法定刑不在本模块，“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第365条规定之罪。"] },
   fun f => f.isUnit.and f.commitsArticle365Crime⟩

theorem art366_unit_crime_365_iff (f : UnitCrime365Facts) :
    art366UnitCrime365.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsArticle365Crime = .established := by
  unfold art366UnitCrime365
  simp only [FactStatus.and_eq_established_iff]

theorem art366_unit_crime_365_negated_iff (f : UnitCrime365Facts) :
    art366UnitCrime365.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsArticle365Crime = .negated := by
  unfold art366UnitCrime365
  simp only [FactStatus.and_eq_negated_iff]

theorem art366_unit_crime_365_edges :
    art366UnitCrime365.expected ⟨.established, .established⟩ = .established ∧
    art366UnitCrime365.expected ⟨.negated, .established⟩ = .negated ∧
    art366UnitCrime365.expected ⟨.established, .negated⟩ = .negated ∧
    art366UnitCrime365.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art366UnitCrime363.reading.source.provision.article.base,
        art366UnitCrime363.reading.source.provision.paragraph),
      (art366UnitCrime364.reading.source.provision.article.base,
        art366UnitCrime364.reading.source.provision.paragraph),
      (art366UnitCrime365.reading.source.provision.article.base,
        art366UnitCrime365.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(366, "1"), (366, "1"), (366, "1")] := rfl

-- 核对辅助法源条号（第363、364、365条），防止辅助法源条文错位。
example : art366UnitCrime363.supporting.map
    (fun s => s.provision.article.base) = [363] := rfl
example : art366UnitCrime364.supporting.map
    (fun s => s.provision.article.base) = [364] := rfl
example : art366UnitCrime365.supporting.map
    (fun s => s.provision.article.base) = [365] := rfl

end CnLaw.Semantics.CriminalUnitCrimesSection363To365
