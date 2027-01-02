import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百一十一条：单位犯本节之罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百一十一条：

单位犯本节第二百零一条、第二百零三条、第二百零四条、第二百零七条、第二百零八条、第二百零九条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

本模块核验第211条单位犯本节所列之罪的要件：单位 ∧ 犯本节第201、203、204、207、208、209条规定之罪之一的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照各该条的规定处罚。
各该条（第201、203、204、207、208、209条）的构成要件与法定刑、直接负责的主管人员和其他直接责任人员的具体认定，不在本模型。

本模块不认定立法缺陷。“单位”“本节第201、203、204、207、208、209条规定之罪”“直接负责的主管人员和其他直接责任人员”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnitTaxCrimes

open CnLaw CnLaw.Organization

/-! ## 第211条：单位犯本节之罪的要件 -/

@[legal_model] structure UnitTaxCrimesFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯本节第201、203、204、207、208、209条规定之罪之一。 -/
  commitsListedCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art211UnitCrimes :
    LegalModel (UnitTaxCrimesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 211 "1"
       "单位犯本节第二百零一条、第二百零三条、第二百零四条、第二百零七条、第二百零八条、第二百零九条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"
     methods := [.literal]
     conclusion := "单位 ∧ 犯本节第201、203、204、207、208、209条规定之罪之一的，第211条对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照各该条的规定处罚；二要件之一不成立的不成立。"
     scopeNote := "只核第211条单位犯本节之罪的要件：“单位”“本节第201、203、204、207、208、209条规定之罪”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定；各该条的构成要件与法定刑不在本模型。"
     externalFacts := ["是否单位，是否犯本节第201、203、204、207、208、209条规定之罪之一。"] },
   fun f => f.isUnit.and f.commitsListedCrime⟩

theorem art211_unit_crimes_iff (f : UnitTaxCrimesFacts) :
    art211UnitCrimes.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsListedCrime = .established := by
  unfold art211UnitCrimes
  simp only [FactStatus.and_eq_established_iff]

theorem art211_unit_crimes_negated_iff (f : UnitTaxCrimesFacts) :
    art211UnitCrimes.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsListedCrime = .negated := by
  unfold art211UnitCrimes
  simp only [FactStatus.and_eq_negated_iff]

theorem art211_unit_crimes_edges :
    art211UnitCrimes.expected ⟨.established, .established⟩ = .established ∧
    art211UnitCrimes.expected ⟨.negated, .established⟩ = .negated ∧
    art211UnitCrimes.expected ⟨.established, .negated⟩ = .negated ∧
    art211UnitCrimes.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art211UnitCrimes.reading.source.provision.article.base,
        art211UnitCrimes.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(211, "1")] := rfl

end CnLaw.Semantics.CriminalUnitTaxCrimes
