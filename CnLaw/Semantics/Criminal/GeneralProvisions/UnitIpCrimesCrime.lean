import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十条：单位犯本节侵犯知识产权之罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百二十条：

单位犯本节第二百一十三条至第二百一十九条之一规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照本节各该条的规定处罚。

本模块核验第220条单位犯本节所列之罪的要件：单位 ∧ 犯本节第213条至第219条之一规定之罪之一的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照本节各该条的规定处罚。
本节各该条（第213条至第219条之一）的构成要件与法定刑、直接负责的主管人员和其他直接责任人员的具体认定，不在本模型。

本模块不认定立法缺陷。“单位”“本节第213条至第219条之一规定之罪”“直接负责的主管人员和其他直接责任人员”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnitIpCrimes

open CnLaw CnLaw.Organization

/-! ## 第220条：单位犯本节之罪的要件 -/

@[legal_model] structure UnitIpCrimesFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯本节第213条至第219条之一规定之罪之一。 -/
  commitsListedIpCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art220UnitCrimes :
    LegalModel (UnitIpCrimesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 220 "1"
       "单位犯本节第二百一十三条至第二百一十九条之一规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照本节各该条的规定处罚。"
     methods := [.literal]
     conclusion := "单位 ∧ 犯本节第213条至第219条之一规定之罪之一的，第220条对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照本节各该条的规定处罚；二要件之一不成立的不成立。"
     scopeNote := "只核第220条单位犯本节之罪的要件：“单位”“本节第213条至第219条之一规定之罪”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定；各该条的构成要件与法定刑不在本模型。"
     externalFacts := ["是否单位，是否犯本节第213条至第219条之一规定之罪之一。"] },
   fun f => f.isUnit.and f.commitsListedIpCrime⟩

theorem art220_unit_crimes_iff (f : UnitIpCrimesFacts) :
    art220UnitCrimes.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsListedIpCrime = .established := by
  unfold art220UnitCrimes
  simp only [FactStatus.and_eq_established_iff]

theorem art220_unit_crimes_negated_iff (f : UnitIpCrimesFacts) :
    art220UnitCrimes.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsListedIpCrime = .negated := by
  unfold art220UnitCrimes
  simp only [FactStatus.and_eq_negated_iff]

theorem art220_unit_crimes_edges :
    art220UnitCrimes.expected ⟨.established, .established⟩ = .established ∧
    art220UnitCrimes.expected ⟨.negated, .established⟩ = .negated ∧
    art220UnitCrimes.expected ⟨.established, .negated⟩ = .negated ∧
    art220UnitCrimes.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art220UnitCrimes.reading.source.provision.article.base,
        art220UnitCrimes.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(220, "1")] := rfl

end CnLaw.Semantics.CriminalUnitIpCrimes
