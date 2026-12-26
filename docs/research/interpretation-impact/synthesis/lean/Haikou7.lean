import Target7
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil.SME
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Qualification

/- Identical statement fields, published award, complaint grounds, actual
   qualification and price treatment are different targets. No assertion
   that a named firm failed a check. Nat amounts below are fen. -/
namespace S7.Haikou
open RuleGauge.Route RuleGauge.Party RuleGauge.Fulfil
open S7.System

structure Address where
  purchase : String
  packageNo : Nat
  party : String
  roundId : Nat
  deriving DecidableEq, Repr

-- A slot means the form addressed to this bidder on this package.
-- It does not mean that each of its reported facts was independently
-- investigated. One local report covers several subfields.
def addressed (a b : Address) (usable : Bool) := decide (a = b) && usable
def forms (licence statement extra : Bool) : Evidence :=
  ⟨licence,statement,statement,statement,statement,statement,statement,extra⟩
theorem formGate (a b : Address) (usable licence special extra : Bool) :
    (forms licence (addressed a b usable) extra).present special = true ↔
      a = b ∧ usable = true ∧ licence = true ∧ (special = false ∨ extra = true) := by
  by_cases eq : a = b <;> cases special <;>
    simp [Evidence.present,forms,addressed,eq] <;> grind

-- This is admission in the upstream model on INSTANTIATED inputs.
-- The tender's separate on-site inquiry is not an output of admittedAt.
theorem modelGate (s : Supplier) (anchor : Nat) (rs : List RuleGauge.Party.Record)
    (a b : Address) (usable licence special extra meets : Bool) :
    admittedAt s anchor rs (forms licence (addressed a b usable) extra) special meets =
      some true ↔
    (a = b ∧ usable = true ∧ licence = true ∧ (special = false ∨ extra = true)) ∧
      (special = false ∨ meets = true) ∧ qualifiedAt s anchor rs = some true := by
  rw [← formGate]
  unfold admittedAt
  cases t : (forms licence (addressed a b usable) extra).present special <;>
    cases special <;> cases meets <;> simp_all

theorem badRecord (s : Supplier) (anchor : Nat) (rs : List RuleGauge.Party.Record)
    (a : Address) (special : Bool) (x : recordStatus anchor rs = some false) :
    admittedAt s anchor rs (forms true (addressed a a true) true) special true = some false :=
  declaration_not_proof _ _ _ _ _ _ x

def ready : Supplier :=
  ⟨1,1,[],false,true,true,true,true,true,true,true,true,none,[]⟩
theorem equalFormsOppositeInputs :
    let doc := forms true true true
    doc.present true = true ∧
      admittedAt ready 20241211 [] doc true true = some true ∧
      admittedAt {ready with tax := false} 20241211 [] doc true true = some false ∧
      admittedAt ready 20241211 [] doc true false = some false := by decide

-- A self report of 'small' alone does not determine the goods condition.
def part (mark : Bool) : Supply := ⟨.goods,.small,true,mark,false,false⟩
theorem singleCause (mark : Bool) :
    eligibleBundle [part mark] true = mark := by cases mark <;> rfl
theorem mixture (xs : List Supply) (m : Supply) (size : m.size = .medium) :
    eligibleBundle (m::xs) true = false :=
  mixed_goods_no_micro _ m (by simp) size
theorem unknownMaker :
    (part true).size = (part false).size ∧
    eligibleBundle [part true] true ≠ eligibleBundle [part false] true ∧
    benefitRange .goods 20241118 false true false false = .priceDeduction 10 20 ∧
    benefitRange .goods 20241118 true true false false = .unavailable := by
  rw [singleCause,singleCause]
  decide

-- The two indexed versions of the recommendation PDF are one byte
-- stream. Equal extracted assertions alone need not have this property.
def clone (E : Type) (a b : E) := fun i => i = a ∨ i = b
theorem shared {J E : Type} (root : E → J) (a b : E) (same : root a = root b) :
    ∃ j, ∀ e, clone E a b e → root e = j := by
  refine ⟨root b,?_⟩
  rintro i (rfl|rfl)
  · exact same
  · rfl
theorem separate {J E : Type} (root : E → J) (a b : E) (ne : root a ≠ root b) :
    ¬ ∃ j, ∀ e, clone E a b e → root e = j := by
  rintro ⟨j,h⟩
  exact ne ((h a (.inl rfl)).trans (h b (.inr rfl)).symm)

-- Reading invoice prices does not give a new event date or reason.
def detailed : List (Nat × Nat) :=
  [(1,60000000),(1,29000000),(1,1300000),(1,7500000),(1,10500000),
   (1,200000),(1,5500000),(1,37300000),(2,1300000),(2,6000000),
   (2,50000),(1,4500000)]
def bill (xs : List (Nat × Nat)) := (xs.map (fun p => p.1 * p.2)).sum
theorem checkedPrices :
    detailed.length = 12 ∧ bill detailed = 170500000 ∧
    bill [(1,182680000)] = 182680000 ∧
    182680000 - bill detailed = 12180000 ∧
    170500000 * 90 = 153450000 * 100 ∧
    182680000 ≤ (183340000 : Nat) := by decide

-- Project-number equality and identical order cannot identify the
-- recipient of the declaration.
def oldKey : Address := ⟨"HNRW-ZFGK2024089-4",24,"prior",1⟩
def second : Address := {oldKey with party := "next"}
def otherLot : Address := {oldKey with packageNo := 14}
theorem addresses :
    oldKey.purchase = second.purchase ∧
    addressed oldKey oldKey true = true ∧
    addressed oldKey second true = false ∧
    addressed oldKey otherLot true = false := by decide

end S7.Haikou
