import Discover
import Models

namespace Cross
open Discover CnLaw.Semantics
structure Row where
  xs : List Nat
  rawKey : List Nat
  alignedKey : List Nat
  raw : Bool
  aligned : Bool
  goal : Bool
  basis : Bool × Bool
  deriving DecidableEq, Repr

def bit (a : Bool) : Nat := if a then 1 else 0
def flags := [false,true]

section
open CnLaw.AdministrativeJudgment
def admin (light actual harm : Bool) : Row :=
  let proc : Procedure := ⟨if light then .slightDelay else .nonMinor,
    if actual then .otherActual else .none⟩
  let k := [bit light, bit actual, bit harm]
  let ans := judge .annul none ⟨some proc,none,harm⟩ == .unlawfulWithoutAnnulment
  ⟨k,k,k,ans,ans,harm || (light && !actual),(harm,light && !actual)⟩

theorem admin_ok (l a h : Bool) : (admin l a h).raw = (admin l a h).goal := by
  cases l <;> cases a <;> cases h <;> decide

def aRows := flags.flatMap fun l => flags.flatMap fun a => flags.map fun h => admin l a h
end

section
open FoodSafetyTenfold
def food (splitRole badFood prod knows excepted : Bool) : Row :=
  let p := badFood && prod && !excepted
  let s := badFood && !prod && knows && !excepted
  let k := [bit badFood,bit prod,bit knows,bit excepted]
  let fs := if splitRole then [bit badFood,bit prod,bit (!prod),bit knows,bit excepted] else k
  let ans := punitiveTriggered ⟨if prod then .producer else .seller,
    badFood,knows,excepted,.tenfoldPrice,some 100,none⟩
  ⟨fs,k,k,ans,ans,p || s,(p,s)⟩

theorem food_ok (b p k e split : Bool) :
    (food split b p k e).raw = (food split b p k e).goal := by
  cases b <;> cases p <;> cases k <;> cases e <;> cases split <;> decide

def fRows (split : Bool) := flags.flatMap fun b => flags.flatMap fun p =>
  flags.flatMap fun k => flags.map fun e => food split b p k e
end

section
open WorkInjuryFortyEightHours
def work (duty : Bool) (route d lag : Nat) : Row :=
  let m := if route == 0 then none else some d
  let t := if route == 2 then d - lag else d
  let n := if route == 0 then none else some t
  let code := fun (x : Option Nat) => [bit duty, x.elim 0 Nat.succ]
  let call := fun x => deemedSuddenIllness .suddenIllness ⟨duty,true,x⟩
  let direct := duty && (route == 1)
  let rescued := duty && (route == 2) && decide (d ≤ lag + 2880)
  ⟨[bit duty,route,d,lag],code m,code n,call m,call n,direct || rescued,(direct,rescued)⟩

theorem corrected (d lag : Nat) (onset : lag ≤ d) (duty : Bool) :
    (work duty 2 d lag).aligned = (work duty 2 d lag).goal := by
  cases duty
  · rfl
  · simp [work,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes]
    omega

theorem discrepancy (d lag : Nat) :
    (work true 2 d lag).raw ≠ (work true 2 d lag).goal ↔
      2880 < d ∧ d ≤ lag + 2880 := by
  by_cases a : d ≤ 2880
  · have b : d ≤ lag + 2880 := by omega
    simp [work,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes,a,b]
  · have gt : 2880 < d := by omega
    simp [work,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes,a,gt]

theorem no_clock_decoder (d : Nat) (lo hi : Nat) (a : lo + 2880 < d)
    (b : d ≤ hi + 2880) (possible : hi ≤ d) :
    ¬ ∃ decode : List Nat → Bool, ∀ g, g ≤ d →
      decode (work true 2 d g).rawKey = (work true 2 d g).goal := by
  rintro ⟨decode,h⟩
  have eq := (h lo (by omega)).symm.trans (h hi possible)
  simp [work] at eq
  omega

theorem static_routes (duty : Bool) :
    (work duty 0 0 0).aligned = (work duty 0 0 0).goal ∧
    (work duty 1 0 0).aligned = (work duty 1 0 0).goal := by
  cases duty <;> decide

def wRows := flags.flatMap fun h =>
  [work h 0 0 0,work h 1 0 0] ++
    [2879,2880,2881,2882].flatMap fun d => [0,1,2].map fun g => work h 2 d g
end

-- Hamming distance in this catalogue, not money or edit distance in prose.
def field (r : Row) (i : Nat) := r.xs[i]?.getD 0
def dist (p : Row × Row) :=
  ((List.range p.1.xs.length).filter fun i => field p.1 i != field p.2 i).length

def items (ws : List Row) (width : Nat) :=
  generate ws field (List.range width) Row.goal dist

theorem role_joint :
    let ws := fRows true
    let k := observe field [0,3,4]
    (∀ x ∈ ws, ∀ y ∈ ws, dist (x,y) ≤ 1 → k x = k y → x.goal = y.goal) ∧
    ¬sameOn ws k Row.goal := by
  intro ws k
  constructor
  · intro x hx y hy d eq
    have role : ∀ t ∈ ws, t.xs.length = 5 ∧
        field t 2 = 1 - field t 1 ∧ field t 1 ≤ 1 ∧
        t.goal = ((field t 0 == 1) && ((field t 1 == 1) || (field t 3 == 1)) && (field t 4 == 0)) := by
      decide
    obtain ⟨len,comp,hx1,gx⟩ := role x hx
    obtain ⟨_,comp',hy1,gy⟩ := role y hy
    simp [k,observe] at eq
    obtain ⟨e0,e3,e4⟩ := eq
    have er : field x 1 = field y 1 := by
      apply Classical.byContradiction
      intro diff
      have diff2 : field x 2 ≠ field y 2 := by omega
      change ((List.range x.xs.length).filter fun i => field x i != field y i).length ≤ 1 at d
      have r : List.range 5 = [0,1,2,3,4] := by decide
      rw [len,r] at d
      simp [e0,e3,e4,diff,diff2] at d
    rw [gx,gy,er,e0,e3,e4]
  · intro h
    exact Bool.noConfusion (show false = true from
      h (food true true false false false) (by decide)
        (food true true true false false) (by decide) rfl)

def witness : Option (Row × Row) → String
  | none => "-"
  | some (x,y) => s!"{x.xs}|{y.xs}|{dist (x,y)}"

def emit (tag : String) (ws : List Row) (width : Nat) : IO Unit := do
  for r in ws do
    IO.println s!"R|{tag}|{r.xs}|{r.rawKey}|{r.alignedKey}|{bit r.raw}|{bit r.aligned}|{bit r.goal}|{[bit r.basis.1,bit r.basis.2]}"
  for (s,a) in items ws width do
    IO.println s!"S|{tag}|{s}|{witness a}"
  IO.println s!"P|{tag}|raw|{witness (search ws Row.rawKey Row.goal dist)}"
  IO.println s!"P|{tag}|aligned|{witness (search ws Row.alignedKey Row.goal dist)}"
  IO.println s!"P|{tag}|basis|{witness (search ws Row.aligned Row.basis dist)}"

end Cross
open Cross
def main : IO Unit := do
  emit "A" aRows 3
  emit "F" (fRows false) 4
  emit "F2" (fRows true) 5
  emit "W" wRows 4

#print axioms Cross.admin_ok
#print axioms Cross.food_ok
#print axioms Cross.corrected
#print axioms Cross.discrepancy
#print axioms Cross.no_clock_decoder
#print axioms Cross.static_routes
#print axioms Cross.role_joint
