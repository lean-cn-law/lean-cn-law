import Grid
import Procure

namespace S5Panel
open S5 S5Source
structure Item where
  id : String
  deps : List String
  allow : List String
  price : Nat

structure Panel where
  id : String
  rows : List String
  bad : List String
  trigger : List String
  k : Nat
  menu : List Item

def dep (i : String) (e : Item) := e.deps.contains i
def allows (e : Item) (x : String) := e.allow.contains x

namespace Panel
variable (p : Panel)
def roots := (p.menu.flatMap Item.deps).eraseDups
def b := book p.rows p.roots p.k dep allows
def status := p.b.which p.menu p.bad.contains
def support := p.b.prepare p.menu Item.price p.bad.contains
def exactPlan := p.b.retain p.menu Item.price
def rad (x : String) := threshold p.roots dep allows p.menu x

theorem radius_iff (x : String) (h : List String) (f : p.rad x = some h) :
    x ∈ p.b.live p.menu ↔ x ∈ p.rows ∧ h.length ≤ p.k :=
  (radius p.rows p.roots dep allows p.menu x f).2.2.2 _

theorem support_min (s : List Item) (e : p.support = some s) :
    p.status = .holds ∧ p.b.best p.menu Item.price p.bad.contains s :=
  ⟨(Book.prepare_iff ..).mp ⟨s,e⟩,(p.b.release p.menu Item.price p.bad.contains s e).2.1⟩

theorem preserve_min (s : List Item) (e : p.exactPlan = some s) :
    p.b.live p.menu ≠ [] ∧ s ⊆ p.menu ∧ p.b.faithful p.menu s ∧
     ∀ t, t ⊆ p.menu → p.b.faithful p.menu t →
       Pool52.total Item.price s ≤ Pool52.total Item.price t :=
  p.b.preserve p.menu Item.price s e
end Panel

def priced : Option (List Item) → String
  | none => "-"
  | some l => toString (Pool52.total Item.price l) ++ ":" ++ String.intercalate "," (l.map Item.id)
def showRadius : Option (List String) → String
  | none => "-"
  | some r => toString r.length ++ ":" ++ String.intercalate "," r
def tag : Status → String
  | .empty => "empty"
  | .conflict => "conflict"
  | .holds => "holds"
  | .mixed => "mixed"
  | .fails => "fails"

def display (p : Panel) : IO Unit := do
  let f := p.b.live p.menu
  IO.println (String.intercalate "\t" ["P",p.id,tag p.status, String.intercalate "," f,
    String.intercalate "," (f.filter p.trigger.contains), priced p.support, priced p.exactPlan])
  for x in p.rows do
    IO.println (String.intercalate "\t" ["R",p.id,x,showRadius (p.rad x)])
end S5Panel
