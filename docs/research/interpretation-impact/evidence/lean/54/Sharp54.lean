import Colour54
namespace Sharp54
open Colour54
variable {X : Type}
-- Each single feature is licensed. Combining every feature is forbidden.
def yes (_ : Option X) : Prop := True
def lawful (p : Option X) := p ≠ none
def uses : Option X → X → Prop
  | none, _ => True
  | some x, y => x = y
abbrev V (X : Type) := {p : Option X // lawful p}
def vertex (x : X) : V X := ⟨some x,by simp [lawful]⟩
def index (x : V X) : X := x.val.get (by cases x with
  | mk p hp => cases p with
    | none => exact False.elim (hp rfl)
    | some _ => rfl)

theorem all (s : V X → Prop) :
    edge yes uses lawful s ↔ ∀ x : X, s (vertex x) := by
  constructor
  · rintro ⟨p,_,np,h⟩ x
    cases p with
    | none =>
      obtain ⟨⟨q,hq⟩,m,u⟩ := h x trivial
      cases q with
      | none => exact False.elim (hq rfl)
      | some a =>
        change a = x at u
        subst a
        exact m
    | some _ => exact False.elim (np (by simp [lawful]))
  · exact fun h => ⟨none,trivial,fun e => e rfl,fun x _ => ⟨vertex x,h x,rfl⟩⟩

theorem finiteArity (n : Nat) :
    narrow (P := Option (Fin n)) yes uses lawful n := by
  intro p _ h
  cases p with
  | none => exact ⟨List.finRange n,by simp,by simp [uses]⟩
  | some _ => exact False.elim (h (by simp [lawful]))

theorem lowerArity {n : Nat} (xs : List (V (Fin n)))
    (e : edge yes uses lawful (· ∈ xs)) : n ≤ xs.length := by
  have sub : List.finRange n ⊆ xs.map index := by
    intro x _
    exact List.mem_map.mpr ⟨vertex x,(all _).mp e x,rfl⟩
  simpa using (List.nodup_finRange n).length_le_of_subset sub

theorem noOne (X : Type) :
    ¬ realises (P := Option X) yes uses lawful (Fin 1) := by
  intro g
  obtain ⟨_,c,h⟩ := (Colour54.exact _ _ _ _).mp g
  exact h (fun _ => True) ((all _).mpr (fun _ => trivial)) 0
    (fun x _ => Subsingleton.elim _ _)

theorem two (u v : X) (ne : u ≠ v) :
    realises (P := Option X) yes uses lawful (Fin 2) := by
  classical
  let c (x : V X) : Fin 2 := if index x = u then 0 else 1
  refine (Colour54.exact _ _ _ _).mpr ⟨fun _ _ => trivial,c,?_⟩
  intro s e i h
  have same := (h _ ((all _).mp e u)).trans (h _ ((all _).mp e v)).symm
  have a : index (vertex u) = u := rfl
  have b : index (vertex v) = v := rfl
  simp [c,a,b,Ne.symm ne] at same

theorem triple :
    (∀ xs : List (V (Fin 3)), xs.length ≤ 2 → ¬edge yes uses lawful (· ∈ xs)) ∧
    ¬realises (P := Option (Fin 3)) yes uses lawful (Fin 1) ∧
    realises (P := Option (Fin 3)) yes uses lawful (Fin 2) :=
  ⟨fun xs h e => Nat.not_le_of_lt (show xs.length < 3 by omega) (lowerArity xs e),
   noOne _,two 0 1 (by decide)⟩

theorem infinite :
    (∀ xs : List (V Nat), ¬edge yes uses lawful (· ∈ xs)) ∧
    ¬realises (P := Option Nat) yes uses lawful (Fin 1) ∧
    realises (P := Option Nat) yes uses lawful (Fin 2) := by
  refine ⟨?_,noOne _,two 0 1 (by decide)⟩
  intro xs h
  have b (ys : List Nat) : ∃ t, ∀ x ∈ ys, x < t := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons x ys ih =>
      obtain ⟨t,k⟩ := ih
      refine ⟨t+x+1,?_⟩
      intro y m
      rcases List.mem_cons.mp m with e|z
      · omega
      · have := k _ z
        omega
  obtain ⟨t,k⟩ := b (xs.map index)
  exact Nat.lt_irrefl t (k t (List.mem_map.mpr ⟨vertex t,(all _).mp h t,rfl⟩))
end Sharp54
#print axioms Sharp54.all
#print axioms Sharp54.finiteArity
#print axioms Sharp54.lowerArity
#print axioms Sharp54.noOne
#print axioms Sharp54.two
#print axioms Sharp54.triple
#print axioms Sharp54.infinite
