namespace Formula30
open Atom28 Compact30 Limit30
abbrev F := Expr Nat
def prior (r : Nat → F) (q : F) (b : Bool) (n : Nat) (x : Stream) :=
  eval x q = b ∧ ∀ i, i < n → eval x (r i) = true

theorem finiteView (e : F) : ∃ n, ∀ x y, matchTo n x y → eval x e = eval y e := by
  have bound (s : List Nat) : ∃ n, ∀ i ∈ s, i < n := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (a+1) n,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|p
      · omega
      · have := h i p
        omega
  obtain ⟨n,h⟩ := bound (refs e)
  exact ⟨n,fun x y p => Atom28.upper e x y (fun i a => p i (h i a))⟩

theorem monotone (r : Nat → F) (q : F) (b : Bool) : nested (prior r q b) :=
  fun _ _ h _ a => ⟨a.1,fun i t => a.2 i (Nat.lt_of_lt_of_le t h)⟩

theorem closedFiber (r : Nat → F) (q : F) (b : Bool) : closed (prior r q b) := by
  intro n x bad
  by_cases a : eval x q = b
  · have neg : ¬∀ i, i < n → eval x (r i) = true := fun h => bad ⟨a,h⟩
    obtain ⟨i,h⟩ := Classical.not_forall.mp neg
    obtain ⟨k,v⟩ := finiteView (r i)
    exact ⟨k,fun y p w => h fun lt => (v x y p).trans (w.2 i lt)⟩
  · obtain ⟨k,v⟩ := finiteView q
    exact ⟨k,fun y p w => a ((v x y p).trans w.1)⟩

theorem legal (r : Nat → F) (q : F) (b : Bool) :
    (∀ n, ∃ x, prior r q b n x) ↔
      ∃ x, eval x q = b ∧ ∀ i, eval x (r i) = true := by
  rw [compact _ (monotone r q b) (closedFiber r q b)]
  exact ⟨fun ⟨x,h⟩ => ⟨x,(h 0).1,fun i => (h (i+1)).2 i (Nat.lt_succ_self i)⟩,
         fun ⟨x,h,w⟩ => ⟨x,fun _ => ⟨h,fun i _ => w i⟩⟩⟩

theorem settles (r : Nat → F) (q : F) :
    ∃ n, ∀ m, n ≤ m → ∀ b : Bool, (∃ x, prior r q b m x) ↔
      ∃ x, eval x q = b ∧ ∀ i, eval x (r i) = true := by
  have each (b : Bool) : ∃ n, ∀ m, n ≤ m → Limit30.upper (prior r q) m b → real (prior r q) b :=
    one (prior r q) (fun _ => real (prior r q)) (monotone r q) (closedFiber r q)
      (fun _ h => ⟨0,h⟩) (fun _ _ _ _ h => h) b
  obtain ⟨i,hi⟩ := each true
  obtain ⟨j,hj⟩ := each false
  refine ⟨max i j,?_⟩
  intro m e b
  rw [← legal]
  refine ⟨?_,fun h => h m⟩
  intro h
  apply (compact _ (monotone r q b) (closedFiber r q b)).mpr
  cases b
  · exact hj m (by omega) h
  · exact hi m (by omega) h
end Formula30

#print axioms Formula30.finiteView
#print axioms Formula30.monotone
#print axioms Formula30.closedFiber
#print axioms Formula30.legal
#print axioms Formula30.settles
