import AdaptiveMenu

/- Successful synthesis returns the entire tree. A multi-output document
   is charged once. Enumerate only reachable replies, even when R is
   infinite. The default leaf has no authority outside the joint domain. -/
namespace S4Tree
open Adaptive Pool52 S4Menu
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (y : A)
variable [DecidableEq R]

def different (xs : List W) (q : Q) :=
  xs.any fun u => xs.any fun v => decide (read u q ≠ read v q)
theorem different_iff (xs : List W) (q : Q) :
    different read xs q = true ↔ informative read xs q := by
  simp [different,informative]

def trial (go : List W → Nat → Option (Tree Q R A)) (xs : List W) (n : Nat) (q : Q) :=
  if price q ≤ n ∧ different read xs q = true then
    let child := fun b => go (cell read xs q b) (n-price q)
    if xs.all (fun x => (child (read x q)).isSome) then
      some (Tree.ask q fun b => (child b).getD (.stop y))
    else none
  else none

variable [DecidableEq A]
def solve : Nat → List W → Nat → Option (Tree Q R A)
  | 0, xs, _ =>
    if Solve52.uniform out y xs then some (.stop (title out y xs)) else none
  | k+1, xs, n =>
    if Solve52.uniform out y xs then some (.stop (title out y xs))
    else Solve52.seek (trial read price y (solve k) xs n) menu

theorem sound (k : Nat) (xs : List W) (n : Nat) (t : Tree Q R A)
    (h : solve read out price menu y k xs n = some t) :
    good read out price menu xs n t := by
  induction k generalizing xs n t with
  | zero =>
    rw [solve] at h
    split at h
    · rename_i e
      cases h
      exact constant _ _ _ _ _ _ _ (label out y xs ((Solve52.allSame ..).mp e))
    · cases h
  | succ k ih =>
    rw [solve] at h
    split at h
    · rename_i e
      cases h
      exact constant _ _ _ _ _ _ _ (label out y xs ((Solve52.allSame ..).mp e))
    · obtain ⟨q,m,w⟩ := Solve52.witness _ _ _ h
      simp only [trial] at w
      split at w
      · rename_i ok
        split at w
        · rename_i haveAll
          cases w
          apply glue read out price menu xs n q _ m ok.1
          intro b
          cases e : solve read out price menu y k (cell read xs q b) (n-price q) with
          | some a => exact ih _ _ _ e
          | none =>
            apply constant
            intro u memu
            obtain ⟨mu,eq⟩ := (mem ..).mp memu
            have v := List.all_eq_true.mp haveAll u mu
            rw [eq,e] at v
            cases v
        · cases w
      · cases w

theorem complete (k : Nat) (xs : List W) (n : Nat)
    (space : xs.length ≤ k) (win : wins read out price menu xs n) :
    ∃ t, solve read out price menu y k xs n = some t := by
  induction k generalizing xs n with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨_,rfl⟩
  | succ k ih =>
    rw [solve]
    split
    · exact ⟨_,rfl⟩
    · rename_i ne
      have varied := mt (Solve52.allSame out y xs).mpr ne
      obtain ⟨q,m,v,le,h⟩ := splitFirst read out price menu xs n varied win
      have each (b : R) : ∃ t, solve read out price menu y k (cell read xs q b)
          (n-price q) = some t := by
        have := smaller read xs q v b
        exact ih _ _ (by omega) (h b)
      have allGood : (xs.all fun x =>
          (solve read out price menu y k (cell read xs q (read x q)) (n-price q)).isSome)
          = true := by
        apply List.all_eq_true.mpr
        intro x _
        obtain ⟨t,run⟩ := each (read x q)
        rw [run]
        rfl
      have s : ∃ t, trial read price y (solve read out price menu y k) xs n q = some t := by
        simp only [trial,le,(different_iff ..).mpr v,and_self,↓reduceIte,allGood]
        exact ⟨_,rfl⟩
      obtain ⟨t,ft⟩ := s
      exact Solve52.succeeds _ _ q m t ft

theorem reflect (xs : List W) (n : Nat) :
    (∃ t, solve read out price menu y xs.length xs n = some t) ↔
      wins read out price menu xs n :=
  ⟨fun ⟨t,h⟩ => ⟨t,sound _ _ _ _ _ _ _ _ _ h⟩,
   complete _ _ _ _ _ _ _ _ (Nat.le_refl _)⟩

def plan (xs : List W) :=
  Opt52.upto (solve read out price menu y xs.length xs) (total price menu)

theorem minimum (xs : List W) (n : Nat) (t : Tree Q R A)
    (h : plan read out price menu y xs = some (n,t)) :
    good read out price menu xs n t ∧ ∀ j, wins read out price menu xs j → n ≤ j := by
  obtain ⟨e,l⟩ := Opt52.minimum _ _ _ _ h
  refine ⟨sound _ _ _ _ _ _ _ _ _ e,?_⟩
  intro j u
  obtain ⟨s,v⟩ := (reflect read out price menu y xs j).mpr u
  exact Nat.le_of_not_gt fun lt => by rw [l j lt] at v; cases v

theorem impossible (xs : List W) :
    plan read out price menu y xs = none ↔
      failure read out xs (fun _ => true) menu := by
  rw [← failed]
  constructor
  · intro no e
    obtain ⟨s,h⟩ := (reflect read out price menu y xs _).mpr
      (upper read out price menu y xs menu (List.Subset.refl _) e)
    rw [(Opt52.fails _ _).mp no _ (Nat.le_refl _)] at h
    cases h
  · intro no
    apply (Opt52.fails _ _).mpr
    intro i _
    cases h : solve read out price menu y xs.length xs i with
    | none => rfl
    | some t => exact (no (necessity read out price menu xs i ⟨t,sound _ _ _ _ _ _ _ _ _ h⟩)).elim

end S4Tree
