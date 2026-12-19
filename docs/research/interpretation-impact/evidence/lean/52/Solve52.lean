import Pool52
namespace Solve52
open Adaptive Tree52 Pool52
variable {X Q Y T : Type}
def seek (f : Q → Option T) : List Q → Option T
  | [] => none
  | x::xs => match f x with
    | some a => some a
    | none => seek f xs

theorem witness (f : Q → Option T) (qs : List Q) (t : T) (h : seek f qs = some t) :
    ∃ q ∈ qs, f q = some t := by
  induction qs with
  | nil => cases h
  | cons a xs ih =>
    rw [seek] at h
    cases e : f a with
    | none =>
      rw [e] at h
      obtain ⟨q,m,w⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ m,w⟩
    | some r =>
      rw [e] at h
      exact ⟨a,List.mem_cons_self,e.trans h⟩

theorem succeeds (f : Q → Option T) (qs : List Q) (q : Q) (m : q ∈ qs)
    (t : T) (h : f q = some t) : ∃ a, seek f qs = some a := by
  induction qs with
  | nil => cases m
  | cons j xs ih =>
    rw [seek]
    cases e : f j with
    | none =>
      rcases List.mem_cons.mp m with rfl|u
      · rw [e] at h;cases h
      · exact ih u
    | some y => exact ⟨y,rfl⟩

variable (read : X → Q → Bool) (out : X → Y) (price : Q → Nat) (qs : List Q)
    (defaultY : Y)
abbrev Plan (Q Y : Type) := Tree Q Bool Y
def informative (xs : List X) (q : Q) :=
  (xs.any fun x => read x q) && xs.any fun x => !(read x q)

theorem worth (xs : List X) (q : Q) (h : both read xs q) :
    informative read xs q = true := by
  obtain ⟨x,m,e⟩ := h true
  obtain ⟨y,l,f⟩ := h false
  exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨x,m,e⟩,
    List.any_eq_true.mpr ⟨y,l,by simp [f]⟩⟩

def trial (go : List X → Nat → Option (Plan Q Y)) (xs : List X) (n : Nat) (q : Q) :
    Option (Plan Q Y) :=
  if price q ≤ n ∧ informative read xs q = true then
    match go (split read xs q false) (n-price q) with
    | none => none
    | some l =>
      match go (split read xs q true) (n-price q) with
      | none => none
      | some r => some (fork q l r)
  else none

variable [DecidableEq Y]
def uniform (xs : List X) := xs.all fun x => decide (out x = title out defaultY xs)
def solve : Nat → List X → Nat → Option (Plan Q Y)
  | 0, xs, _ =>
    if uniform out defaultY xs then some (.stop (title out defaultY xs)) else none
  | k+1, xs, n =>
    if uniform out defaultY xs then some (.stop (title out defaultY xs))
    else seek (trial read price (solve k) xs n) qs

theorem allSame (xs : List X) :
    uniform out defaultY xs = true ↔ same out xs := by
  rw [uniform,List.all_eq_true]
  constructor
  · intro h x m y l
    exact (of_decide_eq_true (h x m)).trans (of_decide_eq_true (h y l)).symm
  · exact fun h x m => decide_eq_true (label out defaultY xs h x m)

theorem sound (k : Nat) (xs : List X) (n : Nat) (t : Plan Q Y)
    (h : solve read out price qs defaultY k xs n = some t) :
    good read out price qs xs n t := by
  induction k generalizing xs n t with
  | zero =>
    rw [solve] at h
    split at h
    · rename_i e
      cases h
      exact constant _ _ _ _ _ _ (label out defaultY xs ((allSame _ _ _).mp e)) n
    · cases h
  | succ k ih =>
    rw [solve] at h
    split at h
    · rename_i e
      cases h
      exact constant _ _ _ _ _ _ (label out defaultY xs ((allSame _ _ _).mp e)) n
    · obtain ⟨q,m,u⟩ := witness _ _ _ h
      rw [trial] at u
      split at u
      · rename_i le
        split at u
        · cases u
        · rename_i l el
          split at u
          · cases u
          · rename_i r er
            cases u
            exact assemble _ _ _ _ _ _ q m le.1 l r (ih _ _ _ el) (ih _ _ _ er)
      · cases u

theorem complete (k : Nat) (xs : List X) (n : Nat)
    (space : xs.length ≤ k) (win : doable read out price qs xs n) :
    ∃ t, solve read out price qs defaultY k xs n = some t := by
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
      have varied := mt (allSame out defaultY xs).mpr ne
      obtain ⟨q,m,a,l,h⟩ := firstSplit _ _ _ _ _ _ varied win
      have sub (b : Bool) : (split read xs q b).length ≤ k := by
        have := smaller read xs q a b
        omega
      obtain ⟨lt,p⟩ := ih _ _ (sub false) (h false)
      obtain ⟨rt,r⟩ := ih _ _ (sub true) (h true)
      apply succeeds _ _ q m (fork q lt rt)
      rw [trial,ite_eq_left ⟨l,worth _ _ _ a⟩,p]
      simp only [r]

theorem synthesis (xs : List X) (n : Nat) :
    (∃ t, solve read out price qs defaultY xs.length xs n = some t) ↔
      doable read out price qs xs n := by
  constructor
  · rintro ⟨t,a⟩
    exact ⟨t,sound _ _ _ _ _ _ _ _ _ a⟩
  · exact complete read out price qs defaultY _ _ _ (Nat.le_refl _)
end Solve52

#print axioms Solve52.witness
#print axioms Solve52.succeeds
#print axioms Solve52.worth
#print axioms Solve52.allSame
#print axioms Solve52.sound
#print axioms Solve52.complete
#print axioms Solve52.synthesis
