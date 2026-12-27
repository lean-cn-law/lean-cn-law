import ReleaseAudit
import Horizon

namespace Audit46
open Horizon
variable {X A W E V : Type}

def first (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n+1 => match first test n with
    | some b => some b
    | none => if test (n+1) then some (n+1) else none

theorem first_spec (test : Nat → Bool) (n : Nat) :
    (∀ a, first test n = some a → test a = true ∧ a ≤ n) ∧
    ∀ b, b ≤ n → test b = true → ∃ a, first test n = some a ∧ a ≤ b := by
  induction n with
  | zero => cases h : test 0 <;> simp [first,h]
  | succ n ih =>
    rw [first]
    cases h : first test n with
    | some a =>
      constructor
      · intro t eq
        change some a = some t at eq
        obtain rfl := Option.some.inj eq
        exact ⟨(ih.1 a h).1,Nat.le_succ_of_le (ih.1 a h).2⟩
      · intro b le ok
        refine ⟨a,rfl,?_⟩
        by_cases small : b ≤ n
        · obtain ⟨v,e,z⟩ := ih.2 b small ok
          rw [h] at e
          exact (Option.some.inj e).symm ▸ z
        · have := (ih.1 a h).2
          omega
    | none =>
      constructor
      · intro a ha
        change (if test (n+1) then some (n+1) else none) = some a at ha
        split at ha
        · obtain rfl := Option.some.inj ha
          exact ⟨by assumption,Nat.le_refl _⟩
        · contradiction
      · intro b le ok
        have eq : b = n+1 := by
          apply Classical.byContradiction
          intro ne
          obtain ⟨v,e,_⟩ := ih.2 b (by omega) ok
          simp [h] at e
        subst b
        exact ⟨_,by simp [ok],Nat.le_refl _⟩

-- A review charges a certified worst-case budget, then continues on the
-- same public prefix. Bundle fees on pay edges are separate, never implicit.
inductive Schedule (X A W E V : Type) where
  | done (credit : Nat)
  | blocked
  | pay (fee : Nat) (t : Schedule X A W E V)
  | review (f : Packet X A W E V) (t : Schedule X A W E V)
  | pick (l r : Schedule X A W E V)
  | fork (l r : Schedule X A W E V)



def anchored : Schedule X A W E V → Prop
  | .done _ | .blocked => True
  | .pay _ t => anchored t
  | .review f t => Evidence f ∧ anchored t
  | .pick l r | .fork l r => anchored l ∧ anchored r

def works (p : Rule) (s k : Nat) : Schedule X A W E V → Prop
  | .done c => s ≤ k+c
  | .blocked => False
  | .pay n t => works p (s+n) k t
  | .review f t => ∃ a q, exactPlan f q a ∧ works p (s+a) k t
  | .pick l r => if p [] then works (after p true) s k r else works (after p false) s k l
  | .fork l r => works (after p false) s k l ∧ works (after p true) s k r

theorem cheaperStart (t : Schedule X A W E V) (p : Rule) (s u k : Nat)
    (le : s ≤ u) (ok : works p u k t) : works p s k t := by
  induction t generalizing p s u with
  | done c => rw [works] at ok ⊢; omega
  | blocked => exact ok
  | pay n t ih => exact ih p _ _ (Nat.add_le_add_right le _) ok
  | review f t ih =>
    obtain ⟨a,q,h,tr⟩ := ok
    exact ⟨a,q,h,ih p _ _ (Nat.add_le_add_right le _) tr⟩
  | pick l r il ir =>
    rw [works] at ok ⊢
    split
    · rename_i h
      simp only [h,ite_true] at ok
      exact ir _ _ _ le ok
    · rename_i h
      simp only [h] at ok
      exact il _ _ _ le ok
  | fork l r il ir => exact ⟨il _ _ _ le ok.1,ir _ _ _ le ok.2⟩

variable [DecidableEq V] [Inhabited V]
def quote (f : Packet X A W E V) := first (accepted f) (cap f)

theorem atPrice (f : Packet X A W E V) (c : Evidence f) {b : Nat} :
    Horizon.within b (quote f) ↔ ∃ p, exactPlan f p b := by
  constructor
  · rintro ⟨a,h,le⟩
    obtain ⟨p,hp⟩ := (budget f c a).1 ((first_spec _ _).1 a h).1
    obtain ⟨live,ne,ok⟩ := (fixed f c p a).mp hp
    exact ⟨p,(fixed f c p b).mpr ⟨live,ne,Policy.relax _ ok le⟩⟩
  · rintro ⟨p,h⟩
    by_cases small : b ≤ cap f
    · exact (first_spec _ _).2 b small ((budget f c b).2 ⟨p,h⟩)
    · obtain ⟨a,e,z⟩ := (first_spec (accepted f) (cap f)).2 _ (Nat.le_refl _)
        ((budget f c _).2 (cutoff f c h))
      exact ⟨a,e,by omega⟩

def compile : Schedule X A W E V → Game
  | .done c => .finish c
  | .blocked => .dead
  | .pay n t => .pay n (compile t)
  | .review f t => match quote f with
    | some a => .pay a (compile t)
    | none => .dead
  | .pick l r => .pick (compile l) (compile r)
  | .fork l r => .fork (compile l) (compile r)

theorem sameRule (t : Schedule X A W E V) (h : anchored t) (p : Rule) (s k : Nat) :
    meets p s k (compile t) ↔ works p s k t := by
  induction t generalizing p s with
  | done c => exact Iff.rfl
  | blocked => exact Iff.rfl
  | pay n t ih => exact ih h p (s+n)
  | fork l r il ir => exact and_congr (il h.1 _ _) (ir h.2 _ _)
  | pick l r il ir =>
    rw [compile,meets,works]
    split
    · exact ir h.2 _ _
    · exact il h.1 _ _
  | review f t ih =>
    rw [compile,works]
    obtain ⟨c,tail⟩ := h
    cases z : quote f with
    | none =>
      refine ⟨fun no => False.elim no,?_⟩
      rintro ⟨a,q,e,_⟩
      obtain ⟨_,eq,_⟩ := (atPrice f c).2 ⟨q,e⟩
      simp [z] at eq
    | some a =>
      constructor
      · intro ok
        obtain ⟨q,e⟩ := (atPrice f c).1 ⟨a,z,Nat.le_refl _⟩
        exact ⟨a,q,e,(ih tail p _).mp ok⟩
      · rintro ⟨b,q,e,ok⟩
        obtain ⟨v,eq,le⟩ := (atPrice f c).2 ⟨q,e⟩
        rw [z] at eq
        have less : a ≤ b := (Option.some.inj eq).symm ▸ le
        exact (ih tail p _).mpr (cheaperStart t p _ _ _ (Nat.add_le_add_left less s) ok)

theorem optimum (t : Schedule X A W E V) (h : anchored t) (s n : Nat) :
    value s (compile t) = some n ↔ (∃ p, works p s n t) ∧
      ∀ k, (∃ p, works p s k t) → n ≤ k := by
  simp only [minimum,possible,sameRule t h]

theorem impossible (t : Schedule X A W E V) (h : anchored t) (s : Nat) :
    value s (compile t) = none ↔ ∀ k, ¬∃ p, works p s k t := by
  simp only [fail_iff,possible,sameRule t h]

end Audit46
