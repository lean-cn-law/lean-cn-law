namespace Family31
open Atom28 Compact30 Formula30 Decide31 Read31
def yes : F := .alt (.atom 0) (.neg (.atom 0))
theorem always (x : Stream) : eval x yes = true := by
  simp only [yes,eval]
  cases x 0 <;> decide

def realizes (r obs : Nat → F) (s : Stream) :=
  ∃ x, ∀ i, eval x (r i) = true ∧ eval x (obs i) = s i
def probe (r obs : Nat → F) (s : Stream) (n : Nat) :=
  query r obs yes n s true

theorem stage (r obs : Nat → F) (s : Stream) (n : Nat) :
    probe r obs s n = true ↔ ∃ x, prior (fixInput r obs s) yes true n x := by
  simp only [probe,image,prior,fits,fixInput,eval,Bool.and_eq_true,sign,and_comm]
theorem joint (r obs : Nat → F) (s : Stream) :
    realizes r obs s ↔ ∀ n, probe r obs s n = true := by
  simp only [stage,legal,always,true_and,fixInput,eval,Bool.and_eq_true,sign,realizes]
theorem gap (r obs : Nat → F) (s : Stream) :
    ¬realizes r obs s ↔ ∃ n, probe r obs s n = false := by
  rw [joint]
  simp
theorem persists (r obs : Nat → F) (s : Stream) {m n} (le : m ≤ n)
    (miss : probe r obs s m = false) : probe r obs s n = false := by
  cases h : probe r obs s n with
  | false => rfl
  | true =>
    obtain ⟨x,p⟩ := (stage _ _ _ _).mp h
    have again := (stage r obs s m).mpr ⟨x,Formula30.monotone _ _ _ _ _ le x p⟩
    exact Bool.false_ne_true (miss.symm.trans again) |>.elim
theorem interval {L U : Stream → Prop} (r obs : Nat → F)
    (lu : ∀ s, L s → U s) :
    ((∀ s, U s → ∀ n, probe r obs s n = true) ∧
     (∀ s, ¬L s → ∃ n, probe r obs s n = false)) ↔
      ∀ D : Stream → Prop, (∀ s, L s → D s) → (∀ s, D s → U s) →
        ∀ s, realizes r obs s ↔ D s := by
  constructor
  · rintro ⟨l,u⟩ D ld du s
    exact ⟨fun h => ld s (Classical.byContradiction fun k => (gap _ _ _).mpr (u s k) h),
           fun d => (joint _ _ _).mpr (l s (du s d))⟩
  · intro h
    exact ⟨fun s v => (joint _ _ _).mp ((h U lu (fun _ z => z) s).mpr v),
           fun s k => (gap _ _ _).mp (fun a => k ((h L (fun _ z => z) lu s).mp a))⟩

theorem marginalTrap :
    (∀ i : Bool, ∃ b : Bool, b = i) ∧ ¬∃ b : Bool, ∀ i : Bool, b = i := by
  refine ⟨fun i => ⟨i,rfl⟩,?_⟩
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

def finiteSupport (x : Stream) := ∃ k, ∀ i, k ≤ i → x i = false
theorem openTrap :
    (∀ n, ∃ x, finiteSupport x ∧ matchTo n x (fun _ => true)) ∧
    ¬finiteSupport (fun _ => true) := by
  constructor
  · intro n
    exact ⟨fun i => decide (i < n),⟨n,fun i h => by simp [Nat.not_lt.mpr h]⟩,
           fun i h => decide_eq_true h⟩
  · rintro ⟨k,h⟩
    exact Bool.false_ne_true (h k (Nat.le_refl _)).symm

-- A constant interpretation can mimic each judgement separately, not both at once.
def constObs (_ : Nat) : F := .atom 0
def flipped (i : Nat) : Bool := decide (i ≠ 0)
#eval (List.range 4).map (fun n => (probe (fun _ => yes) constObs flipped n).toNat)
#eval (List.range 4).map (fun n => (probe (fun _ => yes) constObs (fun _ => true) n).toNat)
end Family31

#print axioms Family31.always
#print axioms Family31.stage
#print axioms Family31.joint
#print axioms Family31.gap
#print axioms Family31.persists
#print axioms Family31.interval
#print axioms Family31.marginalTrap
#print axioms Family31.openTrap
