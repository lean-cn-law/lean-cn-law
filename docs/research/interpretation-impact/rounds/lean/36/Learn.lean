namespace Learn36
open Inquiry36
variable {T : Type}

/-- An exact equivalence query. Counterexamples are arbitrary but must be genuine. -/
def feedback (h p : T → Bool) : Option T → Prop
  | none => h = p
  | some t => h t ≠ p t

theorem legal : Total (feedback (T:=T)) := by
  intro h p
  by_cases e : ∃ t, h t ≠ p t
  · obtain ⟨t,ne⟩ := e
    exact ⟨some t,ne⟩
  · exact ⟨none,funext fun t => Classical.byContradiction fun ne => e ⟨t,ne⟩⟩

def Free (xs : List T) (p h : T → Bool) := ∀ y, y ∉ xs → h y = p y
def change [DecidableEq T] (p : T → Bool) (x y : T) := if y = x then !(p x) else p y

/-- After a returned discrepancy, the entire new version space is another subcube. -/
theorem transition [DecidableEq T] (xs : List T) (x : T) (mem : x ∈ xs)
    (p h : T → Bool) :
    (Free xs p h ∧ feedback h p (some x)) ↔
      Free (xs.filter fun y => decide (y ≠ x)) (change p x) h := by
  constructor
  · rintro ⟨old,diff⟩ y hy
    by_cases e : y = x
    · subst y
      change h x ≠ p x at diff
      simp only [change,ite_true]
      cases a : h x <;> cases b : p x <;> simp_all
    · have out : y ∉ xs := fun m => hy (List.mem_filter.mpr ⟨m,by simp [e]⟩)
      simpa [change,e] using old y out
  · intro step
    constructor
    · intro y out
      have ne : y ≠ x := fun e => out (e ▸ mem)
      simpa [change,ne] using step y (fun m => out (List.mem_filter.mp m).1)
    · have flip := step x (by simp)
      change h x ≠ p x
      simp [change] at flip
      rw [flip]
      cases p x <;> decide

theorem achievable [DecidableEq T] (n : Nat) (xs : List T) (p : T → Bool)
    (size : xs.length ≤ n) : Can feedback id n (Free xs p) := by
  induction n generalizing xs p with
  | zero =>
    have e : xs = [] := by simpa using size
    subst xs
    exact fun u hu v hv => funext fun y => (hu y (by simp)).trans (hv y (by simp)).symm
  | succ n ih =>
    refine Or.inr ⟨p,?_⟩
    intro ans
    cases ans with
    | none =>
      exact early _ _ _ _ fun u hu v hv => (show u = p from hu.2).trans (Eq.symm hv.2)
    | some x =>
      by_cases m : x ∈ xs
      · have step := funext fun h => propext (transition xs x m p h)
        rw [step]
        have lt := strict (fun y => decide (y ≠ x)) xs x m (by simp)
        exact ih _ _ (by omega)
      · exact early _ _ _ _ fun u hu => False.elim (hu.2 (hu.1 x m))

theorem adversary [DecidableEq T] (n : Nat) (xs : List T) (nd : xs.Nodup)
    (p : T → Bool) (s : (T → Bool) → Prop) (sub : ∀ h, Free xs p h → s h)
    (w : Can feedback id n s) : xs.length ≤ n := by
  induction n generalizing xs p s with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x tail =>
      have diff : Free (x::tail) p (change p x) := by
        intro y m
        have ne : y ≠ x := fun eq => m (eq ▸ List.mem_cons_self)
        simp [change,ne]
      have eq : p = change p x := w p (sub p (fun _ _ => rfl)) _ (sub _ diff)
      have bad := congrFun eq x
      simp [change] at bad
  | succ n ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x tail =>
      obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
      rcases w with done|⟨q,next⟩
      · have diff : Free (x::tail) p (change p x) := by
          intro y m
          have ne : y ≠ x := fun eq => m (eq ▸ List.mem_cons_self)
          simp [change,ne]
        have eq : p = change p x := done p (sub p (fun _ _ => rfl)) _ (sub _ diff)
        have bad := congrFun eq x
        simp [change] at bad
      · let p' : T → Bool := fun y => if y = x then !(q x) else p y
        apply Nat.succ_le_succ
        apply ih tail uniq p' _ _ (next (some x))
        intro h free
        constructor
        · apply sub
          intro y hy
          simp only [List.mem_cons,not_or] at hy
          simpa [p',hy.1] using free y hy.2
        · change h x ≠ q x
          rw [free x out]
          simp [p']

theorem tight [DecidableEq T] (xs : List T) (nd : xs.Nodup) (p : T → Bool) :
    Can feedback id xs.length (Free xs p) ∧
    ∀ n, Can feedback id n (Free xs p) → xs.length ≤ n :=
  ⟨achievable _ _ _ (Nat.le_refl _),fun n => adversary n xs nd p _ (fun _ h => h)⟩
end Learn36

#print axioms Learn36.legal
#print axioms Learn36.transition
#print axioms Learn36.achievable
#print axioms Learn36.adversary
#print axioms Learn36.tight
