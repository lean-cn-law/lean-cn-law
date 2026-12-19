namespace Inquiry36
variable {H G Q A : Type}

/-- R h q a means that a is a possible answer to q in world h.
A legal query protocol supplies at least one reply to every world and query. -/
def Total (R : H → Q → A → Prop) := ∀ h q, ∃ a, R h q a
def Settled (g : H → G) (s : H → Prop) := ∀ u, s u → ∀ v, s v → g u = g v
def Can (R : H → Q → A → Prop) (g : H → G) : Nat → (H → Prop) → Prop
  | 0, s => Settled g s
  | n+1, s => Settled g s ∨ ∃ q, ∀ a, Can R g n (fun h => s h ∧ R h q a)

def Separated (R : H → Q → A → Prop) (g : H → G) (s : H → Prop) :=
  ∀ u, s u → ∀ v, s v → g u ≠ g v → ∃ q, ∀ a, R u q a → ¬ R v q a

theorem necessary (R : H → Q → A → Prop) (g : H → G) (n : Nat) (s : H → Prop)
    (win : Can R g n s) : Separated R g s := by
  induction n generalizing s with
  | zero =>
    intro u hu v hv dif
    exact False.elim (dif (win u hu v hv))
  | succ n ih =>
    intro u hu v hv dif
    rcases win with stop|⟨q,branches⟩
    · exact False.elim (dif (stop u hu v hv))
    · by_cases d : ∃ a, R u q a ∧ R v q a
      · obtain ⟨a,au,av⟩ := d
        exact ih _ (branches a) u ⟨hu,au⟩ v ⟨hv,av⟩ dif
      · exact ⟨q,fun a au av => d ⟨a,au,av⟩⟩

theorem strict (p : H → Bool) (xs : List H) (u : H)
    (hu : u ∈ xs) (no : p u = false) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    cases t : p x with
    | false =>
      rw [List.filter_cons,t]
      simpa using Nat.lt_succ_of_le (List.length_filter_le p xs)
    | true =>
      have m := (List.mem_cons.mp hu).resolve_left (by intro eq; rw [eq,t] at no; contradiction)
      simpa [List.filter_cons,t] using ih m

theorem early (R : H → Q → A → Prop) (g : H → G) (n : Nat) (s : H → Prop)
    (h : Settled g s) : Can R g n s := by
  cases n
  · exact h
  · exact Or.inl h

/-- Bounded identification even when the answerer chooses the worst valid reply. -/
theorem finite (R : H → Q → A → Prop) (g : H → G) (n : Nat) (xs : List H)
    (bound : xs.length ≤ n+1)
    (sep : Separated R g (fun h => h ∈ xs)) : Can R g n (fun h => h ∈ xs) := by
  classical
  induction n generalizing xs with
  | zero =>
    intro u hu v hv
    match xs with
    | [] => simp at hu
    | [a] => simp at hu hv; rw [hu,hv]
    | a::b::cs => simp at bound
  | succ n ih =>
    by_cases dif : ∃ u ∈ xs, ∃ v ∈ xs, g u ≠ g v
    · obtain ⟨u,hu,v,hv,ne⟩ := dif
      obtain ⟨q,split⟩ := sep u hu v hv ne
      refine Or.inr ⟨q,fun a => ?_⟩
      let p (x : H) := decide (R x q a)
      have lost : (xs.filter p).length < xs.length := by
        by_cases au : R u q a
        · exact strict p xs v hv (by simp [p,split a au])
        · exact strict p xs u hu (by simp [p,au])
      have pass : Separated R g (fun h => h ∈ xs.filter p) :=
        fun x hx y hy => sep x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      have key : (fun h => h ∈ xs.filter p) = (fun h => h ∈ xs ∧ R h q a) := by
        funext x
        simp [p]
      rw [←key]
      exact ih _ (by omega) pass
    · exact Or.inl (fun u hu v hv => Classical.byContradiction fun ne => dif ⟨u,hu,v,hv,ne⟩)

theorem iffFinite (R : H → Q → A → Prop) (g : H → G) (xs : List H)
    (_legal : Total R) :
    (∃ n, Can R g n (fun h => h ∈ xs)) ↔ Separated R g (fun h => h ∈ xs) := by
  constructor
  · rintro ⟨n,h⟩
    exact necessary R g n _ h
  · intro sep
    exact ⟨xs.length - 1,finite R g _ xs (by omega) sep⟩

/-- A common uninformative reply can be chosen at every node. -/
theorem evasion (R : H → Q → A → Prop) (g : H → G) (u v : H) (ne : g u ≠ g v)
    (share : ∀ q, ∃ a, R u q a ∧ R v q a)
    (s : H → Prop) (hu : s u) (hv : s v) (n : Nat) : ¬Can R g n s := by
  intro alg
  obtain ⟨q,dis⟩ := necessary R g _ _ alg u hu v hv ne
  obtain ⟨a,au,av⟩ := share q
  exact dis a au av

/-- A single hidden exception at an arbitrary natural location, or none. -/
def spike (h : Option Nat) (q : Nat) (a : Bool) := a = decide (h = some q)

theorem spikeSeparated : Separated spike id (fun _ => True) := by
  intro u _ v _ h
  change u ≠ v at h
  cases u with
  | some i => exact ⟨i,by simp [spike,Ne.symm h]⟩
  | none =>
    cases v with
    | none => exact False.elim (h rfl)
    | some i => exact ⟨i,by simp [spike]⟩

theorem noBound (n k : Nat) (s : Option Nat → Prop)
    (base : s none) (tail : ∀ i ≥ k, s (some i)) : ¬Can spike id n s := by
  induction n generalizing k s with
  | zero =>
    intro win
    have e : none = some k := win none base _ (tail k (Nat.le_refl k))
    contradiction
  | succ n ih =>
    rintro (done|⟨q,w⟩)
    · have e : none = some k := done none base _ (tail k (Nat.le_refl k))
      contradiction
    · refine ih (k+q+1) _ ⟨base,by simp [spike]⟩ ?_ (w false)
      intro i hi
      have dif : i ≠ q := by omega
      exact ⟨tail i (by omega),by simp [spike,dif]⟩

theorem unknownAtStop (s : H → Prop) (g : H → G) (t : H) (h : s t) :
    Settled g s ↔ ∀ u, s u → g u = g t := by
  exact ⟨fun done u hu => done u hu t h,fun agree u hu v hv => (agree u hu).trans (agree v hv).symm⟩
end Inquiry36

#print axioms Inquiry36.necessary
#print axioms Inquiry36.strict
#print axioms Inquiry36.early
#print axioms Inquiry36.finite
#print axioms Inquiry36.iffFinite
#print axioms Inquiry36.evasion
#print axioms Inquiry36.spikeSeparated
#print axioms Inquiry36.noBound
#print axioms Inquiry36.unknownAtStop
