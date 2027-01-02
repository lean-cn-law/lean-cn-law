namespace Bundle36
open Family36 Inquiry36
variable {T X : Type}
structure Question (X : Type) (k : Nat) where
  xs : List X
  bound : xs.length ≤ k
  value : X → Bool

def matchesAll (v : T → X → Bool) (k : Nat) (q : Question X k) (t : T) :=
  ∀ x ∈ q.xs, v t x = q.value x
def teaches (ts : List T) (v : T → X → Bool) (k : Nat) :=
  ∀ t ∈ ts, ∃ xs : List X, xs.length ≤ k ∧
    ∀ u ∈ ts, (∀ x ∈ xs, v u x = v t x) → u = t

/-- Exact identification of any subfamily at width k is equivalent to
a teaching set of size at most k for every individual candidate. -/
theorem threshold (ts : List T) (v : T → X → Bool) (k : Nat) :
    (∃ n, Can (reply (matchesAll v k)) id n (World ts)) ↔ teaches ts v k := by
  rw [criterion]
  constructor
  · intro h t ht
    obtain ⟨q,good,only⟩ := h t ht
    exact ⟨q.xs,q.bound,fun u hu eq => only u hu (fun x hx => (eq x hx).trans (good x hx))⟩
  · intro h t ht
    obtain ⟨xs,b,only⟩ := h t ht
    exact ⟨⟨xs,b,v t⟩,fun _ _ => rfl,only⟩

theorem alias (ts : List T) (v : T → X → Bool) (t u : T)
    (ht : t ∈ ts) (hu : u ∈ ts) (ne : u ≠ t) (same : ∀ x, v u x = v t x)
    (k n : Nat) : ¬Can (reply (matchesAll v k)) id n (World ts) := by
  intro win
  obtain ⟨_,_,only⟩ := (threshold ts v k).mp ⟨n,win⟩ t ht
  exact ne (only u hu (fun x _ => same x))

/-- The order of existential and universal quantification matters. -/
theorem incompatible (s : T → Prop) (a b : T → Prop)
    (left : ∃ t, s t ∧ a t) (right : ∃ u, s u ∧ b u)
    (exclusive : ∀ t, s t → a t → ¬ b t) :
    ((∃ t, s t ∧ a t) ∧ (∃ u, s u ∧ b u)) ∧ ¬∃ w, s w ∧ a w ∧ b w := by
  exact ⟨⟨left,right⟩,fun ⟨w,sw,aw,bw⟩ => exclusive w sw aw bw⟩

/-- A partial report can be used as an upper/lower test on a common row. -/
theorem supportBounds (m : X → T → Prop) (l u : T → Prop) (q : X)
    (sub : ∀ t, l t → u t) :
    ((∀ s, (∀ t, l t → s t) → (∀ t, s t → u t) → Yes m s q) ↔ Yes m l q) ∧
    ((∃ s, (∀ t, l t → s t) ∧ (∀ t, s t → u t) ∧ Yes m s q) ↔ Yes m u q) := by
  constructor
  · constructor
    · exact fun h => h l (fun _ z => z) sub
    · rintro ⟨t,ht,good⟩ _ e _
      exact ⟨t,e t ht,good⟩
  · constructor
    · rintro ⟨_,_,e,t,ht,good⟩
      exact ⟨t,e t ht,good⟩
    · exact fun y => ⟨u,sub,fun _ z => z,y⟩
end Bundle36

#print axioms Bundle36.threshold
#print axioms Bundle36.alias
#print axioms Bundle36.incompatible
#print axioms Bundle36.supportBounds
