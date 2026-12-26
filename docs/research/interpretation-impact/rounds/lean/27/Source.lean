namespace Source27
open Reach27 Generate27
variable {N A Y : Type}
theorem allowed (nodes : List N) (opts : N → List A) (w : N → A) :
    fits (nodes.map opts) (nodes.map w) ↔ ∀ i ∈ nodes, w i ∈ opts i := by
  induction nodes with
  | nil => simp [fits]
  | cons k ks ih => simp [fits,ih]

theorem realize [DecidableEq N] (fallback : A) (nodes : List N)
    (opts : N → List A) (xs : List A) (nd : nodes.Nodup)
    (h : fits (nodes.map opts) xs) : ∃ w : N → A, nodes.map w = xs := by
  induction nodes generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => fallback,rfl⟩
    | cons => exact False.elim h
  | cons k ks ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x ys =>
      obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
      have tail : fits (ks.map opts) ys := h.2
      obtain ⟨w,a⟩ := ih ys uniq tail
      let g := fun j => if j = k then x else w j
      have eq : ks.map g = ks.map w := by
        apply List.map_congr_left
        intro j m
        have ne : j ≠ k := fun e => absent (e ▸ m)
        simp [g,ne]
      exact ⟨g,by rw [List.map_cons,eq,a];simp [g]⟩

def licensed (S : N → Prop) (E : N → N → Prop) (ok : N → A → Prop)
    (J : (N → A) → Prop) (w : N → A) :=
  (∀ i, Seen S E i → ok i (w i)) ∧ J w

theorem sourceExact [DecidableEq N] (fallback : A)
    (S : N → Prop) (E : N → N → Prop) (ok : N → A → Prop) (J : (N → A) → Prop)
    (nodes : List N) (nd : nodes.Nodup)
    (reached : ∀ i ∈ nodes, Seen S E i) (closed : Closed S E (· ∈ nodes))
    (opts : N → List A) (localExact : ∀ i, Seen S E i → ∀ a, a ∈ opts i ↔ ok i a)
    (C : List A → Bool) (coherent : ∀ w : N → A, C (nodes.map w) = true ↔ J w)
    (xs : List A) :
    xs ∈ gen (nodes.map opts) C ↔ ∃ w, licensed S E ok J w ∧ nodes.map w = xs := by
  rw [exactGen]
  constructor
  · rintro ⟨f,c⟩
    obtain ⟨w,rfl⟩ := realize fallback nodes opts xs nd f
    exact ⟨w,⟨fun i h => (localExact i h _).mp ((allowed nodes opts w).mp f i (least closed h)),
      (coherent w).mp c⟩,rfl⟩
  · rintro ⟨w,⟨l,j⟩,rfl⟩
    exact ⟨(allowed nodes opts w).mpr (fun i m =>
       (localExact i (reached i m) _).mpr (l i (reached i m))), (coherent w).mpr j⟩

theorem duplicatesBreak : fits ([[true,false],[true,false]] : List (List Bool)) [false,true] ∧
    ¬ ∃ w : Unit → Bool, [(),()].map w = [false,true] := by
  constructor
  · simp [fits]
  · rintro ⟨w,h⟩
    simp at h

theorem liftOutput (X : Type) (P : X → Prop) (rows : List (List A))
    (repr : X → List A) (out : List A → Y) (truth : X → Y)
    (exactRows : ∀ t, t ∈ rows ↔ ∃ x, P x ∧ repr x = t)
    (faithful : ∀ x, P x → out (repr x) = truth x) (y : Y) :
    y ∈ rows.map out ↔ ∃ x, P x ∧ truth x = y := by
  constructor
  · intro h
    obtain ⟨t,a,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,b,rfl⟩ := (exactRows _).mp a
    exact ⟨x,b,(faithful x b).symm⟩
  · rintro ⟨x,a,rfl⟩
    exact List.mem_map.mpr ⟨repr x,(exactRows _).mpr ⟨x,a,rfl⟩,faithful x a⟩
end Source27

#print axioms Source27.allowed
#print axioms Source27.realize
#print axioms Source27.sourceExact
#print axioms Source27.duplicatesBreak
#print axioms Source27.liftOutput
