import Transfer

namespace Safe46
variable {W I V : Type} (t : Ticket W I V)

-- Executable mask. The caller must validate identity, direction and witness
-- before setting granted. A false gate never counts as a negative answer.
def runMask (xs : List W) (granted : I → Bool) (eq : I → W → Bool) (i : I) :=
  keepB (granted i) xs (eq i) = false

theorem mask_spec (xs : List W) (g : I → Bool) (a : I → W → Bool)
    (hg : ∀ i, g i = true ↔ t.valid i)
    (ha : ∀ i w, w ∈ xs → (a i w = true ↔ t.old i = t.fresh w i)) (i : I) :
    runMask xs g a i ↔ Need t (fun w => w ∈ xs) i := by
  rw [Need, ← table t xs i (g i) (a i) (hg i) (ha i)]
  simp [runMask]

-- This statement checks actual output functions against the reference,
-- conditional on a complete mapping of the table to the observation.
theorem end_to_end (xs : List W) (g : I → Bool) (a : I → W → Bool)
    (hg : ∀ i, g i = true ↔ t.valid i)
    (ha : ∀ i w, w ∈ xs → (a i w = true ↔ t.old i = t.fresh w i))
    (D : W → Prop) (live : Live D) (nonempty : ∃ w, w ∈ xs) :
    Correct t D (runMask xs g a) ↔
      ∀ i, t.valid i → Bad t D i → ∃ w ∈ xs, t.old i ≠ t.fresh w i := by
  have eq : runMask xs g a = Need t (fun w => w ∈ xs) :=
    funext fun i => propext (mask_spec t xs g a hg ha i)
  rw [eq]
  exact last_witness t nonempty live

-- A sufficient way to establish reflection without querying the full new output.
-- A trusted invariant column and a representative of every attainable key suffice.
theorem factor {K : Type} (D : W → Prop) (xs : List W)
    (f : I → W → K)
    (rep : ∀ i, t.valid i → ∀ w, D w → ∃ x ∈ xs, f i x = f i w)
    (stable : ∀ i, t.valid i → ∀ w x, D w → x ∈ xs → f i x = f i w →
      t.fresh x i = t.fresh w i) :
    ∀ i, t.valid i → Bad t D i → ∃ w ∈ xs, t.old i ≠ t.fresh w i := by
  rintro i v ⟨w,ok,n⟩
  obtain ⟨x,hx,p⟩ := rep i v w ok
  exact ⟨x,hx,fun h => n (h.trans (stable i v w x ok hx p))⟩

-- The same rows serve multiple goals. For rechecking, each independent
-- coordinate may have a different witness. Do not infer joint realizability.
theorem single_false_negative (D : W → Prop) (xs : List W) (l : Live D)
    (ne : ∃ w, w ∈ xs) {i : I} (v : t.valid i)
    (defect : Bad t D i) (miss : ∀ x ∈ xs, t.old i = t.fresh x i) :
    ¬ Correct t D (Need t (fun w => w ∈ xs)) := by
  intro c
  obtain ⟨x,hx,n⟩ := (last_witness t ne l).1 c i v defect
  exact n (miss x hx)

-- Each branch can have the same possible values, yet their joint sets can differ.
def diagonal (x y : Bool) := x = y
def opposite (x y : Bool) := x ≠ y
theorem joint :
    (∀ x, (∃ y, diagonal x y) ∧ (∃ y, opposite x y)) ∧
    (∀ y, (∃ x, diagonal x y) ∧ (∃ x, opposite x y)) ∧
    ¬ (∀ x y, diagonal x y ↔ opposite x y) := by
  refine ⟨fun x => ⟨⟨x,rfl⟩,⟨!x,?_⟩⟩, fun y => ⟨⟨y,rfl⟩,⟨!y,?_⟩⟩,?_⟩
  · cases x <;> unfold opposite <;> decide
  · cases y <;> unfold opposite <;> decide
  · intro h
    exact (h true true).mp rfl rfl

-- Any hidden upstream change can defeat a monitor if it is allowed to see
-- only a shared Boolean. Other signals must separate these cases to be exact.
theorem blind {K : Type} (observed : W → K) (target : W → V)
    {x y : W} (o : observed x = observed y) (d : target x ≠ target y) :
    ¬ ∃ decode : K → V, ∀ w, decode (observed w) = target w := by
  rintro ⟨decode,h⟩
  exact d ((h x).symm.trans ((congrArg decode o).trans (h y)))

-- A general compositional certificate for the calculator only. Stable input
-- is unnecessary if the consumer masks that difference. Requiring both
-- equal inputs and equal programs rejects legitimate reuse.
theorem pipeline {X Y : Type} (D : W → Prop) (a : X) (b : W → Y)
    (old : X → V) (fresh : W → Y → V) (bridge : W → X → Y → Prop)
    (linked : ∀ w, D w → bridge w a (b w))
    (respect : ∀ w, D w → ∀ x y, bridge w x y → old x = fresh w y) :
    ∀ w, D w → old a = fresh w (b w) :=
  fun w h => respect w h a _ (linked w h)

end Safe46
