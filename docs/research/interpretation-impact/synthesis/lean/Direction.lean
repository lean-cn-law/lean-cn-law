import Memo

/- Derived after the engineering direction check.  The observer is named.
   Neither inclusion of keys nor equality of outcomes authenticates a fact.
   The lower bound is for arbitrary tables accessible only by point lookup. -/
namespace S2Direction
open S2Transport S2Memo S2Route RuleGauge RuleGauge.Contest

variable {X Y K : Type}

def covers (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K) : Prop :=
  ∀ y, e y → ∃ x, d x ∧ old x = new y

def missing (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K) (k : K) :=
  image e new k ∧ ¬ image d old k

theorem coverage_iff (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K) :
    covers d e old new ↔ ∀ k, image e new k → image d old k := by
  constructor
  · rintro h _ ⟨y,ey,rfl⟩
    exact h y ey
  · intro h y ey
    exact h (new y) ⟨y,ey,rfl⟩

theorem coarsen {L : Type} (d : X → Prop) (e : Y → Prop) (old : X → K)
    (new : Y → K) (code : K → L) (ok : covers d e old new) :
    covers d e (code ∘ old) (code ∘ new) := by
  intro y ey
  obtain ⟨x,dx,eq⟩ := ok y ey
  exact ⟨x, dx, congrArg code eq⟩

-- Characterize all extra point-query sets. The distinguishing Boolean
-- function is permitted to vary on each unobserved table entry independently.
def sufficient (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K)
    (ask : K → Prop) : Prop :=
  ∀ f g : K → Bool, (∀ x, d x → f (old x) = g (old x)) →
    (∀ k, ask k → f k = g k) → ∀ y, e y → f (new y) = g (new y)

theorem minimum (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K)
    (ask : K → Prop) :
    sufficient d e old new ask ↔ ∀ k, missing d e old new k → ask k := by
  classical
  constructor
  · rintro safe k ⟨⟨y,ey,ky⟩,absent⟩
    apply Classical.byContradiction
    intro miss
    have bad := safe (fun _ => false) (fun u => decide (u = k))
      (by
        intro x dx
        have ne : old x ≠ k := fun eq => absent ⟨x,dx,eq⟩
        simp [ne])
      (by
        intro t ht
        have ne : t ≠ k := fun eq => miss (eq ▸ ht)
        simp [ne]) y ey
    simp [ky] at bad
  · intro pick f g haveOld haveExtra y ey
    by_cases h : image d old (new y)
    · obtain ⟨x,dx,hx⟩ := h
      rw [← hx]
      exact haveOld x dx
    · exact haveExtra _ (pick _ ⟨⟨y,ey,rfl⟩,h⟩)

theorem no_query (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K) :
    sufficient d e old new (fun _ => False) ↔ covers d e old new := by
  rw [minimum,coverage_iff]
  constructor
  · intro h k hk
    apply Classical.byContradiction
    intro neg
    exact h _ ⟨hk,neg⟩
  · exact fun h k hk => hk.2 (h k hk.1)

-- Once the target is independently known nonempty the offer cannot be empty.
theorem available (d : X → Prop) (e : Y → Prop) (old : X → K) (new : Y → K)
    (ok : covers d e old new) (ne : ∃ y, e y) : ∃ x, d x := by
  obtain ⟨y,ey⟩ := ne
  obtain ⟨x,dx,_⟩ := ok y ey
  exact ⟨x,dx⟩

section
variable (d : X → Prop) (e : Y → Prop) (u : X → Input) (v : Y → Input)
  (a : X → Evidence) (b : Y → Evidence)

-- Re-evaluate the independent entry gate on EACH endpoint. Incoming
-- evidence never travels in the table value.
theorem port_iff (left : ∀ x, d x → clearFor (a x))
    (right : ∀ y, e y → clearFor (b y)) :
    covers d e (key ∘ u) (key ∘ v) ↔
      ∀ y, e y → ∃ x, d x ∧ side (u x).subject = side (v y).subject ∧
        finalAt (a x) (u x) = finalAt (b y) (v y) := by
  constructor
  · intro h y ey
    obtain ⟨x,dx,hx⟩ := h y ey
    exact ⟨x,dx,(gated _ _ _ _ (left x dx) (right y ey)).mp hx⟩
  · intro h y ey
    obtain ⟨x,dx,hx⟩ := h y ey
    exact ⟨x,dx,(gated _ _ _ _ (left x dx) (right y ey)).mpr hx⟩

-- A given partial offer must be masked by the target domain. For each
-- available row the new report and the new check still belong to the target.
theorem target_check (left : ∀ x, d x → clearFor (a x))
    (right : ∀ y, e y → clearFor (b y))
    (report : Y → Disposal) (test : Y → Disposal → Prop)
    (stored : X → Disposal) (authentic : ∀ x, d x → stored x = finalAt (a x) (u x))
    (choose : Y → X)
    (maps : ∀ y, e y → d (choose y) ∧ key (u (choose y)) = key (v y)) :
    (∀ y, e y → U2147.Pass (stored (choose y)) (report y) (test y)) ↔
    (∀ y, e y → U2147.Pass (finalAt (b y) (v y)) (report y) (test y)) := by
  have eq : ∀ y, e y → stored (choose y) = finalAt (b y) (v y) := by
    intro y ey
    obtain ⟨dx,hk⟩ := maps y ey
    exact (authentic _ dx).trans
      (((gated _ _ _ _ (left _ dx) (right _ ey)).mp hk).2)
  exact ⟨fun h y ey => (eq y ey) ▸ h y ey,fun h y ey => (eq y ey).symm ▸ h y ey⟩
end

-- JM7/JM2 projection witness: only two phases, keeping all other
-- coordinates fixed. A larger table can cover a smaller one and yet
-- yield a different aggregate. This is not a historical factual assertion.
def doc (signed : Bool) : Input :=
  ⟨.documents, if signed then .signed else .named, .possible, few, false⟩

theorem one_way :
    let both := fun _ : Bool => True
    let small := fun b : Bool => b = false
    covers both small (key ∘ doc) (key ∘ doc) ∧
    ¬ covers small both (key ∘ doc) (key ∘ doc) ∧
    image both (value ∘ doc) ≠ image small (value ∘ doc) := by
  dsimp only
  refine ⟨fun b _ => ⟨b,trivial,rfl⟩, ?_, ?_⟩
  · intro h
    obtain ⟨b,hb,hk⟩ := h true trivial
    subst b
    change key (doc false) = key (doc true) at hk
    cases hk
  · intro h
    have hit : image (fun _ : Bool => True) (value ∘ doc) (value (doc true)) :=
      ⟨true,trivial,rfl⟩
    obtain ⟨b,hb,hv⟩ := h ▸ hit
    subst b
    change value (doc false) = value (doc true) at hv
    cases hv

-- HB96 to GZ27 eligibility after matching a signed completion. The
-- procedure/result distinction cannot be dropped in the evidentiary file.
theorem different_coordinates (i : Impact) (a : Alternatives) (l : Bool) :
    let x : Input := ⟨.result,.signed,i,a,l⟩
    let y : Input := ⟨.procedure,.signed,i,a,l⟩
    x.subject ≠ y.subject ∧ key x = key y := by
  constructor
  · change Subject.result ≠ Subject.procedure
    decide
  · rfl
end S2Direction
