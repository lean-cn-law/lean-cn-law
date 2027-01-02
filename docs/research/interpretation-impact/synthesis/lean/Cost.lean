import Std
import Joint

/- A cell is ONE already scoped, admissible positive support requirement.
   None of the following turns a missing proof into proof of non-compliance. -/
namespace S1Cost
variable {A : Type}

def gap (present : A → Bool) (plan : List A) : List A := plan.filter (fun a => !(present a))

def covers (present : A → Bool) (plan add : List A) : Prop :=
  ∀ a ∈ plan, present a = true ∨ a ∈ add

def sufficient (present : A → Bool) (plans : List (List A)) (add : List A) : Prop :=
  ∃ plan ∈ plans, covers present plan add

theorem mem_gap {g : A → Bool} {plan : List A} {a : A} :
    a ∈ gap g plan ↔ a ∈ plan ∧ g a = false := by
  simp [gap]

theorem covers_iff (g : A → Bool) (p x : List A) :
    covers g p x ↔ gap g p ⊆ x := by
  constructor
  · intro h a ha
    obtain ⟨hp,hf⟩ := mem_gap.mp ha
    rcases h a hp with ht|hx
    · exact False.elim (Bool.noConfusion (hf.symm.trans ht))
    · exact hx
  · intro h a ha
    cases e : g a with
    | true => exact .inl rfl
    | false => exact .inr (h (mem_gap.mpr ⟨ha,e⟩))

theorem gap_suffices (g : A → Bool) (p : List A) : covers g p (gap g p) :=
  (covers_iff g _ _).mpr (fun _ m => m)

theorem gap_le {g : A → Bool} {p x : List A} (nd : p.Nodup) (ok : covers g p x) :
    (gap g p).length ≤ x.length := by
  have sub : (gap g p).Sublist p := List.filter_sublist
  exact (sub.nodup nd).length_le_of_subset ((covers_iff g _ _).mp ok)

-- A nonempty family yields a minimum *in that family*; ties choose the first.
def select (g : A → Bool) : List (List A) → Option (List A)
  | [] => none
  | p :: ps =>
    match select g ps with
    | none => some p
    | some q => if (gap g p).length ≤ (gap g q).length then some p else some q

theorem select_none_iff (g : A → Bool) (ps : List (List A)) :
    select g ps = none ↔ ps = [] := by
  cases ps with
  | nil => simp [select]
  | cons p ps =>
    simp only [select]
    cases select g ps <;> simp
    split <;> simp

theorem select_optimal (g : A → Bool) (ps : List (List A)) (p : List A)
    (h : select g ps = some p) :
    p ∈ ps ∧ ∀ q ∈ ps, (gap g p).length ≤ (gap g q).length := by
  induction ps generalizing p with
  | nil => simp [select] at h
  | cons a rest ih =>
    rw [select] at h
    cases ht : select g rest with
    | none =>
      rw [ht] at h
      have empty := (select_none_iff _ _).mp ht
      cases h
      simp [empty]
    | some b =>
      rw [ht] at h
      obtain ⟨hb,best⟩ := ih b ht
      by_cases le : (gap g a).length ≤ (gap g b).length
      · simp [le] at h
        subst p
        refine ⟨by simp, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact Nat.le_refl _
        · exact Nat.le_trans le (best _ hq)
      · simp [le] at h
        subst p
        refine ⟨by simp [hb], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact Nat.le_of_lt (Nat.lt_of_not_ge le)
        · exact best _ hq

-- No assumption about monotonicity of the law. This is a union of
-- positive plans, each having no duplicate requirements.
theorem minimum (g : A → Bool) (ps : List (List A)) (p : List A)
    (normal : ∀ q ∈ ps, q.Nodup) (picked : select g ps = some p) :
    sufficient g ps (gap g p) ∧
    ∀ x, sufficient g ps x → (gap g p).length ≤ x.length := by
  obtain ⟨mem,least⟩ := select_optimal g ps p picked
  refine ⟨⟨p,mem,gap_suffices g p⟩, ?_⟩
  rintro x ⟨q,hq,hx⟩
  exact Nat.le_trans (least q hq) (gap_le (normal q hq) hx)

-- Semantic bridge. Soundness gives an upper bound and completeness gives the
-- lower bound. If either is missing the two claims must not be fused.
theorem semantic_minimum (g : A → Bool) (ps : List (List A)) (p : List A)
    (goal : List A → Prop)
    (sound : ∀ x, sufficient g ps x → goal x)
    (complete : ∀ x, goal x → sufficient g ps x)
    (normal : ∀ q ∈ ps, q.Nodup) (picked : select g ps = some p) :
    goal (gap g p) ∧ ∀ x, goal x → (gap g p).length ≤ x.length := by
  obtain ⟨up,lo⟩ := minimum g ps p normal picked
  exact ⟨sound _ up, fun x hx => lo x (complete _ hx)⟩

theorem impossible_iff (g : A → Bool) (ps : List (List A)) :
    select g ps = none ↔ ¬ ∃ x, sufficient g ps x := by
  rw [select_none_iff]
  constructor
  · rintro rfl ⟨_,_,absurd,_⟩
    simp at absurd
  · intro no
    cases ps with
    | nil => rfl
    | cons a rest => exact False.elim (no ⟨_,a,by simp,gap_suffices g a⟩)

-- If supports are grouped, a file can discharge more than one requirement.
-- Minimum number of atomic cells is therefore not a lower bound on file count.
theorem packet_counterexample :
    let p : List Bool := [false,true]
    let g : Bool → Bool := fun _ => false
    (gap g p).length = 2 ∧ covers g p (([()] : List Unit).flatMap (fun _ => p)) ∧
      ([()] : List Unit).length = 1 := by
  dsimp only
  exact ⟨rfl,fun _ h => .inr h,rfl⟩

-- A repeated requirement must not be charged twice.
theorem duplicate_counterexample :
    covers (fun _ => false) [true,true] [true] ∧
    (gap (fun _ => false) [true,true]).length > [true].length := by
  constructor
  · intro a h
    simp at h
    simp [h]
  · decide
end S1Cost
