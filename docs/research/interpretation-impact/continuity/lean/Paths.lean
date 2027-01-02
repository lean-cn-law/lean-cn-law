import Bundles

namespace Nested
open Safe46
variable {W I V K A : Type}

-- An observation of a rule partitions feasible worlds. Its values can be
-- paths, labelled residuals, or a finer jointly sufficient key.
def Covers (key : W → K) (D L : W → Prop) : Prop :=
  ∀ w, D w → ∃ x, L x ∧ key x = key w

def Uniform (key : W → K) (D L : W → Prop) : Prop :=
  ∀ label : K → Bool, (∀ x, L x → label (key x) = true) →
    ∀ w, D w → label (key w) = true

theorem uniform_iff (key : W → K) (D L : W → Prop) :
    Uniform key D L ↔ Covers key D L := by
  classical
  constructor
  · intro test w dw
    let label := fun k => decide (∃ x, L x ∧ key x = k)
    have ht : ∀ x, L x → label (key x) = true :=
      fun x hx => decide_eq_true ⟨x,hx,rfl⟩
    exact of_decide_eq_true (test label ht w dw)
  · intro cover label passes w dw
    obtain ⟨x,hx,eq⟩ := cover w dw
    rw [← eq]
    exact passes x hx

theorem exactCover (t : Ticket W I V) (key : W → K) {D L : W → Prop}
    (live : Live D) (sub : Sub L D) (cover : Covers key D L)
    (respects : ∀ i, t.valid i → ∀ u v, D u → D v → key u = key v →
      t.fresh u i = t.fresh v i) :
    (∀ i, Need t D i ↔ Need t L i) ∧ Correct t D (Need t L) := by
  obtain ⟨w,d⟩ := live
  obtain ⟨x,hx,_⟩ := cover w d
  have full : ∀ i, t.valid i → Bad t D i → Bad t L i := by
    rintro i ok ⟨u,du,ne⟩
    obtain ⟨v,hv,eq⟩ := cover u du
    exact ⟨v,hv,fun h => ne (h.trans (respects i ok v u (sub v hv) du eq))⟩
  exact ⟨(exact_reduction t sub ⟨x,hx⟩).2 full,
    (last_witness t ⟨x,hx⟩ ⟨w,d⟩).2 full⟩

-- Keep the last actual member for each key. Never assemble new worlds.
def retain [DecidableEq K] (key : W → K) : List W → List W
  | [] => []
  | w :: ws => if key w ∈ ws.map key then retain key ws else w :: retain key ws

variable [DecidableEq K]
theorem contained (key : W → K) (xs : List W) : retain key xs ⊆ xs := by
  induction xs with
  | nil => simp [retain]
  | cons w ws ih =>
    intro u hu
    simp only [retain] at hu
    split at hu
    · exact List.mem_cons_of_mem _ (ih hu)
    · rcases List.mem_cons.mp hu with h|h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih h)

theorem key_mem (key : W → K) (xs : List W) (k : K) :
    k ∈ (retain key xs).map key ↔ k ∈ xs.map key := by
  induction xs with
  | nil => simp [retain]
  | cons w ws ih =>
    rw [retain]
    split
    · rename_i h
      rw [ih,List.map_cons,List.mem_cons]
      exact ⟨Or.inr, fun z => z.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem unique (key : W → K) (xs : List W) : ((retain key xs).map key).Nodup := by
  induction xs with
  | nil => simp [retain]
  | cons w ws ih =>
    rw [retain]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun z => h ((key_mem key ws _).mp z), ih⟩

theorem retained (key : W → K) (xs : List W) :
    Covers key (fun w => w ∈ xs) (fun w => w ∈ retain key xs) := by
  intro w h
  exact List.mem_map.mp ((key_mem key xs _).mpr (List.mem_map.mpr ⟨w,h,rfl⟩))

theorem smallest (key : W → K) (xs ys : List W)
    (covers : Uniform key (fun w => w ∈ xs) (fun w => w ∈ ys)) :
    (retain key xs).length ≤ ys.length := by
  have h : (retain key xs).map key ⊆ ys.map key := by
    intro k hk
    obtain ⟨u,hx,eq⟩ := List.mem_map.mp ((key_mem key xs _).mp hk)
    obtain ⟨v,hy,eq'⟩ := (uniform_iff key _ _).mp covers u hx
    exact List.mem_map.mpr ⟨v,hy,eq'.trans eq⟩
  simpa only [List.length_map] using (unique key xs).length_le_of_subset h

inductive Tree (A V : Type) where
  | leaf (v : V)
  | fork (test : A) (yes no : Tree A V)

def walk (read : W → A → Bool) (w : W) : Tree A V → List Bool
  | .leaf _ => []
  | .fork a l r => if read w a then true :: walk read w l else false :: walk read w r

def run (read : W → A → Bool) (w : W) : Tree A V → V
  | .leaf v => v
  | .fork a l r => if read w a then run read w l else run read w r

theorem path_value (read : W → A → Bool) (u v : W) (t : Tree A V)
    (e : walk read u t = walk read v t) : run read u t = run read v t := by
  induction t with
  | leaf => rfl
  | fork a l r left right =>
    cases h : read u a <;> cases g : read v a <;> simp [walk,run,h,g] at e ⊢
    · exact right e
    · exact left e

theorem tree_exact (read : W → A → Bool) (t : Tree A (I → V))
    (old : I → V) (valid : I → Prop) (xs : List W) (live : ∃ w, w ∈ xs) :
    let k := fun w => walk read w t
    let job : Ticket W I V := ⟨old,fun w => run read w t,valid⟩
    (∀ i, Need job (fun w => w ∈ xs) i ↔ Need job (fun w => w ∈ retain k xs) i) ∧
    Correct job (fun w => w ∈ xs) (Need job (fun w => w ∈ retain k xs)) := by
  intro k job
  apply exactCover job k live (fun _ hw => contained k xs hw) (retained k xs)
  intro i _ u v _ _ e
  exact congrFun (path_value read u v t e) i
end Nested
