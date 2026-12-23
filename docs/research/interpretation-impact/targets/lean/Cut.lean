import Discover

namespace Cut
open Discover
variable {W F V Y : Type}
    (ws : List W) (readField : W → F → V) (fields : List F) (target : W → Y)

def contrast (x y : W) : Prop := x ∈ ws ∧ y ∈ ws ∧ target x ≠ target y
def change (x y : W) (i : F) : Prop :=
  i ∈ fields ∧ readField x i ≠ readField y i

def hides (drop : F → Prop) : Prop :=
  ∃ x y, contrast ws target x y ∧ ∀ i, change readField fields x y i → drop i

theorem agree (s : List F) (x y : W) :
    observe readField s x = observe readField s y ↔
      ∀ i ∈ s, readField x i = readField y i := by
  induction s with
  | nil => simp [observe]
  | cons a t ih =>
    unfold observe at *
    simp [ih]

-- A single pass over contrasts generates the forbidden deletion sets.
theorem cut_iff [DecidableEq V] [DecidableEq Y] (keep : F → Bool) (cost : W × W → Nat) :
    search ws (observe readField (fields.filter keep)) target cost ≠ none ↔
    hides ws readField fields target (fun i => keep i = false) := by
  rw [Ne,search_none]
  constructor
  · intro h
    unfold sameOn at h
    obtain ⟨x,hx,y,hy,eq,ne⟩ := Classical.byContradiction
      (p := ∃ x ∈ ws, ∃ y ∈ ws, observe readField (fields.filter keep) x =
        observe readField (fields.filter keep) y ∧ target x ≠ target y)
      (fun n => h (fun u hu v hv e => Classical.byContradiction
        (fun d => n ⟨u,hu,v,hv,e,d⟩)))
    refine ⟨x,y,⟨hx,hy,ne⟩,?_⟩
    rintro i ⟨mem,d⟩
    cases t : keep i with
    | false => rfl
    | true => exact (d ((agree readField _ x y).mp eq i (List.mem_filter.mpr ⟨mem,t⟩))).elim
  · rintro ⟨x,y,⟨hx,hy,ne⟩,small⟩ h
    apply ne
    apply h x hx y hy
    apply (agree readField _ x y).mpr
    intro i hi
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    exact Classical.byContradiction fun d => Bool.noConfusion (b.symm.trans (small i ⟨a,d⟩))

def sub (u v : F → Prop) := ∀ i, u i → v i
def minimal (P : (F → Prop) → Prop) (s : F → Prop) :=
  P s ∧ ∀ t, P t → sub t s → sub s t

-- No monotonicity of the underlying legal consequence is assumed.
theorem minimal_hides (s : F → Prop) :
    minimal (hides ws readField fields target) s ↔
    (∃ x y, contrast ws target x y ∧ s = change readField fields x y) ∧
    ∀ x y, contrast ws target x y → sub (change readField fields x y) s →
      sub s (change readField fields x y) := by
  constructor
  · rintro ⟨⟨x,y,c,d⟩,least⟩
    have self : ∀ u v, contrast ws target u v →
        hides ws readField fields target (change readField fields u v) :=
      fun u v h => ⟨u,v,h,fun _ e => e⟩
    refine ⟨⟨x,y,c,?_⟩, fun u v h => least _ (self u v h)⟩
    funext i
    exact propext ⟨least _ (self x y c) d i,d i⟩
  · rintro ⟨⟨x,y,c,rfl⟩,minc⟩
    refine ⟨⟨x,y,c,fun _ h => h⟩,?_⟩
    rintro t ⟨u,v,h,d⟩ ts i e
    exact d i (minc u v h (fun j hj => ts j (d j hj)) i e)

-- If domain evidence is open, a genuine collision persists under enlargement.
theorem persists {larger : List W} (subdomain : ∀ x ∈ ws, x ∈ larger)
    (drop : F → Prop) (h : hides ws readField fields target drop) :
    hides larger readField fields target drop := by
  obtain ⟨x,y,⟨hx,hy,ne⟩,d⟩ := h
  exact ⟨x,y,⟨subdomain _ hx,subdomain _ hy,ne⟩,d⟩
end Cut

#print axioms Cut.agree
#print axioms Cut.cut_iff
#print axioms Cut.minimal_hides
#print axioms Cut.persists
