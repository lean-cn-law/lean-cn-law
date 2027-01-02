import Basis50
namespace FiniteBasis50
open Basis50
variable {P F : Type} (ok : P → Prop) (uses : P → F → Prop) (legal : P → Prop)
def support := ∃ xs : List F, ∀ f, required uses legal f → f ∈ xs
def finiteFamily (n : Nat) :=
  ∃ d : Fin n → List F, family ok uses (fun i f => f ∈ d i) = legal

/-- Finiteness of the locally needed vocabulary is an extra condition on
top of the abstract decomposition into coherent interpretation profiles. -/
theorem finiteExact (n : Nat) :
    finiteFamily ok uses legal n ↔
      support uses legal ∧ (∀ p, legal p → ok p) ∧
        ∃ b : Fin n → P → Prop, soundBlocks ok uses legal b := by
  classical
  constructor
  · rintro ⟨d,e⟩
    have well : ∀ p, legal p → ok p := by
      intro p hp
      rw [← e] at hp
      obtain ⟨i,h,_⟩ := hp
      exact h
    refine ⟨⟨(List.finRange n).flatMap d,?_⟩,well,(splitExact ok uses legal well).mp
      ⟨fun i f => f ∈ d i,e⟩⟩
    rintro f ⟨p,h,u⟩
    rw [← e] at h
    obtain ⟨i,_,incl⟩ := h
    exact List.mem_flatMap.mpr ⟨i,by simp,incl f u⟩
  · rintro ⟨⟨xs,cover⟩,well,h⟩
    obtain ⟨d,e⟩ := (splitExact ok uses legal well).mpr h
    refine ⟨fun i => xs.filter (fun f => decide (d i f)),?_⟩
    funext p
    apply propext
    constructor
    · rintro ⟨i,hp,m⟩
      rw [← e]
      exact ⟨i,hp,fun f u => of_decide_eq_true (List.mem_filter.mp (m f u)).2⟩
    · intro l
      have inside := l
      rw [← e] at inside
      obtain ⟨i,hp,m⟩ := inside
      exact ⟨i,hp,fun f u => List.mem_filter.mpr
        ⟨cover f ⟨p,l,u⟩,decide_eq_true (m f u)⟩⟩

def sameSense (p : Bool × Bool) := p.1 = p.2
def occurrence (p : Bool × Bool) (f : Bool) := p.1 = f ∨ p.2 = f
def anyPair (_ : Bool × Bool) := True

theorem twoEnough : finiteFamily anyPair occurrence sameSense 2 := by
  refine ⟨fun i => [decide (i.val = 1)],?_⟩
  funext p
  apply propext
  constructor
  · rintro ⟨i,_,u⟩
    have l := List.mem_singleton.mp (u p.1 (Or.inl rfl))
    have r := List.mem_singleton.mp (u p.2 (Or.inr rfl))
    exact l.trans r.symm
  · intro h
    change p.1 = p.2 at h
    have take : ∃ i : Fin 2, decide (i.val = 1) = p.1 := by
      cases p.1
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨i,v⟩ := take
    exact ⟨i,trivial,fun f u => List.mem_singleton.mpr
      (u.elim (fun m => m.symm.trans v.symm) (fun m => m.symm.trans (h.symm.trans v.symm)))⟩

theorem twoNeeded (n : Nat) (can : finiteFamily anyPair occurrence sameSense n) : 2 ≤ n := by
  obtain ⟨d,e⟩ := can
  have pair : ∀ a b : Bool, a ≠ b → ∃ p, anyPair p ∧ ¬sameSense p ∧
      ∀ f, occurrence p f → occurrence (a,a) f ∨ occurrence (b,b) f := by
    intro a b ne
    exact ⟨(a,b),trivial,ne,fun _ u => u.imp (fun t => .inl t) (fun t => .inl t)⟩
  obtain ⟨j,h⟩ := packing anyPair occurrence sameSense (fun x : Bool => (x,x))
    (fun _ => rfl) pair (fun i f => f ∈ d i) e
  have ne : j false ≠ j true := fun eq => Bool.false_ne_true (h _ _ eq)
  have f := (j false).isLt
  have g := (j true).isLt
  omega

theorem infiniteVocabulary :
    (∃ d : Nat → Prop, generate (fun _ => True) (fun p f : Nat => p = f) d =
      (fun _ => True)) ∧
    ∀ n, ¬finiteFamily (fun _ => True) (fun p f : Nat => p = f) (fun _ => True) n := by
  refine ⟨⟨fun _ => True,funext fun _ => propext ⟨fun _ => trivial,fun _ =>
    ⟨trivial,fun _ _ => trivial⟩⟩⟩,?_⟩
  intro n c
  obtain ⟨xs,m⟩ := ((finiteExact _ _ _ _).mp c).1
  have bound (ys : List Nat) : ∀ j ∈ ys, j ≤ ys.sum := by
    induction ys with
    | nil => intro j h;cases h
    | cons a t ih =>
      intro j u
      rw [List.sum_cons]
      rcases List.mem_cons.mp u with rfl|e
      · omega
      · have := ih j e;omega
  have := bound xs (xs.sum+1) (m _ ⟨_,trivial,rfl⟩)
  omega
end FiniteBasis50

#print axioms FiniteBasis50.finiteExact
#print axioms FiniteBasis50.twoEnough
#print axioms FiniteBasis50.twoNeeded
#print axioms FiniteBasis50.infiniteVocabulary
