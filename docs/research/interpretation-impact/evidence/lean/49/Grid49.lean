import Uniform49
namespace Grid49
open Limit49 Compact30 Uniform49
variable {H V : Type}
def consBit (b : Bool) (x : Stream) : Stream
  | 0 => b
  | i+1 => x i
def grid : Nat → List Stream
  | 0 => [fun _ => false]
  | n+1 => (grid n).flatMap fun x => [consBit false x,consBit true x]

theorem represent (n : Nat) (x : Stream) :
    ∃ y ∈ grid n, matchTo n x y := by
  induction n generalizing x with
  | zero => exact ⟨_,List.mem_cons_self,fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨y,m,e⟩ := ih (fun i => x (i+1))
    refine ⟨consBit (x 0) y,List.mem_flatMap.mpr ⟨y,m,?_⟩,?_⟩
    · cases x 0 <;> simp
    · intro i lt
      cases i with
      | zero => rfl
      | succ i => exact e i (by omega)

theorem finiteImage (g : Stream → H) (fg : fixed g) :
    ∃ ys : List H, ∀ x, g x ∈ ys := by
  obtain ⟨n,h⟩ := uniformModulus g fg
  refine ⟨(grid n).map g,?_⟩
  intro x
  obtain ⟨y,m,e⟩ := represent n x
  exact List.mem_map.mpr ⟨y,m,(h x y e).symm⟩

theorem allImages (P : Test) (g : Stream → H) (nest : nested P) (cls : closed P)
    (fg : fixed g) :
    ∃ n, ∀ m, n ≤ m → ∀ a, (∃ x, P m x ∧ g x = a) ↔ ∃ x, actual P x ∧ g x = a := by
  obtain ⟨ys,hy⟩ := finiteImage g fg
  obtain ⟨n,h⟩ := finiteWindow P g nest cls fg ys
  refine ⟨n,?_⟩
  intro m l a
  constructor
  · rintro ⟨x,px,rfl⟩
    exact (h m l _ (hy x)).mp ⟨x,px,rfl⟩
  · rintro ⟨x,fx,rfl⟩
    exact ⟨x,fx m,rfl⟩

variable (p : Nat → Stream → Bool) (g : Stream → H) (o : Nat → Stream → V)
def width (n r : Nat) := ∀ x y, matchTo r x y →
  p n x = p n y ∧ g x = g y ∧ ∀ i, i < n → o i x = o i y
def domain : Test := fun n x => p n x = true

variable [DecidableEq H] [DecidableEq V]
def check (n r : Nat) : Bool :=
  (grid r).all fun x => (grid r).all fun y =>
    !(p n x && p n y && (List.range n).all fun i => decide (o i x = o i y)) ||
       decide (g x = g y)

theorem onGrid (n r : Nat) :
    check p g o n r = true ↔ ∀ x ∈ grid r, ∀ y ∈ grid r, p n x = true → p n y = true →
      (∀ i, i < n → o i x = o i y) → g x = g y := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro h x a y b px py same
    rcases h x a y b with no|yes
    · have u : (List.range n).all (fun i => decide (o i x = o i y)) = true :=
        List.all_eq_true.mpr (fun i e => decide_eq_true (same i (List.mem_range.mp e)))
      simp [px,py,u] at no
    · exact yes
  · intro h x a y b
    cases t : (p n x && p n y && (List.range n).all fun i => decide (o i x = o i y)) with
    | false => exact Or.inl rfl
    | true =>
      obtain ⟨m,w⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨px,py⟩ := Bool.and_eq_true_iff.mp m
      exact .inr (h x a y b px py fun i l =>
        of_decide_eq_true (List.all_eq_true.mp w i (List.mem_range.mpr l)))

theorem checkExact (n r : Nat) (w : width p g o n r) :
    check p g o n r = true ↔ ready (domain p) g o n := by
  rw [onGrid]
  constructor
  · intro h x y px py eq
    obtain ⟨u,mu,eu⟩ := represent r x
    obtain ⟨v,mv,ev⟩ := represent r y
    obtain ⟨pu,gu,ou⟩ := w _ _ eu
    obtain ⟨pv,gv,ov⟩ := w _ _ ev
    exact gu.trans ((h u mu v mv (pu.symm.trans px) (pv.symm.trans py)
      (fun i l => (ou i l).symm.trans ((eq i l).trans (ov i l)))).trans gv.symm)
  · exact fun h x _ y _ => h x y

theorem stopping (r : Nat → Nat) (w : ∀ n, width p g o n (r n))
    (nest : nested (domain p)) :
    separate (domain p) g o ↔ ∃ n, check p g o n (r n) = true := by
  have cls : closed (domain p) := fun i x nx =>
    ⟨r i,fun y e py => nx (((w i x y e).1).trans py)⟩
  have f : fixed g := fun x => ⟨r 0,fun y e => (w 0 x y e).2.1⟩
  have b : ∀ i, fixed (o i) := fun i x =>
    ⟨r (i+1),fun y e => (w (i+1) x y e).2.2 i (by omega)⟩
  rw [finiteSeparation _ _ _ nest cls f b]
  exact exists_congr fun n => (checkExact _ _ _ n (r n) (w n)).symm

theorem narrowGrid :
    check (fun _ _ => true) (fun x => x 1) (fun _ _ => false) 0 1 = true ∧
    ¬ready (fun _ _ => True) (fun x => x 1) (fun _ _ => false) 0 := by
  refine ⟨by decide,?_⟩
  intro h
  exact Bool.noConfusion (h (fun _ => false) (fun _ => true) trivial trivial (fun _ _ => rfl))
end Grid49

#print axioms Grid49.represent
#print axioms Grid49.finiteImage
#print axioms Grid49.allImages
#print axioms Grid49.onGrid
#print axioms Grid49.checkExact
#print axioms Grid49.stopping
#print axioms Grid49.narrowGrid
