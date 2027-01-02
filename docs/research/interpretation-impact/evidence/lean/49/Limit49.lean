import Prior48
namespace Limit49
open Compact30
variable {H : Type}
def actual (P : Test) (x : Stream) := ∀ n, P n x
def fixed {Y : Sort _} (g : Stream → Y) := ∀ x, ∃ n, ∀ y, matchTo n x y → g x = g y
def localAt (g : Stream → Prop) := ∀ x, g x → ∃ n, ∀ y, matchTo n x y → g y
def may (P : Test) (a : Stream → Prop) (n : Nat) := ∃ x, P n x ∧ a x
def must (P : Test) (a : Stream → Prop) (n : Nat) := ∀ x, P n x → a x

theorem closedMeet (P T : Test) (p : closed P) (t : closed T) :
    closed (fun i x => P i x ∧ T i x) := by
  intro i x no
  by_cases h : P i x
  · obtain ⟨n,f⟩ := t i x (fun y => no ⟨h,y⟩)
    exact ⟨n,fun z e c => f z e c.2⟩
  · obtain ⟨n,f⟩ := p i x h
    exact ⟨n,fun z e c => f z e c.1⟩

theorem mayLimit (P : Test) (a : Stream → Prop) (nest : nested P) (cls : closed P)
    (out : localAt (fun x => ¬a x)) :
    (∀ n, may P a n) ↔ ∃ x, actual P x ∧ a x := by
  have c := compact (fun n x => P n x ∧ a x)
    (fun i j l x h => ⟨nest i j l x h.1,h.2⟩)
    (closedMeet P (fun _ x => a x) cls (fun _ => out))
  constructor
  · intro h
    obtain ⟨x,g⟩ := c.mp h
    exact ⟨x, fun n => (g n).1, (g 0).2⟩
  · rintro ⟨x,g,h⟩ n
    exact ⟨x,g n,h⟩

theorem mustLimit (P : Test) (a : Stream → Prop) (nest : nested P) (cls : closed P)
    (inside : localAt a) :
    (∃ n, must P a n) ↔ ∀ x, actual P x → a x := by
  constructor
  · rintro ⟨n,h⟩ x f
    exact h x (f n)
  · intro h
    have cs : closed (fun _ x => ¬a x) := by
      intro _ x pos
      obtain ⟨n,f⟩ := inside x (Classical.byContradiction pos)
      exact ⟨n,fun y eq k => k (f y eq)⟩
    obtain ⟨n,j⟩ := finiteRefutation (fun n x => P n x ∧ ¬a x)
      (fun i j l x t => ⟨nest i j l x t.1,t.2⟩)
      (closedMeet _ _ cls cs)
      (by rintro ⟨x,fx⟩; exact (fx 0).2 (h x (fun k => (fx k).1)))
    exact ⟨n,fun x px => Classical.byContradiction fun c => j x ⟨px,c⟩⟩

/-- Entire answer vectors are compared at a single witness. -/
theorem imageLimit (P : Test) (g : Stream → H) (nest : nested P) (cls : closed P)
    (fc : fixed g) (a : H) :
    (∀ n, ∃ x, P n x ∧ g x = a) ↔ ∃ x, actual P x ∧ g x = a := by
  apply mayLimit P (fun x => g x = a) nest cls
  intro x ne
  obtain ⟨n,t⟩ := fc x
  exact ⟨n,fun y e v => ne ((t y e).trans v)⟩

theorem finiteWindow (P : Test) (g : Stream → H) (nest : nested P) (cls : closed P)
    (fc : fixed g) (ys : List H) :
    ∃ n, ∀ m, n ≤ m → ∀ a ∈ ys,
       (∃ x, P m x ∧ g x = a) ↔ ∃ x, actual P x ∧ g x = a := by
  induction ys with
  | nil => exact ⟨0,fun _ _ _ a => (List.not_mem_nil a).elim⟩
  | cons a ys ih =>
    obtain ⟨k,old⟩ := ih
    have step : ∃ n, ∀ m, n ≤ m → ((∃ x, P m x ∧ g x = a) ↔
         ∃ x, actual P x ∧ g x = a) := by
      by_cases yes : ∃ x, actual P x ∧ g x = a
      · exact ⟨0,fun m _ => ⟨fun _ => yes,fun z => (imageLimit P g nest cls fc a).mpr z m⟩⟩
      · obtain ⟨n,b⟩ := Classical.not_forall.mp (mt (imageLimit P g nest cls fc a).mp yes)
        exact ⟨n,fun m h => ⟨fun ⟨x,p,r⟩ => (b ⟨x,nest n m h x p,r⟩).elim,fun z => (yes z).elim⟩⟩
    obtain ⟨n,step⟩ := step
    refine ⟨max k n,?_⟩
    intro m l b mem
    rcases List.mem_cons.mp mem with e|r
    · subst b; exact step m (by omega)
    · exact old m (by omega) b r

/-- A nonempty release can already be sound at a finite stage. -/
theorem release (P : Test) (g : Stream → H) (n : Nat) (a : H)
    (ok : ∃ x, actual P x) (stable : ∀ x, P n x → g x = a) :
    (∃ x, actual P x ∧ g x = a) ∧ (∀ x, actual P x → g x = a) := by
  obtain ⟨x,h⟩ := ok
  exact ⟨⟨x,h,stable x (h n)⟩,fun y u => stable y (u n)⟩

/-- The state constraints can all be closed while the objective is not. -/
def zeros (n : Nat) (x : Stream) := ∀ i, i < n → x i = false
def spike (x : Stream) := ∃ i, x i = true

theorem escapeAnswer :
    nested zeros ∧ closed zeros ∧ (∀ n, may zeros spike n) ∧
    ¬∃ x, actual zeros x ∧ spike x := by
  refine ⟨fun _ _ l _ h i p => h i (by omega),?_,withoutClosure.2.1,?_⟩
  · intro i x no
    exact ⟨i,fun y e h => no fun j a => (e j a).trans (h j a)⟩
  · rintro ⟨x,h,a⟩
    exact withoutClosure.2.2 ⟨x,fun n => ⟨h n,a⟩⟩

def late (k n : Nat) (x : Stream) := n ≤ k ∨ x 0 = false
theorem noUniformDate (k : Nat) :
    nested (late k) ∧ closed (late k) ∧
    (∀ x, actual (late k) x → x 0 = false) ∧ ¬ must (late k) (fun x => x 0 = false) k := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j l x b
    exact b.imp_left fun r => Nat.le_trans l r
  · intro n x no
    exact ⟨1,fun y e h => no (h.imp_right fun v => (e 0 (by decide)).trans v)⟩
  · intro x h
    exact (h (k+1)).resolve_left (by omega)
  · intro f
    exact Bool.noConfusion (f (fun _ => true) (Or.inl (Nat.le_refl k)))
end Limit49

#print axioms Limit49.closedMeet
#print axioms Limit49.mayLimit
#print axioms Limit49.mustLimit
#print axioms Limit49.imageLimit
#print axioms Limit49.finiteWindow
#print axioms Limit49.release
#print axioms Limit49.escapeAnswer
#print axioms Limit49.noUniformDate
