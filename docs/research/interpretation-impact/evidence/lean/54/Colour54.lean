import Basis50
import Std

namespace Colour54
open Basis50
variable {P F I : Type} (ok : P → Prop) (uses : P → F → Prop) (L : P → Prop)

-- Vertices are independently licensed readings. A hyperedge supplies
-- every feature of one prohibited parse, possibly from several readings.
def edge (s : Subtype L → Prop) : Prop :=
  ∃ p, ok p ∧ ¬L p ∧ ∀ f, uses p f → ∃ x, s x ∧ uses x.val f

def proper (c : Subtype L → I) : Prop :=
  ∀ s, edge ok uses L s → ∀ i, ¬∀ x, s x → c x = i

def colours (I : Type) := ∃ c : Subtype L → I, proper ok uses L c
def realises (I : Type) := ∃ d : I → F → Prop, family ok uses d = L

theorem construct (h : ∀ p, L p → ok p) (c : Subtype L → I)
    (safe : proper ok uses L c) :
    family ok uses (fun i f => ∃ x, c x = i ∧ uses x.val f) = L := by
  apply funext
  intro p
  apply propext
  constructor
  · rintro ⟨i,op,gen⟩
    exact Classical.byContradiction fun n =>
      safe (fun x => c x = i) ⟨p,op,n,gen⟩ i (fun _ z => z)
  · intro l
    exact ⟨c ⟨p,l⟩,h p l,fun _ z => ⟨⟨p,l⟩,rfl,z⟩⟩

theorem exact (I : Type) :
    realises ok uses L I ↔ (∀ p, L p → ok p) ∧ colours ok uses L I := by
  constructor
  · rintro ⟨d,h⟩
    have a (x : Subtype L) : ∃ i, generate ok uses (d i) x.val := by
      change family ok uses d x.val
      rw [h]
      exact x.property
    let c := fun x => Classical.choose (a x)
    have g (x) : generate ok uses (d (c x)) x.val := Classical.choose_spec (a x)
    refine ⟨fun p l => (g ⟨p,l⟩).1,c,?_⟩
    rintro s ⟨p,op,n,u⟩ i mono
    apply n
    rw [← h]
    refine ⟨i,op,?_⟩
    intro f m
    obtain ⟨x,b,z⟩ := u f m
    rw [← mono x b]
    exact (g x).2 f z
  · rintro ⟨a,c,g⟩
    exact ⟨_,construct ok uses L a c g⟩

-- To certify a proposed minimum it suffices to rule out one smaller palette.
theorem oneBelow {n : Nat} (good : realises ok uses L (Fin (n+1))) :
    (∀ m, realises ok uses L (Fin m) → n+1 ≤ m) ↔ ¬ colours ok uses L (Fin n) := by
  constructor
  · intro a h
    exact (Nat.not_succ_le_self n) (a n ((exact ok uses L _).mpr
      ⟨((exact ok uses L _).mp good).1,h⟩))
  · intro bad m hm
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨_,c,v⟩ := (exact ok uses L _).mp hm
    apply bad
    refine ⟨fun p => (⟨(c p).val,by have := (c p).isLt; omega⟩ : Fin n),?_⟩
    intro s e i mono
    by_cases b : i.val < m
    · exact v s e ⟨i.val,b⟩ (fun x hx => Fin.ext (congrArg (fun q : Fin n => q.val) (mono x hx)))
    · obtain ⟨p,op,u,r⟩ := e
      -- A zero-feature prohibited parse can forbid even an unused colour.
      by_cases mm : 0 < m
      · apply v s ⟨p,op,u,r⟩ ⟨0,mm⟩
        intro x hx
        have eq : (c x).val = i.val := congrArg (fun q : Fin n => q.val) (mono x hx)
        have := (c x).isLt
        omega
      · obtain ⟨_,c',v'⟩ := (exact ok uses L _).mp good
        apply v' s ⟨p,op,u,r⟩ ⟨0,by omega⟩
        intro x _
        have := (c x).isLt
        omega

-- Extract no more witnesses than the number of demanded features.
theorem pick {X : Type} (s : X → Prop) (u : X → F → Prop) (fs : List F)
    (all : ∀ f ∈ fs, ∃ x, s x ∧ u x f) :
    ∃ ys : List X, ys.length ≤ fs.length ∧ (∀ x ∈ ys, s x) ∧
      ∀ f ∈ fs, ∃ x ∈ ys, u x f := by
  induction fs with
  | nil => exact ⟨[],by simp⟩
  | cons f fs ih =>
    obtain ⟨y,sy,q⟩ := all f (by simp)
    obtain ⟨ys,b,z,t⟩ := ih (fun g hg => all g (List.mem_cons_of_mem _ hg))
    refine ⟨y::ys,by simp [b],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|m
      · exact e.symm ▸ sy
      · exact z x m
    · intro g hg
      rcases List.mem_cons.mp hg with e|m
      · exact ⟨y,by simp,e.symm ▸ q⟩
      · obtain ⟨x,l,r⟩ := t g m
        exact ⟨x,List.mem_cons_of_mem _ l,r⟩

def narrow (k : Nat) := ∀ p, ok p → ¬ L p →
  ∃ fs : List F, fs.length ≤ k ∧ ∀ f, uses p f ↔ f ∈ fs

theorem localTest (k : Nat) (width : narrow ok uses L k) (c : Subtype L → I) :
    proper ok uses L c ↔ ∀ xs : List (Subtype L), xs.length ≤ k →
      edge ok uses L (· ∈ xs) → ∀ i, ¬∀ x ∈ xs, c x = i := by
  constructor
  · exact fun g xs _ e => g _ e
  · rintro g s ⟨p,a,n,u⟩ i m
    obtain ⟨fs,b,v⟩ := width p a n
    obtain ⟨xs,l,sub,e⟩ := pick s (fun x f => uses x.val f) fs
      (fun f h => u f ((v f).mpr h))
    exact g xs (Nat.le_trans l b) ⟨p,a,n,fun f h => e f ((v f).mp h)⟩ i
      (fun x hx => m x (sub x hx))

-- No number of dictionaries can undo a spurious parse already forced by one reading.
theorem obstruction (h : ∀ p, L p → ok p) :
    (∃ (I : Type), realises ok uses L I) ↔
      ∀ x : Subtype L, ¬ edge ok uses L (· = x) := by
  constructor
  · rintro ⟨I,hI⟩ x e
    obtain ⟨_,c,g⟩ := (exact ok uses L I).mp hI
    exact g _ e (c x) (fun _ u => congrArg c u)
  · intro no
    apply Exists.intro (Subtype L)
    refine (exact ok uses L _).mpr ⟨h,id,?_⟩
    rintro s ⟨p,a,n,z⟩ i m
    apply no i
    refine ⟨p,a,n,?_⟩
    intro f v
    obtain ⟨x,t,u⟩ := z f v
    exact ⟨x,m x t,u⟩
end Colour54

#print axioms Colour54.construct
#print axioms Colour54.exact
#print axioms Colour54.oneBelow
#print axioms Colour54.pick
#print axioms Colour54.localTest
#print axioms Colour54.obstruction
