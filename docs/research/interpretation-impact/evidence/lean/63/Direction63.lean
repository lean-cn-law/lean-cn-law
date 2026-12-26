import Dual63
/-!
Every pair has some evidence separating the positive case from the negative one.
Does one finite positive vocabulary suffice? A failure has one infinite boundary,
not just a different unrelated failure at each length. The boundary need not be real.
-/
namespace Direction63
open Margins63
variable {X : Type} (o : X → Row Nat) (p : X → Prop)
def Mixed (z : Row Nat) :=
  ∀ n : Nat, ∃ x y, p x ∧ ¬ p y ∧
    Le (List.range n) (o x) z ∧ Le (List.range n) z (o y)

def Pad (x : X) (r : Row Nat) :=
  (p x → ∀ i, o x i = true → r i = true) ∧ (¬p x → ∀ i, r i = true → o x i = true)
abbrev Ext := {q : X × Row Nat // Pad o p q.1 q.2}
def testRow (v : Ext o p) := v.val.2
def label (v : Ext o p) := p v.val.1
def fd (x : X) (z : Row Nat) (n : Nat) (u : Le (List.range n) (o x) z)
    (px : p x) : Ext o p :=
  ⟨(x,fun i => if i < n then z i else o x i),by
    constructor
    · intro _ i h
      by_cases m : i < n
      · exact (ite_eq_left m).trans (u i (List.mem_range.mpr m) h)
      · exact (ite_eq_right m).trans h
    · intro h
      exact False.elim (h px)⟩
def bd (x : X) (z : Row Nat) (n : Nat) (u : Le (List.range n) z (o x))
    (nx : ¬p x) : Ext o p :=
  ⟨(x,fun i => if i < n then z i else o x i),by
    constructor
    · intro h
      exact False.elim (nx h)
    · intro _ i h
      by_cases m : i < n
      · exact u i (List.mem_range.mpr m) ((ite_eq_left m).symm.trans h)
      · exact (ite_eq_right m).symm.trans h⟩

theorem finite_extension :
    PeerC63.Gen (fun x i => o x i = true) p ↔
      PeerB63.Uniform (testRow o p) (label o p) := by
  rw [← finite_language]
  constructor
  · rintro ⟨s,h⟩
    have bar : ∃ n, ∀ i ∈ s, i < n := by
      clear h
      induction s with
      | nil => exact ⟨0, by simp⟩
      | cons a t ih =>
        obtain ⟨n,k⟩ := ih
        refine ⟨a+n+1,?_⟩
        intro i m
        rcases List.mem_cons.mp m with rfl|u
        · omega
        · have := k i u
          omega
    obtain ⟨n,b⟩ := bar
    have go (x y : Ext o p) (eq : PeerB63.Pref n (testRow o p x) (testRow o p y))
        (e : label o p x) : label o p y := by
      apply Classical.byContradiction
      intro u
      apply polarity.mp h x.val.1 y.val.1 e u
      intro i m w
      exact y.property.2 u i ((eq i (b i m)).symm.trans (x.property.1 e i w))
    exact ⟨n,fun x y e => propext ⟨go x y e,go y x (fun i m => (e i m).symm)⟩⟩
  · rintro ⟨n,h⟩
    refine ⟨List.range n,polarity.mpr ?_⟩
    intro x y a b r
    let u := fd o p x (o y) n r a
    let v := bd o p y (o y) n (refl _ _) b
    have eq : PeerB63.Pref n (testRow o p u) (testRow o p v) :=
      fun i m => by simp [testRow,u,v,fd,bd,m]
    exact b (Eq.mp (h u v eq) a)

theorem directed :
    (¬ PeerC63.Gen (fun x i => o x i = true) p) ↔ ∃ z, Mixed o p z := by
  rw [finite_extension,PeerB63.boundary_iff]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun n => ?_⟩
    have go (x y : Ext o p) (a : label o p x) (b : ¬label o p y)
        (ex : PeerB63.Pref n (testRow o p x) z)
        (ey : PeerB63.Pref n (testRow o p y) z) :
        ∃ x y, p x ∧ ¬p y ∧ Le (List.range n) (o x) z ∧ Le (List.range n) z (o y) :=
      ⟨_,_,a,b,fun i m k => (ex i (List.mem_range.mp m)).symm.trans (x.property.1 a i k),
        fun i m k => y.property.2 b i ((ey i (List.mem_range.mp m)).trans k)⟩
    obtain ⟨x,y,d,ex,ey⟩ := h n
    by_cases a : label o p x
    · exact go x y a (fun b => d (propext ⟨fun _ => b,fun _ => a⟩)) ex ey
    · have b : label o p y := Classical.byContradiction fun k =>
        d (propext ⟨fun q => (a q).elim,fun q => (k q).elim⟩)
      exact go y x b a ey ex
  · rintro ⟨z,h⟩
    refine ⟨z,fun n => ?_⟩
    obtain ⟨x,y,a,b,l,r⟩ := h n
    refine ⟨fd o p x z n l a,bd o p y z n r b,fun e => b (Eq.mp e a),?_,?_⟩
    · intro i m
      exact ite_eq_left m
    · intro i m
      exact ite_eq_left m

theorem exactly_two :
    (∃ ks, ∀ x y, Le ks (o x) (o y) → (p x ↔ p y)) ↔
    (¬ ∃ z, Mixed o p z) ∧ (¬ ∃ z, Mixed o (fun x => ¬p x) z) := by
  classical
  rw [← Dual63.both_signs,← directed,← directed]
  exact ⟨fun h => ⟨fun n => n h.1,fun n => n h.2⟩,
    fun h => ⟨Classical.byContradiction h.1,Classical.byContradiction h.2⟩⟩
end Direction63
