namespace Joint27
open Frontier27
variable {K W Y : Type}
def joint (a b c : K → Prop) (i : K) := a i ∧ b i ∧ c i
def agree (s : W → K → Prop) (a b c : K → Prop) (w : W) :=
  sub (s w) a ∧ sub (s w) b ∧ sub (s w) c
theorem shared (s : W → K → Prop) (a b c : K → Prop) (w : W) :
    agree s a b c w ↔ sub (s w) (joint a b c) :=
  ⟨fun h k p => ⟨h.1 k p,h.2.1 k p,h.2.2 k p⟩,
   fun h => ⟨fun k p => (h k p).1,fun k p => (h k p).2.1,fun k p => (h k p).2.2⟩⟩

theorem triple (F : W → Prop) (f : W → K → Bool) (q : W → Y) (a b c : K → Prop)
    (ks : List K) (all : ∀ i, i ∈ ks) :
    (∀ y, possible F (support f) q (joint a b c) y ↔
            possible F (support f) q (fun _ => False) y) ↔
    (∀ w, critical (outside F (support f) q) (support f) w → ¬ agree (support f) a b c w) := by
  rw [eraseSafe,finiteFrontier _ _ ks all]
  constructor
  · intro h w m v
    exact h ⟨w,m,(shared _ _ _ _ _).mp v⟩
  · rintro h ⟨w,m,v⟩
    exact h w m ((shared _ _ _ _ _).mpr v)

def survives (P : W → Prop) (uses : W → K → Prop) (q : W → Y)
    (D : K → Prop) (y : Y) := ∃ w, P w ∧ q w = y ∧ ∀ k, uses w k → ¬ D k

theorem loss (P : W → Prop) (uses : W → K → Prop) (q : W → Y)
    (D : K → Prop) (y : Y) :
    ¬survives P uses q D y ↔ ∀ w, P w → q w = y → ∃ k, uses w k ∧ D k := by
  constructor
  · intro n w p e
    exact Classical.byContradiction fun h => n ⟨w,p,e,fun k t d => h ⟨k,t,d⟩⟩
  · rintro h ⟨w,p,e,v⟩
    obtain ⟨k,t,d⟩ := h w p e
    exact v k t d

theorem lostByAll (P : W → Prop) (uses : W → K → Prop) (q : W → Y)
    (a b c : K → Prop) (y : Y) :
    ((∃ w, P w ∧ q w = y) ∧ ¬survives P uses q a y ∧ ¬survives P uses q b y ∧
                           ¬survives P uses q c y) ↔
    ((∃ w, P w ∧ q w = y) ∧ ∀ w, P w → q w = y →
      (∃ i, uses w i ∧ a i) ∧ (∃ j, uses w j ∧ b j) ∧ (∃ k, uses w k ∧ c k)) := by
  rw [loss,loss,loss]
  exact ⟨fun h => ⟨h.1,fun w p e => ⟨h.2.1 w p e,h.2.2.1 w p e,h.2.2.2 w p e⟩⟩,
    fun h => ⟨h.1,fun w p e => (h.2 w p e).1,fun w p e => (h.2 w p e).2.1,
        fun w p e => (h.2 w p e).2.2⟩⟩

theorem commonOutputNotWitness :
    let a := fun k : Bool => k = true
    let b := fun k : Bool => k = false
    let s := fun w k : Bool => k = w
    let P := fun _ : Bool => True
    let q := fun _ : Bool => ()
    possible P s q a () ∧ possible P s q b () ∧ possible P s q a () ∧
    ¬possible P s q (joint a b a) () := by
  refine ⟨⟨true,trivial,fun _ e => e,rfl⟩,⟨false,trivial,fun _ e => e,rfl⟩,
          ⟨true,trivial,fun _ e => e,rfl⟩,?_⟩
  rintro ⟨w,_,v,_⟩
  have t := v w rfl
  exact Bool.noConfusion (t.1.symm.trans t.2.1)

theorem opposedDeletion :
    let P := fun _ : Unit => True
    let use := fun (_ : Unit) (_ : Bool) => True
    let a := fun k : Bool => k = true
    let b := fun k : Bool => k = false
    ¬survives P use id a () ∧ ¬survives P use id b () ∧
      survives P use id (joint a b a) () := by
  refine ⟨fun ⟨_,_,_,v⟩ => v true trivial rfl,
          fun ⟨_,_,_,v⟩ => v false trivial rfl, ⟨(),trivial,rfl,?_⟩⟩
  intro k _ h
  exact Bool.noConfusion (h.1.symm.trans h.2.1)
end Joint27

#print axioms Joint27.shared
#print axioms Joint27.triple
#print axioms Joint27.loss
#print axioms Joint27.lostByAll
#print axioms Joint27.commonOutputNotWitness
#print axioms Joint27.opposedDeletion
