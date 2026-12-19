import Forward43
import Independent

namespace Hull44
open Source42 Back42 Forward43 R41A
variable {A K : Type}

structure Derivation (T : A → Prop) (I : A → Prop) where
  seed : A → Prop
  step : (A → Prop) → A → Prop
  accounts : ∀ a, T a → Reach seed step a
  starts : ∀ a, seed a → I a
  extendsHere : ∀ p a, step p a → (∀ x, p x → I x) → I a

theorem reachSafe {T I : A → Prop} (d : Derivation T I) :
    ∀ a, T a → I a := by
  have inv := (coverage_iff d.seed I d.step).mpr ⟨I,d.starts,d.extendsHere,fun _ e => e⟩
  exact fun a h => inv a (d.accounts a h)

def upper (view : A → K) (T : A → Prop) (k : K) :=
  ∃ x, view x = k ∧ T x
def lower (view : A → K) (T : A → Prop) (k : K) :=
  ∀ x, view x = k → T x

theorem interval (v : A → K) (T : A → Prop) (a : A) :
    (lower v T (v a) → T a) ∧ (T a → upper v T (v a)) :=
  ⟨fun h => h a rfl,fun h => ⟨a,rfl,h⟩⟩
theorem leastUpper (v : A → K) (T : A → Prop) (r : K → Prop) :
    (∀ a, T a → r (v a)) ↔ ∀ k, upper v T k → r k := by
  constructor
  · rintro h _ ⟨x,rfl,p⟩
    exact h x p
  · exact fun h a e => h _ ⟨a,rfl,e⟩
theorem greatestLower (v : A → K) (T : A → Prop) (r : K → Prop) :
    (∀ a, r (v a) → T a) ↔ ∀ k, r k → lower v T k := by
  constructor
  · rintro h _ m x rfl
    exact h x m
  · exact fun h a m => h _ m a rfl

theorem ambiguity (v : A → K) (T : A → Prop) (k : K) :
    upper v T k ∧ ¬lower v T k ↔ ∃ x y, v x = k ∧ v y = k ∧ T x ∧ ¬ T y := by
  constructor
  · rintro ⟨⟨x,e,a⟩,b⟩
    obtain ⟨y,h⟩ := Classical.not_forall.mp b
    exact ⟨x,y,e,Classical.byContradiction fun n => h fun z => (n z).elim,a,fun u => h fun _ => u⟩
  · rintro ⟨x,y,a,b,h,n⟩
    exact ⟨⟨x,a,h⟩,fun l => n (l y b)⟩
theorem obstruction (v : A → K) (T : A → Prop) :
    (∃ r : K → Prop, ∀ a, T a ↔ r (v a)) ↔
      ∀ k, upper v T k → lower v T k := by
  constructor
  · rintro ⟨r,h⟩ k u
    exact (greatestLower v T r).mp (fun x => (h x).mpr) k
      ((leastUpper v T r).mp (fun x => (h x).mp) k u)
  · intro h
    exact ⟨upper v T,fun a => ⟨(interval v T a).2,fun e => h _ e a rfl⟩⟩
theorem pointLost (v : A → K) (T : A → Prop) (k : K)
    (mixed : upper v T k ∧ ¬ lower v T k) : ¬∃ r : K → Prop, ∀ a, T a ↔ r (v a) := by
  obtain ⟨x,y,i,j,p,n⟩ := (ambiguity v T k).mp mixed
  exact R42C.shared_frontend_obstruction v T x y (i.trans j.symm) p n
theorem refined (v : A → K) (T : A → Prop) {J : Type} (r : A → J)
    (refines : ∀ x y, r x = r y → v x = v y) (a : A) :
    (upper r T (r a) → upper v T (v a)) ∧ (lower v T (v a) → lower r T (r a)) := by
  constructor
  · rintro ⟨x,e,h⟩
    exact ⟨x,refines x a e,h⟩
  · exact fun h x e => h x (refines x a e)

def Between (l u t : A → Prop) := (∀ a, l a → t a) ∧ (∀ a, t a → u a)
theorem robust (l u r : A → Prop) (ordered : ∀ x, l x → u x) :
    (∀ t, Between l u t → (∀ x, t x → r x) ∧ (∀ x, r x → t x)) ↔
      (∀ x, u x → r x) ∧ (∀ x, r x → l x) := by
  constructor
  · intro h
    exact ⟨(h u ⟨ordered,fun _ e => e⟩).1,(h l ⟨fun _ e => e,ordered⟩).2⟩
  · exact fun h _ v => ⟨fun x e => h.1 x (v.2 x e),fun x e => v.1 x (h.2 x e)⟩

/-- External positive and negative rules can be unrelated. -/
theorem anchored {T : A → Prop} (lo hi : A → Bool)
    (pos : Derivation T (fun x => hi x = true))
    (neg : Derivation (fun x => ¬T x) (fun x => lo x = false)) :
    Between (fun x => lo x = true) (fun x => hi x = true) T := by
  refine ⟨?_,reachSafe pos⟩
  intro x h
  exact Classical.byContradiction fun n => Bool.false_ne_true ((reachSafe neg x n).symm.trans h)
end Hull44

#print axioms Hull44.reachSafe
#print axioms Hull44.interval
#print axioms Hull44.leastUpper
#print axioms Hull44.greatestLower
#print axioms Hull44.ambiguity
#print axioms Hull44.obstruction
#print axioms Hull44.pointLost
#print axioms Hull44.refined
#print axioms Hull44.robust
#print axioms Hull44.anchored
