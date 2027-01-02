import Admission53
import Restart53
namespace Engine53
open Text31 Source48 Books51 Verify51 Receipt51 Ledger51 Admission53 Rank53 Spine53 Restart53 Source42
variable {K J W V Q B L I : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head) (xs : List (W × (Q → B))) (key : W × (Q → B) → I)
def value (x : W × (Q → B)) := bits names (outputs (b x.1))
def corresponds :=
  ∀ x ∈ xs, ∀ y ∈ xs, key x = key y ↔ packet v S x = packet v S y
def present (u : V) (t : Q → B) :=
  ∃ x ∈ xs, v x.1 = u ∧ ∀ q, S q → x.2 q = t q

theorem point (exactList : ∀ z, z ∈ xs ↔ valid D R z) (u : V) (t : Q → B) :
    present v S xs u t ↔ ∃ x, admits D v R S x u t := by
  constructor
  · rintro ⟨x,m,e,g⟩
    have d := (exactList _).mp m
    exact ⟨x.1,d.1,e,x.2,d.2,g⟩
  · rintro ⟨x,d,e,y,j,z⟩
    exact ⟨(x,y),(exactList _).mpr ⟨d,j⟩,e,z⟩

theorem finiteKeys (exactList : ∀ z, z ∈ xs ↔ valid D R z) : reps D v R S := by
  let convert := fun x : {x // x ∈ xs} => (⟨x.val,(exactList x.val).mp x.property⟩ : State D R)
  refine ⟨xs.attach.map convert,?_⟩
  intro x
  let y := (⟨x.val,(exactList _).mpr x.property⟩ : {x // x ∈ xs})
  exact ⟨convert y,List.mem_map.mpr ⟨y,by simp,rfl⟩,rfl⟩

theorem oracle (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (exactList : ∀ z, z ∈ xs ↔ valid D R z) (grouped : corresponds v S xs key) :
    stable xs key (value b names) ↔ reliable D (answer law) v R S := by
  have eq (x y : W × (Q → B)) (dx : valid D R x) (dy : valid D R y) :
      value b names x = value b names y ↔ answer law x.1 = answer law y.1 := by
    unfold value
    rw [flags names _ _ (cat _ dx.1) (cat _ dy.1),bookExact _ _ (fit _ dx.1),
      bookExact _ _ (fit _ dy.1)]
    exact Iff.rfl
  constructor
  · intro s x y dx dy e
    have m := (exactList _).mpr dx
    have n := (exactList _).mpr dy
    exact (eq x y dx dy).mp (s x m y n ((grouped _ m _ n).mpr e))
  · intro h x m y n e
    have d := (exactList _).mp m
    have g := (exactList _).mp n
    exact (eq x y d g).mpr (h x y d g ((grouped _ m _ n).mp e))

variable [DecidableEq I] (label : Entry D R names → L) [DecidableEq L]
  (seed : L) (rules : List (F L))

/-- New implementation path: a present observation and a linear-size
comparison certificate exactly characterize a realizable signed ledger. -/
theorem gate (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (exactList : ∀ z, z ∈ xs ↔ valid D R z) (grouped : corresponds v S xs key)
    (k : keys D v R S names label) (a : Query names) (u : V) (t : Q → B) :
    (fail key (value b names) xs = none ∧ present v S xs u t) ↔
      accepted D law v R S names label seed rules a u t := by
  rw [noFailure,oracle D law b v R S names xs key fit cat exactList grouped,
    point D v R S xs exactList,atObservation D law b v R S names label seed rules fit cat k]
  have finite := finiteKeys D v R S xs exactList
  exact ⟨fun h => ⟨h.1,finite,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- Only representatives with checked membership, identity and transport
may be contracted. The original observation still has to be realized. -/
theorem reuse {C : Type} (code : W × (Q → B) → C) (choose : C → W × (Q → B)) (cs : List C)
    (cache : Contracts key (value b names) xs code choose cs)
    (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (exactList : ∀ z, z ∈ xs ↔ valid D R z) (grouped : corresponds v S xs key)
    (k : keys D v R S names label) (a : Query names) (u : V) (t : Q → B) :
    (fail (key ∘ choose) (value b names ∘ choose) cs = none ∧ present v S xs u t) ↔
      accepted D law v R S names label seed rules a u t := by
  rw [← gate _ _ _ _ _ _ _ _ _ _ _ _ fit cat exactList grouped k,
    noFailure,noFailure,← accurate,shrink _ _ _ _ _ _ cache]
end Engine53

#print axioms Engine53.point
#print axioms Engine53.finiteKeys
#print axioms Engine53.oracle
#print axioms Engine53.gate
#print axioms Engine53.reuse
