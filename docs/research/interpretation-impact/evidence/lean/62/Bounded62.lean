import Warrant62
/-!
Unknown external answers lie in independent lower and upper relations.
For a full interval of alternatives a pair of one-way witness checks is
necessary and sufficient. With a narrower, coupled class they can reject
too much: the infimum of possible answers need not itself be realizable.
-/
namespace Bounded62
open Align62 Core62 Weak62 Release62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {l u t r : G → W → Prop} {p : W → Prop}

def Under (l u : G → W → Prop) := ∀ g w, l g w → u g w
def Range (l u t : G → W → Prop) := Under l t ∧ Under t u

theorem interval (between : Range l u t)
    (hi : Covers A e p u r) (lo : Covers A e p r l) :
    Same A e p t r := by
  constructor
  · exact fun X x g w z a b => hi X x g w z a (between.2 g w b)
  · intro X x g w z a b
    obtain ⟨v,i,j,h,s⟩ := lo X x g w z a b
    exact ⟨v,i,j,h,between.1 g v s⟩

theorem sharp (ok : Under l u) :
    (∀ t, Range l u t → Same A e p t r) ↔ Covers A e p u r ∧ Covers A e p r l :=
  ⟨fun h => ⟨(h u ⟨ok,fun _ _ a => a⟩).1,(h l ⟨fun _ _ a => a,ok⟩).2⟩,
   fun h _ a => interval a h.1 h.2⟩

theorem local_collapse (ok : Under l u) :
    (∀ t, Range l u t → Same A e p t l) ↔ Covers A e p u l :=
  ⟨fun h => ((sharp ok).mp h).1,
   fun h => (sharp ok).mpr ⟨h,fun _ _ _ w z a b => ⟨w,z,a,fun _ i => i,b⟩⟩⟩

theorem undecided (ok : Under l u) (bad : ¬Covers A e p u l) :
    (∃ X, A X ∧ ∃ g w, X w ∧ p w ∧
       Out X (fun v => p v ∧ Follows e w v) u g ∧
       ¬Out X (fun v => p v ∧ Follows e w v) l g) ∧
    ¬∃ r, ∀ t, Range l u t → Same A e p t r := by
  constructor
  · obtain ⟨X,x,g,w,z,a,b,c⟩ := obstruction.mp (fun h => bad (iff_cover.mp h))
    exact ⟨X,x,g,w,z,a,⟨w,z,⟨a,fun _ i => i⟩,b⟩,c⟩
  · rintro ⟨r,h⟩
    obtain ⟨a,b⟩ := (sharp ok).mp h
    apply bad
    intro X x g w z i c
    obtain ⟨v,d,j,k,t⟩ := a X x g w z i c
    obtain ⟨y,f,m,n,l'⟩ := b X x g v d j t
    exact ⟨y,f,m,fun u o => n u (k u o),l'⟩

/-- Two licensed alternatives, each giving one witness for the same answer.
Their common pointwise lower relation is empty; it is not licensed. -/
theorem not_necessary_for_coupled :
    let a := fun X : Bool → Prop => ∀ w, X w
    let flat := fun (_ : Unit) (_ : Bool) => True
    let p := fun (_ : Bool) => True
    let t := fun k (_ : Unit) w => w = (k : Bool)
    let hi := fun (_ : Unit) (_ : Bool) => True
    let lo := fun (_ : Unit) (_ : Bool) => False
    (∀ k, Range lo hi (t k) ∧ Same a flat p (t k) hi) ∧ ¬Covers a flat p hi lo := by
  refine ⟨fun k => ⟨⟨fun _ _ z => False.elim z,fun _ _ _ => trivial⟩,?_,?_⟩,?_⟩
  · exact fun _ _ _ w z i _ => ⟨w,z,i,fun _ s => s,trivial⟩
  · exact fun _ h _ _ _ _ _ => ⟨k,h _,trivial,fun _ s => s,rfl⟩
  · intro bad
    obtain ⟨_,_,_,_,no⟩ := bad (fun _ => True) (fun _ => trivial) () false trivial trivial trivial
    exact no

end Bounded62
