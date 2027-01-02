import Joint58
namespace Pairs58
open Windows58 Segment58 Cover58 Optimal58 Audit58 Joint58
variable {U : Type} {t : List U} {d : List (List U)} {ss : List (Reading U)}

-- A fixed dictionary can cover every occurrence exactly if it has all substrings.
theorem wordPresent {i : Nat} {s : Reading U} {a : Window U} (p : Seg d i t s) (h : s a) :
    a.2 ∈ d := by
  induction p with
  | empty => contradiction
  | word j w _ m _ _ _ ih =>
    rcases h with rfl|u
    · exact m
    · exact ih u

theorem extendLex {i : Nat} {s : Reading U} {e : List (List U)}
    (p : Seg d i t s) (sub : d ⊆ e) : Seg e i t s := by
  induction p with
  | empty => exact .empty _
  | word j w r m nw u _ ih => exact .word j w r (sub m) nw u ih

theorem fixedIff (t : List U) (d : List (List U)) :
    (∃ ss, Genuine t d ss ∧ Covers t ss) ↔ alphabet t ⊆ d := by
  constructor
  · rintro ⟨l,g,c⟩ a m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,ms,h⟩ := c w hw
    exact wordPresent (g s ms) h
  · intro sub
    exact ⟨catalog t,fun r h => extendLex (genuine t r h) sub,covers _⟩

def Pairs (t : List U) (ss : List (Reading U)) :=
  ∀ x y v w, x < y → y ≤ v → v < w → w ≤ t.length →
    ∃ r ∈ ss, r (chip t x y) ∧ r (chip t v w)

-- Different central windows in either half require different full readings.
def grid {X Y : Type} (l : List X) (r : List Y) := l.flatMap fun x => r.map (Prod.mk x)

theorem gridMem {X Y : Type} {l : List X} {r : List Y} {x : X} {y : Y} :
    (x,y) ∈ grid l r ↔ x ∈ l ∧ y ∈ r := by
  simp [grid,List.mem_flatMap]

theorem gridSize {X Y : Type} (l : List X) (r : List Y) :
    (grid l r).length = l.length * r.length := by
  unfold grid
  induction l with
  | nil => simp
  | cons a t ih => rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,
    Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem gridDistinct {X Y : Type} {l : List X} {r : List Y} (hl : l.Nodup) (hr : r.Nodup) :
    (grid l r).Nodup := by
  unfold grid
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨nm,nd⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih nd,?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (by
        intro i j _ _ ne eq
        exact ne (Prod.mk.inj eq).2) hr
    · intro x hx y hy eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact nm ((Prod.mk.inj eq).1.symm ▸ hb)

-- One reading can serve at most one element of a required family.
theorem packing {R X : Type} (l : List R) (xs : List X) (holds : R → X → Prop)
    (nodup : xs.Nodup) (unique : ∀ r ∈ l, ∀ a ∈ xs, ∀ b ∈ xs, holds r a → holds r b → a = b)
    (all : ∀ a ∈ xs, ∃ r ∈ l, holds r a) : xs.length ≤ l.length := by
  classical
  cases xs with
  | nil => exact Nat.zero_le _
  | cons h t =>
    let ok := fun r a => a ∈ h::t ∧ holds r a
    let choose := fun r => if w : ∃ a, ok r a then Classical.choose w else h
    have incl : h::t ⊆ l.map choose := by
      intro a ma
      obtain ⟨r,mr,ha⟩ := all a ma
      have ex : ∃ z, ok r z := ⟨a,ma,ha⟩
      refine List.mem_map.mpr ⟨r,mr,?_⟩
      simp only [choose,dite_eq_left ex]
      exact unique r mr _ (Classical.choose_spec ex).1 _ ma (Classical.choose_spec ex).2 ha
    simpa using nodup.length_le_of_subset incl

theorem atShift {z : Cut} {m shift : Nat} (h : z ∈ lanes m) (b : shift+m ≤ t.length) :
    through (chip t (shift+z.1) (shift+z.2)) (shift+mid m) := by
  rcases z with ⟨l,r⟩
  obtain ⟨x,y,k⟩ := laneIff.mp h
  have e : shift+r ≤ t.length := by omega
  change through (chip t (shift+l) (shift+r)) _
  rw [through,chipLength t e]
  change shift+l ≤ _ ∧ _ < shift+l + _
  omega

theorem uniqueShift {s : Reading U} (p : Seg d 0 t s) {a b : Cut} {m shift : Nat}
    (bound : shift+m ≤ t.length) (ma : a ∈ lanes m) (mb : b ∈ lanes m)
    (ha : s (chip t (shift+a.1) (shift+a.2))) (hb : s (chip t (shift+b.1) (shift+b.2))) :
    a = b := by
  rcases a with ⟨l,r⟩
  rcases b with ⟨v,w⟩
  have eq := single p _ _ _ ha hb (atShift ma bound) (atShift mb bound)
  have st : shift+l = shift+v := congrArg Prod.fst eq
  have len : (chip t (shift+l) (shift+r)).2.length =
      (chip t (shift+v) (shift+w)).2.length := congrArg (fun z => z.2.length) eq
  obtain ⟨hl,hr,br⟩ := laneIff.mp ma
  obtain ⟨hv,hw,bw⟩ := laneIff.mp mb
  rw [chipLength t (show shift+r ≤ t.length by omega),
      chipLength t (show shift+w ≤ t.length by omega)] at len
  exact Prod.ext (show l=v by omega) (show r=w by omega)

theorem pairLower (valid : Genuine t d ss) (h : Pairs t ss) (l r : Nat)
    (bound : l+r ≤ t.length) :
    (((l+1)*(l+1))/4) * (((r+1)*(r+1))/4) ≤ ss.length := by
  let holds := fun (s : Reading U) (p : Cut × Cut) =>
    s (chip t (0+p.1.1) (0+p.1.2)) ∧ s (chip t (l+p.2.1) (l+p.2.2))
  rw [← formula,← formula r,← laneCount,← laneCount,← gridSize]
  apply packing ss _ holds (gridDistinct (laneNodup _) (laneNodup _))
  · rintro u mu ⟨a,b⟩ m ⟨c,e⟩ n ⟨ha,hb⟩ ⟨hc,he⟩
    obtain ⟨a1,b1⟩ := gridMem.mp m
    obtain ⟨c1,e1⟩ := gridMem.mp n
    exact Prod.ext (uniqueShift (valid u mu) (show 0+l ≤ t.length by omega) a1 c1 ha hc)
      (uniqueShift (valid u mu) bound b1 e1 hb he)
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ m
    obtain ⟨m1,m2⟩ := gridMem.mp m
    obtain ⟨a1,a2,a3⟩ := laneIff.mp m1
    obtain ⟨b1,b2,b3⟩ := laneIff.mp m2
    exact h (0+a) (0+b) (l+c) (l+e) (by omega) (by omega) (by omega) (by omega)
end Pairs58
#print axioms Pairs58.wordPresent
#print axioms Pairs58.extendLex
#print axioms Pairs58.fixedIff
#print axioms Pairs58.gridMem
#print axioms Pairs58.gridSize
#print axioms Pairs58.gridDistinct
#print axioms Pairs58.packing
#print axioms Pairs58.atShift
#print axioms Pairs58.uniqueShift
#print axioms Pairs58.pairLower
