import Segment58
namespace Cover58
open Windows58 Segment58
variable {U : Type}
abbrev Cut := Nat × Nat
abbrev Reading (U : Type) := Window U → Prop
def chip (t : List U) (x y : Nat) : Window U := (x,(t.drop x).take (y-x))
def alphabet (t : List U) := (windows t).map Prod.snd
def Covers (t : List U) (ss : List (Reading U)) :=
  ∀ a ∈ windows t, ∃ s ∈ ss, s a
def Genuine (t : List U) (d : List (List U)) (ss : List (Reading U)) :=
  ∀ s ∈ ss, Seg d 0 t s

theorem chipLength (t : List U) {x y : Nat} (h : y ≤ t.length) :
    (chip t x y).2.length = y-x := by
  simp only [chip,List.length_take,List.length_drop]
  omega

theorem chipMem (t : List U) {x y : Nat} (h : x < y) (b : y ≤ t.length) :
    chip t x y ∈ windows t := by
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨y-x-1,List.mem_range.mpr (by omega),?_⟩
  simp only [chip,show y-x-1+1 = y-x by omega]

theorem whole (t : List U) {a : Window U} (m : a ∈ windows t) :
    ∃ x y, x < y ∧ y ≤ t.length ∧ chip t x y = a := by
  obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rest
  have := List.mem_range.mp hj
  refine ⟨i,i+(j+1),by omega,by omega,?_⟩
  simp [chip]

-- Zero-length pieces in a layout are only separators and are dropped.
inductive Layout (n : Nat) : Nat → List Cut → Prop where
  | stop : Layout n n []
  | next {x y r} : x ≤ y → Layout n y r → Layout n x ((x,y)::r)

def spell (t : List U) (xs : List Cut) : Reading U :=
  fun a => ∃ z ∈ xs, z.1 < z.2 ∧ a = chip t z.1 z.2

theorem inside {n x : Nat} {xs : List Cut} (p : Layout n x xs) : x ≤ n := by
  induction p with
  | stop => exact Nat.le_refl _
  | next h _ ih => exact Nat.le_trans h ih

theorem spelling {t : List U} {x : Nat} {xs : List Cut} (p : Layout t.length x xs) :
    Seg (alphabet t) x (t.drop x) (spell t xs) := by
  induction p with
  | stop =>
    have e : spell t [] = fun _ => False := by funext a; simp [spell]
    rw [e,List.drop_length]
    exact .empty _
  | @next x y r xy tail ih =>
    have e : spell t ((x,y)::r) = fun a => (x < y ∧ a = chip t x y) ∨ spell t r a := by
      funext a
      simp [spell]
    rcases Nat.eq_or_lt_of_le xy with h|h
    · subst y
      simp only [e,Nat.lt_irrefl,false_and,false_or]
      exact ih
    · have byy := inside tail
      have m := chipMem t h byy
      have valid := (allWindows.mp m).1
      have l := chipLength (x:=x) t byy
      have word := Seg.word x (chip t x y).2 (t.drop y)
        (List.mem_map.mpr ⟨chip t x y,m,rfl⟩ : (chip t x y).2 ∈ alphabet t)
        valid (spell t r) (by rw [l,show x+(y-x)=y by omega]; exact ih)
      have cat : (chip t x y).2 ++ t.drop y = t.drop x := by
        have j := List.take_append_drop (y-x) (t.drop x)
        rw [List.drop_drop,show x+(y-x)=y by omega] at j
        exact j
      rw [cat] at word
      simp only [e,h,true_and]
      exact word

-- A lane is specified by its unique piece across the central character.
def mid (n : Nat) := (n-1)/2
def lanes (n : Nat) : List Cut :=
  (List.range (mid n + 1)).flatMap fun a =>
    (List.range (n - mid n)).map fun j => (a,mid n + 1 + j)

theorem laneIff {x y n : Nat} :
    (x,y) ∈ lanes n ↔ x ≤ mid n ∧ mid n < y ∧ y ≤ n := by
  constructor
  · intro h
    obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp h
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have := List.mem_range.mp ma
    have := List.mem_range.mp mj
    omega
  · rintro ⟨h,i,k⟩
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨y-(mid n+1),List.mem_range.mpr (by omega),by
        rw [show mid n+1 + (y-(mid n+1)) = y by omega]⟩⟩

def plan (n : Nat) (z : Cut) : List Cut :=
  let a := z.1
  let b := z.2
  let i := min a (b - (mid n+1))
  let j := max b (n-a)
  [(0,i),(i,a),(a,b),(b,j),(j,n)]

theorem ordered {n : Nat} {z : Cut} (hz : z ∈ lanes n) : Layout n 0 (plan n z) := by
  rcases z with ⟨x,y⟩
  obtain ⟨h,i,k⟩ := laneIff.mp hz
  simp only [plan]
  exact .next (by omega) (.next (by omega) (.next (by omega) (.next (by omega)
    (.next (by omega) .stop))))

theorem assigned {x y n : Nat} (h : x < y) (k : y ≤ n) :
    ∃ z ∈ lanes n, (x,y) ∈ plan n z := by
  have center : mid n = (n-1)/2 := rfl
  by_cases left : y ≤ mid n
  · refine ⟨(y,mid n+1+x),laneIff.mpr (by omega),?_⟩
    simp only [plan]
    have pick : min y (mid n+1+x-(mid n+1)) = x := by omega
    rw [pick]
    simp
  by_cases right : mid n < x
  · refine ⟨(n-y,x),laneIff.mpr (by omega),?_⟩
    simp only [plan]
    rw [show max x (n-(n-y)) = y by omega]
    simp
  · exact ⟨(x,y),laneIff.mpr (by omega),by simp [plan]⟩

def catalog (t : List U) := (lanes t.length).map fun z => spell t (plan t.length z)

theorem covers (t : List U) : Covers t (catalog t) := by
  intro a m
  obtain ⟨x,y,h,b,rfl⟩ := whole t m
  obtain ⟨z,mz,mem⟩ := assigned h b
  exact ⟨_,List.mem_map.mpr ⟨z,mz,rfl⟩,(x,y),mem,h,rfl⟩

theorem genuine (t : List U) : Genuine t (alphabet t) (catalog t) := by
  intro s ms
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp ms
  simpa using (spelling (t:=t) (ordered m))

theorem allUnknown [DecidableEq U] {t : List U} {a : Window U} (m : a ∈ windows t) :
    a ∈ Forest58.may (lex t (alphabet t)) 0 := by
  obtain ⟨s,ms,h⟩ := covers t a m
  exact (extraction t (alphabet t) a).mpr ⟨s,genuine t s ms,h⟩
end Cover58
#print axioms Cover58.chipLength
#print axioms Cover58.chipMem
#print axioms Cover58.whole
#print axioms Cover58.inside
#print axioms Cover58.spelling
#print axioms Cover58.laneIff
#print axioms Cover58.ordered
#print axioms Cover58.assigned
#print axioms Cover58.covers
#print axioms Cover58.genuine
#print axioms Cover58.allUnknown
