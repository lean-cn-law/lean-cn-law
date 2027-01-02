import Audit58
namespace Joint58
open Windows58 Segment58 Cover58 Optimal58 Audit58
variable {U : Type} {t : List U}

def Both (t : List U) (x y v w : Nat) :=
  ∃ r, readings t r ∧ r (chip t x y) ∧ r (chip t v w)

theorem gather {x y v w : Nat} (lx : x < y) (lv : v < w) (order : y ≤ v) (hw : w ≤ t.length) :
    Both t x y v w := by
  let L : List Cut := [(0,x),(x,y),(y,v),(v,w),(w,t.length)]
  have ok : Layout t.length 0 L :=
    .next (Nat.zero_le _) (.next (Nat.le_of_lt lx) (.next order
      (.next (Nat.le_of_lt lv) (.next hw .stop))))
  exact ⟨spell t L, ⟨_,by simpa using spelling (t:=t) ok⟩,
    ⟨(x,y),by simp [L],lx,rfl⟩,⟨(v,w),by simp [L],lv,rfl⟩⟩

theorem togetherIff {x y v w : Nat} (lx : x < y) (lv : v < w)
    (hy : y ≤ t.length) (hw : w ≤ t.length) :
    Both t x y v w ↔ (x = v ∧ y = w) ∨ y ≤ v ∨ w ≤ x := by
  constructor
  · rintro ⟨r,⟨_,pr⟩,ma,mb⟩
    by_cases h : y ≤ v
    · exact .inr (.inl h)
    by_cases j : w ≤ x
    · exact .inr (.inr j)
    have ca : through (chip t x y) (max x v) := by
      rw [through,chipLength t hy]
      change x ≤ _ ∧ _ < x + _
      omega
    have cb : through (chip t v w) (max x v) := by
      rw [through,chipLength t hw]
      change v ≤ _ ∧ _ < v + _
      omega
    have e := single pr _ _ _ ma mb ca cb
    have left : x = v := congrArg Prod.fst e
    have len : (chip t x y).2.length = (chip t v w).2.length := congrArg (fun a => a.2.length) e
    rw [chipLength t hy,chipLength t hw] at len
    exact .inl ⟨left,by omega⟩
  · rintro (⟨rfl,rfl⟩|o|o)
    · obtain ⟨r,m,g⟩ := universal.mpr (chipMem t lx hy)
      exact ⟨r,m,g,g⟩
    · exact gather lx lv o hw
    · obtain ⟨r,h,a,b⟩ := gather lv lx o hy
      exact ⟨r,h,b,a⟩

-- Character identities can repeat. The missing pair is [0,2) and [2,3).
def demo : List Nat := [7,7,7,7]

theorem pairGap : Covers demo (catalog demo) ∧ Both demo 0 2 2 3 ∧
    ¬ ∃ s ∈ catalog demo, s (chip demo 0 2) ∧ s (chip demo 2 3) := by
  refine ⟨covers _,gather (by decide) (by decide) (by decide) (by decide),?_⟩
  rintro ⟨s,m,a,b⟩
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
  have cases : lanes demo.length = [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)] := by decide
  rw [cases] at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [spell,plan,chip,mid,demo] at a b

-- A finite family of ordered tests can still miss joint relations.
def first (p : Bool × Bool) := p.1
def second (p : Bool × Bool) := p.2
def diagonal (p : Bool × Bool) := p.1 == p.2
theorem missingLink :
    (∀ x, ∃ p, first p = x ∧ diagonal p = true) ∧
    (∀ y, ∃ p, second p = y ∧ diagonal p = true) ∧
    diagonal (true,false) = false := by
  exact ⟨fun x => ⟨(x,x),rfl,by simp [diagonal]⟩,
    fun y => ⟨(y,y),rfl,by simp [diagonal]⟩,rfl⟩
end Joint58
#print axioms Joint58.gather
#print axioms Joint58.togetherIff
#print axioms Joint58.pairGap
#print axioms Joint58.missingLink
