import Surface59
namespace Front60
open Surface59
-- Search all three delimiters in order, not a greedy match. This layer is about text.
abbrev Quad := Txt × Txt × Txt × Txt
def m := "仅以".toList
def n := "为由主张".toList
def k := "的，人民法院不予支持".toList
def raw (t : Txt) : List Quad :=
  (cuts t m).flatMap fun a => (cuts a.2 n).flatMap fun b =>
    (cuts b.2 k).map fun c => (a.1,b.1,c.1,c.2)
def whole (q : Quad) : Txt :=
  q.1 ++ (m ++ (q.2.1 ++ (n ++ (q.2.2.1 ++ (k ++ q.2.2.2)))))

theorem allSplits (t : Txt) (q : Quad) : q ∈ raw t ↔ t = whole q := by
  rcases q with ⟨a,b,c,d⟩
  constructor
  · intro h
    obtain ⟨⟨x,u⟩,hx,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨y,v⟩,hy,hg⟩ := List.mem_flatMap.mp hh
    obtain ⟨⟨z,w⟩,hz,eq⟩ := List.mem_map.mp hg
    simp at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    change (y,v) ∈ cuts u n at hy
    change (z,w) ∈ cuts v k at hz
    rw [((splitIff _ _ _ _).mp hx).2,((splitIff _ _ _ _).mp hy).2,
        ((splitIff _ _ _ _).mp hz).2]
    rfl
  · intro eq
    refine List.mem_flatMap.mpr ⟨(a,b ++ (n ++ (c ++ (k ++ d)))),
      (splitIff _ _ _ _).mpr ⟨by decide,eq⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨(b,c ++ (k ++ d)),(splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨(c,d),(splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,rfl⟩

def good (p : Txt) := !p.isEmpty && p.head? != some '，' && p.getLast? != some '，'
def suffixes := ["。但是，".toList,"，但是".toList,"，但是，".toList]
def tailOK (d : Txt) : Bool :=
  d == "。".toList || suffixes.any fun mark =>
    (cuts d mark).any fun s =>
      s.1.isEmpty && (cuts s.2 "除外。".toList).any fun z => good z.1 && z.2.isEmpty
def described (d : Txt) :=
  d = "。".toList ∨ ∃ mark ∈ suffixes, ∃ e, good e = true ∧ d = mark ++ (e ++ "除外。".toList)
theorem tails (d : Txt) : tailOK d = true ↔ described d := by
  simp only [tailOK,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,described]
  apply or_congr_right
  constructor
  · rintro ⟨mark,hm,⟨a,b⟩,h,e,⟨c,y⟩,s,g,t⟩
    change a.isEmpty = true at e
    change y.isEmpty = true at t
    simp at e t
    subst a y
    refine ⟨mark,hm,c,g,?_⟩
    change (c,[]) ∈ cuts b "除外。".toList at s
    rw [((splitIff _ _ _ _).mp h).2,((splitIff _ _ _ _).mp s).2]
    simp
  · rintro ⟨mark,hm,e,g,rfl⟩
    have ne : mark ≠ [] := by
      intro q
      subst mark
      exact (by decide : ¬([] ∈ suffixes)) hm
    exact ⟨mark,hm,([],e ++ "除外。".toList),(splitIff _ _ _ _).mpr ⟨ne,rfl⟩,rfl,
      (e,[]),(splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,g,rfl⟩
def pick (q : Quad) := !q.1.isEmpty && !q.2.1.isEmpty && !q.2.2.1.isEmpty && tailOK q.2.2.2
def frames (t : Txt) := (raw t).filter pick
def frameSpec (t : Txt) (q : Quad) :=
  t = whole q ∧ (q.1 ≠ [] ∧ q.2.1 ≠ [] ∧ q.2.2.1 ≠ [] ∧ described q.2.2.2)
theorem exactFrame (t : Txt) (q : Quad) : q ∈ frames t ↔ frameSpec t q := by
  simp [frames,frameSpec,List.mem_filter,allSplits,pick,tails,and_assoc]

def part (w t : Txt) := !(cuts t w).isEmpty
theorem partIff (w t : Txt) :
    part w t = true ↔ w ≠ [] ∧ ∃ a b, t = a ++ (w ++ b) := by
  have nonempty : part w t = true ↔ ∃ z, z ∈ cuts t w := by
    unfold part
    cases cuts t w <;> simp
  rw [nonempty]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨((splitIff _ _ _ _).mp h).1,a,b,((splitIff _ _ _ _).mp h).2⟩
  · rintro ⟨g,a,b,h⟩
    exact ⟨(a,b),(splitIff _ _ _ _).mpr ⟨g,h⟩⟩

def risk (t : Txt) (words : List Txt) := words.any (fun w => part w t)
theorem riskIff (t : Txt) (words : List Txt) :
    risk t words = true ↔ ∃ w ∈ words, w ≠ [] ∧ ∃ a b, t = a ++ (w ++ b) := by
  simp only [risk,List.any_eq_true,partIff]

-- Only a necessary check. A fragment can meet the grammar without denoting an operative rule.
def quotes := ["“".toList,"”".toList,"「".toList,"」".toList]
def guardFrames (t : Txt) := if risk t quotes then [] else frames t
theorem quoted (t : Txt) (w : Txt) (hw : w ∈ quotes) (nw : w ≠ [])
    (a b : Txt) (ht : t = a ++ (w ++ b)) : guardFrames t = [] := by
  have h := (riskIff t quotes).mpr ⟨w,hw,nw,a,b,ht⟩
  simp [guardFrames,h]
end Front60

#print axioms Front60.allSplits
#print axioms Front60.tails
#print axioms Front60.exactFrame
#print axioms Front60.partIff
#print axioms Front60.riskIff
#print axioms Front60.quoted
