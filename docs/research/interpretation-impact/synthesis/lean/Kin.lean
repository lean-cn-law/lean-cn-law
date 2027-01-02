/- Root names are roles. A link equates two roles relative to a
   specified failure mechanism, an event and a particular version. -/
namespace S6
structure File (I : Type) where
  same : I → I → Prop
  apart : I → I → Prop

namespace File
variable {I C : Type} (b : File I)

inductive Path : I → I → Prop where
  | here (i) : Path i i
  | edge {i j} : b.same i j → Path i j
  | back {i j} : Path i j → Path j i
  | next {i j k} : Path i j → Path j k → Path i k

def Valid (r : I → I → Prop) :=
  Equivalence r ∧ (∀ i j, b.same i j → r i j) ∧ (∀ i j, b.apart i j → ¬r i j)

def OK := ∀ i j, b.apart i j → ¬ b.Path i j

theorem included {r : I → I → Prop} (v : b.Valid r) {i j} (h : b.Path i j) : r i j := by
  induction h with
  | here i => exact v.1.refl i
  | edge a => exact v.2.1 _ _ a
  | back _ ih => exact v.1.symm ih
  | next _ _ ih ij => exact v.1.trans ih ij

theorem initial (ok : b.OK) : b.Valid b.Path :=
  ⟨⟨Path.here, Path.back, Path.next⟩, fun _ _ h => .edge h, ok⟩

theorem feasible : (∃ r, b.Valid r) ↔ b.OK := by
  constructor
  · rintro ⟨r,h⟩ i j a u
    exact h.2.2 i j a (b.included h u)
  · exact fun h => ⟨_,b.initial h⟩

theorem forced (ok : b.OK) (i j : I) :
    (∀ r, b.Valid r → r i j) ↔ b.Path i j :=
  ⟨fun h => h _ (b.initial ok), fun h _ v => b.included v h⟩

-- Mark some path components with a colour. Components with no colour
-- remain separate. Each colour can be used to merge components.
def ConstantOn (r : I → I → Prop) (mark : I → C → Prop) :=
  ∀ i j c, r i j → mark i c → mark j c
def Simple (mark : I → C → Prop) := ∀ i c d, mark i c → mark i d → c = d
def Paint (mark : I → C → Prop) :=
  ConstantOn b.Path mark ∧ Simple mark ∧
  ∀ i j c, b.apart i j → mark i c → ¬ mark j c

def Glue (mark : I → C → Prop) (i j : I) :=
  b.Path i j ∨ ∃ c, mark i c ∧ mark j c

theorem pasted (ok : b.OK) {f : I → C → Prop} (m : b.Paint f) :
    b.Valid (b.Glue f) ∧ ConstantOn (b.Glue f) f := by
  have stable : ConstantOn (b.Glue f) f := by
    rintro i j c (p | ⟨d,a,h⟩) u
    · exact m.1 i j c p u
    · rw [m.2.1 i c d u a]
      exact h
  have sym : ∀ {i j}, b.Glue f i j → b.Glue f j i := by
    rintro i j (p | ⟨c,a,h⟩)
    · exact Or.inl (.back p)
    · exact Or.inr ⟨c,h,a⟩
  refine ⟨⟨⟨fun i => Or.inl (.here i),sym,?_⟩,fun _ _ h => Or.inl (.edge h),?_⟩,stable⟩
  · rintro i j k (p | ⟨c,a,h⟩) q
    · rcases q with u | ⟨d,v,w⟩
      · exact Or.inl (.next p u)
      · exact Or.inr ⟨d,m.1 j i d (.back p) v,w⟩
    · exact Or.inr ⟨c,a,stable j k c q h⟩
  · rintro i j a (p | ⟨c,f1,f2⟩)
    · exact ok i j a p
    · exact m.2.2 i j c a f1 f2

-- A prohibition must actually cross the two components. Absence of
-- a same-edge, or disjoint names, is not such a prohibition.
def Barrier (i j : I) :=
  ∃ x y, b.Path i x ∧ b.Path j y ∧ (b.apart x y ∨ b.apart y x)

theorem separated (ok : b.OK) (i j : I) :
    (∀ r, b.Valid r → ¬ r i j) ↔ b.Barrier i j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    let f := fun (x : I) (_ : Unit) => b.Path i x ∨ b.Path j x
    have m : b.Paint f := by
      refine ⟨?_,fun _ _ _ _ _ => Subsingleton.elim _ _,?_⟩
      · rintro x y c a (p|q)
        · exact Or.inl (.next p a)
        · exact Or.inr (.next q a)
      · rintro x y c a (p|q) (v|w)
        · exact ok x y a (.next (.back p) v)
        · exact no ⟨x,y,p,w,.inl a⟩
        · exact no ⟨y,x,v,q,.inr a⟩
        · exact ok x y a (.next (.back q) w)
    exact h _ (b.pasted ok m).1 (Or.inr ⟨(),.inl (.here i),.inr (.here j)⟩)
  · rintro ⟨x,y,p,q,a⟩ r v z
    have h := v.1.trans (v.1.symm (b.included v p)) (v.1.trans z (b.included v q))
    exact a.elim (fun t => v.2.2 x y t h) (fun t => v.2.2 y x t (v.1.symm h))

theorem disjoint (ok : b.OK) (s t : I → Prop) :
    (∀ r, b.Valid r → ∀ i j, s i → t j → ¬ r i j) ↔
      ∀ i j, s i → t j → b.Barrier i j :=
  ⟨fun h i j a d => (b.separated ok i j).mp (fun r v => h r v i j a d),
   fun h r v i j a d => (b.separated ok i j).mpr (h i j a d) r v⟩
end File
end S6
