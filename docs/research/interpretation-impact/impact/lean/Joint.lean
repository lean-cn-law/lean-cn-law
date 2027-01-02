import Signed
/- No assumption on how many distinct joint answers can occur. We track
   equivalence relations, one per possible classification. This is the
   information model of equality/disequality alone. -/
namespace Joint
open Signed
variable {X V : Type} {e : Book X} {x y z : X}

structure Explains (e : Book X) (r : X → X → Prop) : Prop where
  eqv : Equivalence r
  agree : ∀ a b, e a b false → r a b
  differ : ∀ a b, e a b true → ¬ r a b

def Live (e : Book X) := ∃ r, Explains e r

inductive Link (e : Book X) : X → X → Prop where
  | stay (a) : Link e a a
  | step {a b} : e a b false → Link e a b
  | back {a b} : Link e a b → Link e b a
  | join {a b c} : Link e a b → Link e b c → Link e a c

def Clash (e : Book X) (x y : X) :=
  ∃ a b, e a b true ∧ ((Link e a x ∧ Link e b y) ∨ (Link e a y ∧ Link e b x))

theorem sound {r : X → X → Prop} (fit : Explains e r) (path : Link e x y) : r x y := by
  induction path with
  | stay => exact fit.eqv.refl _
  | step h => exact fit.agree _ _ h
  | back _ ih => exact fit.eqv.symm ih
  | join _ _ h k => exact fit.eqv.trans h k

theorem consistency : Live e ↔ ∀ a b, e a b true → ¬ Link e a b := by
  constructor
  · rintro ⟨r,h⟩ a b d p
    exact h.differ _ _ d (sound h p)
  · intro h
    exact ⟨Link e,⟨⟨Link.stay,Link.back,Link.join⟩,fun _ _ => Link.step,h⟩⟩

theorem finest (l : Live e) : Explains e (Link e) :=
  ⟨⟨Link.stay,Link.back,Link.join⟩,fun _ _ => Link.step,consistency.mp l⟩

theorem same_iff (l : Live e) :
    Link e x y ↔ ∀ r, Explains e r → r x y :=
  ⟨fun p _ h => sound h p,fun h => h _ (finest l)⟩

theorem separate {r : X → X → Prop} (fit : Explains e r) (c : Clash e x y) : ¬ r x y := by
  intro t
  rcases c with ⟨a,b,d,⟨af,bf⟩|⟨af,bf⟩⟩
  · exact fit.differ a b d (fit.eqv.trans (sound fit af)
      (fit.eqv.trans t (fit.eqv.symm (sound fit bf))))
  · exact fit.differ a b d (fit.eqv.trans (sound fit af)
      (fit.eqv.trans (fit.eqv.symm t) (fit.eqv.symm (sound fit bf))))

def Near (e : Book X) (x y a : X) := Link e a x ∨ Link e a y
def Fuse (e : Book X) (x y a b : X) :=
  Link e a b ∨ (Near e x y a ∧ Near e x y b)

theorem transport {a b : X} (p : Link e a b) (h : Near e x y b) : Near e x y a :=
  h.imp (Link.join p) (Link.join p)

theorem coarsen (l : Live e) (h : ¬ Clash e x y) : Explains e (Fuse e x y) := by
  constructor
  · refine ⟨fun a => .inl (.stay a),?_,?_⟩
    · intro a b d
      exact d.elim (fun p => .inl (.back p)) (fun k => .inr ⟨k.2,k.1⟩)
    · intro a b c u v
      rcases u with p|⟨l₁,l₂⟩ <;> rcases v with q|⟨r₁,r₂⟩
      · exact .inl (.join p q)
      · exact .inr ⟨transport p r₁,r₂⟩
      · exact .inr ⟨l₁,transport (.back q) l₂⟩
      · exact .inr ⟨l₁,r₂⟩
  · exact fun _ _ p => .inl (.step p)
  · intro a b d f
    have ne := consistency.mp l a b d
    rcases f with p|⟨ax|ay,bx|by'⟩
    · exact ne p
    · exact ne (.join ax (.back bx))
    · exact h ⟨a,b,d,.inl ⟨ax,by'⟩⟩
    · exact h ⟨a,b,d,.inr ⟨ay,bx⟩⟩
    · exact ne (.join ay (.back by'))

theorem different_iff (l : Live e) :
    Clash e x y ↔ ∀ r, Explains e r → ¬ r x y := by
  constructor
  · exact fun p _ h => separate h p
  · intro all
    apply Classical.byContradiction
    intro n
    exact all _ (coarsen l n) (.inr ⟨.inl (.stay x),.inr (.stay y)⟩)

theorem undecided (l : Live e) (n : ¬ Link e x y) (m : ¬ Clash e x y) :
    ∃ r s, Explains e r ∧ Explains e s ∧ r x y ∧ ¬ s x y :=
  ⟨_,_,coarsen l m,finest l,.inr ⟨.inl (.stay x),.inr (.stay y)⟩,n⟩

-- Arbitrary equivalences are realisable even as singleton answer sets:
-- use equivalence classes as the values. A fixed small alphabet or
-- additional legal restrictions may permit strictly stronger deductions.
theorem realise (r : X → X → Prop) (h : Equivalence r) :
    ∃ target : X → (X → Prop), ∀ a b, r a b ↔ target a = target b := by
  refine ⟨r,?_⟩
  intro a b
  constructor
  · intro ab
    funext c
    exact propext ⟨h.trans (h.symm ab),h.trans ab⟩
  · intro eq
    exact (congrFun eq b).mpr (h.refl b)

theorem actual (answer : X → V)
    (a : ∀ u v, e u v false → answer u = answer v)
    (b : ∀ u v, e u v true → answer u ≠ answer v) :
    Explains e (fun u v => answer u = answer v) :=
  ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,a,b⟩

end Joint
