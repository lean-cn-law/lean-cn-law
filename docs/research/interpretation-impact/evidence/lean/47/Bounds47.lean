import Master47
namespace Bounds47
open Origin47 Separate47 Minimum47
variable {W H U V Q B : Type} (D : W → Prop) (A : W → H → Prop)
    (raw : W → U) (v : W → V) (test : W → Q → B)
    (ad : (Q → Prop) → Prop) (fee : (Q → Prop) → Nat)

def loss (S : Q → Prop) := ∀ x y, conflict D A v x y → raw x ≠ raw y →
  ∃ q, S q ∧ test x q ≠ test y q

theorem split (path : ∀ x y, D x → D y → raw x = raw y → v x = v y) (S : Q → Prop) :
    exactAt D A v test S ↔ exactAt D A raw test S ∧ loss D A raw v test S := by
  rw [separation,separation]
  constructor
  · intro h
    exact ⟨fun x y c => h x y ⟨c.1,c.2.1,c.2.2.1,path x y c.1 c.2.1 c.2.2.2⟩,
      fun x y c _ => h x y c⟩
  · rintro ⟨a,b⟩ x y c
    by_cases e : raw x = raw y
    · exact a x y ⟨c.1,c.2.1,c.2.2.1,e⟩
    · exact b x y c e

theorem bounds (path : ∀ x y, D x → D y → raw x = raw y → v x = v y)
    (s t u : Q → Prop) (source : best D A raw test ad fee s)
    (internal : ad t ∧ loss D A raw v test t)
    (low : ∀ z, ad z → loss D A raw v test z → fee t ≤ fee z)
    (join : ad (fun q => s q ∨ t q))
    (sub : fee (fun q => s q ∨ t q) ≤ fee s + fee t)
    (opt : best D A v test ad fee u) :
    max (fee s) (fee t) ≤ fee u ∧ fee u ≤ fee s + fee t := by
  obtain ⟨a,b⟩ := (split D A raw v test path u).mp opt.2.1
  refine ⟨Nat.max_le.mpr ⟨source.2.2 _ opt.1 a,low _ opt.1 b⟩,Nat.le_trans (opt.2.2 _ join ?_) sub⟩
  apply (split _ _ _ _ _ path _).mpr
  constructor
  · apply (separation _ _ _ _ _).mpr
    intro x y h
    obtain ⟨q,m,e⟩ := (separation _ _ _ _ _).mp source.2.1 x y h
    exact ⟨q,Or.inl m,e⟩
  · intro x y h e
    obtain ⟨q,m,n⟩ := internal.2 x y h e
    exact ⟨q,Or.inr m,n⟩

-- A and C cost two each. Shared B costs three; its price can beat both cuts together.
def price (a b c : Bool) : Nat := (if a then 2 else 0) +
  (if b then 3 else 0) + (if c then 2 else 0)
theorem overlap :
    (∀ a b c, (a || b) = true → 2 ≤ price a b c) ∧
    (∀ a b c, (b || c) = true → 2 ≤ price a b c) ∧
    (∀ a b c, (a || b) = true → (b || c) = true → 3 ≤ price a b c) ∧
    price true false false = 2 ∧ price false false true = 2 ∧
    price false true false = 3 ∧ price true false true = 4 := by decide

def reinject (i : Nat) (b : Bool) := if i=1 then b else false
theorem nonmonotone :
    born (fun _ => True) id reinject false true 0 ∧
    born (fun _ => True) id reinject false true 2 ∧
    ¬ chain (fun _ => True) reinject 2 := by
  refine ⟨⟨trivial,trivial,Bool.false_ne_true,rfl⟩,
    ⟨⟨trivial,trivial,Bool.false_ne_true,rfl⟩,Bool.false_ne_true⟩,?_⟩
  exact fun h => Bool.false_ne_true (h 0 (by decide) false true trivial trivial rfl)

theorem masked :
    conflict (fun _ => True) id (fun _ => ()) false true ∧
    ∀ x y : Bool, ¬conflict (fun _ => True) (fun b => b && false) (fun _ => ()) x y := by
  exact ⟨⟨trivial,trivial,Bool.false_ne_true,rfl⟩,fun _ _ h => h.2.2.1 (by simp)⟩

open Cases42 CnLaw.Semantics.TortLiabilityBoundaries
def claims (p : State) (b : Bool) := b = false ∨ accrued p
def ask (p : State) (_ : Unit) := p.2
theorem incurred (S : Unit → Prop) :
    exactAt (fun _ => True) claims Prod.fst ask S ↔ S () := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply informationLost
    refine ⟨fun o => claims (o,true) true,?_⟩
    intro p
    have e := h p (p.1,true) trivial trivial
      ((sameKey _ _ _ _ _).mpr ⟨rfl,fun q m => (no (by cases q; exact m)).elim⟩)
    change accrued p ↔ claims (p.1,true) true
    rw [← e]
    simp [claims]
  · intro yes x y _ _ k
    obtain ⟨a,b⟩ := (sameKey _ _ _ _ _).mp k
    exact congrArg claims (Prod.ext a (b () yes))

open CnLaw.Examples.GuidingCases
def trace (x : Motion × Bool) := fun _ : Nat => x.2
def answer (x : Motion × Bool) (_ : Unit) := Source42.eval (trace x) stopRule = true
theorem signal (S : Unit → Prop) :
    exactAt (fun _ => True) answer (fun _ => ()) (fun x _ => x.2) S ↔ S () := by
  have eq (x : Motion × Bool) (a : Unit) : answer x a ↔ x.2 = false := by
    unfold answer
    rw [signalExact (trace x) x.1]
    rcases x with ⟨m,b⟩
    cases m <;> cases b <;> decide
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    let x : Motion × Bool := (.walking,false)
    let y : Motion × Bool := (x.1,true)
    have e := h x y trivial trivial
      ((sameKey _ _ _ _ _).mpr ⟨rfl,fun q m => (no (by cases q; exact m)).elim⟩)
    have k := (eq x ()).mpr rfl
    rw [e] at k
    exact (Ne.symm Bool.false_ne_true) ((eq y ()).mp k)
  · intro yes x y _ _ k
    have e : x.2 = y.2 := ((sameKey _ _ _ _ _).mp k).2 () yes
    exact funext fun a => propext ((eq x a).trans ((by rw [e] : x.2 = false ↔ y.2 = false).trans (eq y a).symm))
end Bounds47

#print axioms Bounds47.split
#print axioms Bounds47.bounds
#print axioms Bounds47.overlap
#print axioms Bounds47.nonmonotone
#print axioms Bounds47.masked
#print axioms Bounds47.incurred
#print axioms Bounds47.signal
