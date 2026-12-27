import Hidden
namespace Provenance
open Audit46 Trace46
variable {N : Type}

-- Travel from a document toward sources on which it may rely.
inductive Up (edge : N → N → Prop) (q : N) : N → Prop
  | here : Up edge q q
  | more {a b} : Up edge q a → edge a b → Up edge q b

def Whole (a : N → N → Prop) (q : N) (s : N → Prop) :=
  s q ∧ ∀ x y, s x → a x y → s y

theorem upper {a : N → N → Prop} {q : N} {s : N → Prop} (h : Whole a q s)
    {x} (u : Up a q x) : s x := by
  induction u with
  | here => exact h.1
  | more _ e ih => exact h.2 _ _ ih e

theorem exactClosure (a : N → N → Prop) (q : N) (s : N → Prop) :
    (∀ x, s x ↔ Up a q x) ↔ Whole a q s ∧ ∀ x, s x → Up a q x := by
  constructor
  · intro h
    exact ⟨⟨(h q).2 .here,fun x y p e => (h y).2 (.more ((h x).1 p) e)⟩,fun x => (h x).1⟩
  · rintro ⟨c,m⟩ x
    exact ⟨m x, upper c⟩

theorem extend {a b : N → N → Prop} {q : N} (h : ∀ x y, a x y → b x y)
    {x} (u : Up a q x) : Up b q x := by
  induction u with
  | here => exact .here
  | more _ e ih => exact .more ih (h _ _ e)

-- Only ancestors of this question require a complete predecessor inventory.
theorem frontier {lo real : N → N → Prop} {q : N} (sub : ∀ x y, lo x y → real x y)
    (checkedEdges : ∀ x y, Up lo q x → real x y → lo x y) :
    ∀ x, Up lo q x ↔ Up real q x := by
  exact (exactClosure real q _).2 ⟨⟨.here, fun x y h e => .more h (checkedEdges x y h e)⟩,
    fun _ => extend sub⟩

def common (edge : N → N → Prop) (root : N → Prop) (a b : N) :=
  ∃ x, root x ∧ Up edge a x ∧ Up edge b x

theorem commonMono {a b : N → N → Prop} {r : N → Prop} {x y : N}
    (h : ∀ i j, a i j → b i j) (c : common a r x y) : common b r x y := by
  obtain ⟨p,hp,u,v⟩ := c
  exact ⟨p,hp,extend h u,extend h v⟩

def Between (lo hi a : N → N → Prop) :=
  (∀ i j, lo i j → a i j) ∧ ∀ i j, a i j → hi i j

theorem brackets {lo hi : N → N → Prop} (h : ∀ i j, lo i j → hi i j)
    (r : N → Prop) (x y : N) :
    ((∀ a, Between lo hi a → common a r x y) ↔ common lo r x y) ∧
    ((∃ a, Between lo hi a ∧ common a r x y) ↔ common hi r x y) := by
  exact ⟨⟨fun all => all lo ⟨fun _ _ => id,h⟩,fun m _ k => commonMono k.1 m⟩,
    ⟨fun ⟨_,k,m⟩ => commonMono k.2 m,fun m => ⟨hi,⟨h,fun _ _ => id⟩,m⟩⟩⟩

-- A complete separation certificate consists of two closed cones with
-- no shared admissible root. Arbitrary names and unrelated edges are harmless.
theorem separate (a : N → N → Prop) (r : N → Prop) (x y : N) :
    ¬common a r x y ↔ ∃ s t, Whole a x s ∧ Whole a y t ∧
      ∀ p, r p → s p → ¬t p := by
  constructor
  · intro no
    exact ⟨Up a x,Up a y,⟨.here,fun _ _ h e => .more h e⟩,
      ⟨.here,fun _ _ h e => .more h e⟩,fun p z l u => no ⟨p,z,l,u⟩⟩
  · rintro ⟨s,t,b,c,d⟩ ⟨p,z,l,u⟩
    exact d p z (upper b l) (upper c u)

variable {X A W E V I : Type} (f : Packet X A W E V)
def footprint (doc : E → N) (origin : I → N) (a : N → N → Prop) (i : I) (q : E) :=
  Up a (doc q) (origin i)

theorem shift {p t : I → E → Prop} (k : Nat) (c : Evidence f)
    (sub : ∀ i q, active f q → p i q → t i q)
    (ok : unique f (damage t k)) : unique f (damage p k) := by
  rw [priceOfFault f _ _ c] at ok ⊢
  intro a b ha hb ne xs l
  obtain ⟨q,m,d,no⟩ := ok a b ha hb ne xs l
  exact ⟨q,m,d,fun ⟨i,u,v⟩ => no ⟨i,u,sub i q m v⟩⟩

theorem universal (doc : E → N) (origin : I → N) (k : Nat) (c : Evidence f)
    {lo hi : N → N → Prop} (h : ∀ i j, lo i j → hi i j) :
    (∀ a, Between lo hi a → unique f (damage (footprint doc origin a) k)) ↔
      unique f (damage (footprint doc origin hi) k) := by
  exact ⟨fun all => all hi ⟨h,fun _ _ => id⟩,fun u _ m =>
    shift f k c (fun _ _ _ l => extend m.2 l) u⟩

theorem localAgreement (doc : E → N) (origin : I → N) (k : Nat) (c : Evidence f)
    {lo real : N → N → Prop} (h : ∀ i j, lo i j → real i j)
    (checkedEdges : ∀ q, active f q → ∀ i j, Up lo (doc q) i → real i j → lo i j) :
    unique f (damage (footprint doc origin lo) k) ↔
      unique f (damage (footprint doc origin real) k) :=
  ⟨shift f k c (fun i q m u => (frontier h (checkedEdges q m) (origin i)).2 u),
   shift f k c (fun _ _ _ u => extend h u)⟩
end Provenance
