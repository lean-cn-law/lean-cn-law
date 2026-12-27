import MasterTrace
namespace Trace46
open Audit46
variable {X A W E V I R : Type} (f : Packet X A W E V)
variable (dep : I → E → Prop) (k : Nat)
variable [hitDec : ∀ l q, Decidable (Groups48.hit dep l q)] [DecidableEq V]

-- The full query space is unnecessary for deciding existence. Test each
-- opposed row pair against each pair of possible corruptions instead.
def pairTest (B : List (List I)) :=
  f.rows.all fun a => f.rows.all fun b =>
    (f.model.target a == f.model.target b) ||
    B.all fun l => B.all fun s => (tab f).menu.any fun q =>
      !decide (Groups48.hit dep l q) && !decide (Groups48.hit dep s q) &&
        !(f.model.read a q == f.model.read b q)

theorem fast (c : Evidence f) (B : List (List I)) (cat : catalog f dep k B) :
    pairTest f dep B = true ↔ unique f (damage dep k) := by
  rw [collisionTest f c]
  simp only [pairTest,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,beq_eq_false_iff_ne,beq_iff_eq]
  constructor
  · rintro pass a b ma mb ne _ _ ⟨l,hl,rfl⟩ ⟨s,hs,rfl⟩
    obtain ⟨p,hp,u⟩ := cat.2 l hl
    obtain ⟨r,hr,v⟩ := cat.2 s hs
    obtain ⟨q,m,⟨nu,nv⟩,d⟩ := (pass a ma b mb).resolve_left ne p hp r hr
    exact ⟨q,m,fun t => nu (u q m t),fun t => nv (v q m t),d⟩
  · intro test a ma b mb
    by_cases h : f.model.target a = f.model.target b
    · exact .inl h
    · right
      intro l u s v
      obtain ⟨q,m,nu,nv,d⟩ := test a b ma mb h _ _ ⟨l,cat.1 l u,rfl⟩ ⟨s,cat.1 s v,rfl⟩
      exact ⟨q,m,⟨nu,nv⟩,d⟩

def quick (B : List (List I)) :=
  Policy.live f.history && !f.rows.isEmpty && pairTest f dep B

variable [DecidableEq E] [Inhabited V]
theorem sameDecision (c : Evidence f) (B : List (List I)) (cat : catalog f dep k B) :
    quick f dep B = true ↔ gate f dep B = true := by
  simp only [quick,gate,Bool.and_eq_true,fast f dep k c B cat,
    decideAll f _ _ c (screen_correct f dep k B cat)]

theorem endToEnd (g : Supports.Net R E) (init : R → Prop) (c : Evidence f)
    (B : List (List I)) (cat : catalog f dep k B)
    (src : Nat → Chronicle.Event R) (a len : Nat) (xs : List (Nat × Chronicle.Event R))
    (bindLog : Policy.live f.history = true ↔ Chronicle.linked src a (a+len) xs)
    (inv : inventory f g init (xs.map Prod.snd)) :
    quick f dep B = true ↔ xs = Chronicle.fetch src a len ∧ (∃ x, f.domain x) ∧
       survivingPairs f dep k g init ((Chronicle.fetch src a len).map Prod.snd) :=
  (sameDecision f dep k c B cat).trans (complete f dep k g init c B cat src a len xs bindLog inv)

-- A feasible detector for the changed record is not a clearance for a
-- particular old ticket. Re-opening is per claim, with its own continuity.
omit hitDec [DecidableEq E] [Inhabited V] [DecidableEq V] in
theorem oldTicket {J Z : Type} (g : Supports.Net R J) (init : R → Prop) (c : Evidence f)
    (poss : List (Chronicle.Event R) → Prop)
    (old : J → Z) (proj : V → J → Z) (ask : J → Prop) :
    Safe46.Correct (ticket f old (fun j => (∃ es, poss es) ∧
      ∀ es, poss es → Supports.Valid g (Chronicle.retained init es) j) proj) f.domain ask ↔
      ∀ j, (¬ ((∃ w, w ∈ f.rows) ∧ ((∃ es, poss es) ∧ ¬Supports.required g init poss j) ∧
        ∀ w ∈ f.rows, old j = proj (f.model.target w) j)) → ask j := by
  rw [reopen f c]
  have keep (j) : (∀ es, poss es → Supports.Valid g (Chronicle.retained init es) j) ↔
      ¬Supports.required g init poss j := by
    constructor
    · exact fun h ⟨es,p,d⟩ => (Supports.propagate g init es j).2 d (h es p)
    · exact fun h es p => Classical.byContradiction fun z =>
        h ⟨es,p,(Supports.propagate g init es j).1 z⟩
  simp only [keep]
end Trace46
