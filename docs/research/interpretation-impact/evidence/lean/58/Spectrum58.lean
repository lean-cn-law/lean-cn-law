import Flex58
import Blocks58
import ScopeKey58
namespace Spectrum58
open Scope58 ScopeKey58 Local58 Blocks58 Decode58
variable {X F V H U : Type} [DecidableEq X] [DecidableEq F] [DecidableEq V]
  (u : List X) (cs : List (List X)) (r : X → Env F → V) (fields : X → List F)

def pool := u.flatMap fields

omit [DecidableEq F] in
theorem enough (locality : ∀ x ∈ u, Depends (fields x) (r x)) :
    Depends (pool u fields) (spectrum u cs r) := by
  intro a b agree
  have stable (x : X) (m : x ∈ u) : r x a = r x b :=
    locality x m a b (fun f h => agree f (List.mem_flatMap.mpr ⟨x,m,h⟩))
  apply (sameIff u cs r a b).mp
  simp only [same,forward,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨fun x m => .inl (stable x m),fun x m => .inl (stable x m).symm⟩

def compute : Option (List F) :=
  if feasible u cs then some (Flex58.key (pool u fields) (same u cs r)) else none

theorem admission : compute u cs r fields ≠ none ↔ live u cs := by
  rw [← feasibleIff,compute]
  split <;> simp_all

theorem exactMinimum (locality : ∀ x ∈ u, Depends (fields x) (r x)) (keys : List F)
    (ok : compute u cs r fields = some keys) :
    live u cs ∧ ∀ kept : List F, Depends kept (spectrum u cs r) ↔ keys ⊆ kept := by
  unfold compute at ok
  split at ok
  · rename_i yes
    have e := Option.some.inj ok
    rw [← e]
    exact ⟨(feasibleIff u cs).mp yes,Flex58.least _ _ (sameIff u cs r) _
      (enough u cs r fields locality)⟩
  · cases ok

-- Every retained field has two facts differing at most in that field,
-- one common interpretation family, and a complete output that changes.
theorem necessary (locality : ∀ x ∈ u, Depends (fields x) (r x)) {keys : List F}
    (ok : compute u cs r fields = some keys) {k : F} (member : k ∈ keys) :
    ∃ a : Env F, ∃ s, fits u cs s ∧ ∃ v,
      ¬ (Family58.Has r s (Decide58.setAt k false a) v ↔
         Family58.Has r s (Decide58.setAt k true a) v) := by
  unfold compute at ok
  split at ok
  · rw [← Option.some.inj ok] at member
    have piv := ((Flex58.evidence _ _ (sameIff u cs r) _
      (enough u cs r fields locality) k).mp member).2
    obtain ⟨a,diff⟩ := piv
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro no
    apply diff
    funext w v
    exact propext (Classical.byContradiction fun fails =>
      no ⟨w.val,w.property,v,fails⟩)
  · cases ok

abbrev Parsed (F H : Type) := List (Row F (Tagged H))
variable [DecidableEq U] [DecidableEq H]
  (d : List (Word U F H)) (t : List U) (requirements : List (List (Parsed F H)))

def fromText : Option (List F) :=
  compute (read d t) requirements (fun x w => run w x) footprint

omit [DecidableEq F] [DecidableEq H] in
theorem rows (x : Parsed F H) : x ∈ read d t ↔
    ∃ p, Valid d t p ∧ compile (Scope58.mark 0 p) = x := by
  simp only [Scope58.read,List.mem_map,parseIff]

theorem textLive : fromText d t requirements ≠ none ↔
    ∃ s : Parsed F H → Prop,
      (∀ x, s x → ∃ p, Valid d t p ∧ compile (Scope58.mark 0 p) = x) ∧
      (∃ x, s x) ∧ ∀ c ∈ requirements, ∃ x ∈ c, s x := by
  rw [fromText,admission]
  unfold Blocks58.live External57.Live
  change (∃ s, fits _ _ s) ↔ _
  simp only [fitsIff,rows]

-- All readings in the same family evaluate on the same assignment.
-- Decoding ambiguity is kept. One complete output is one ordered list of
-- tagged effects. It cannot be assembled from different readings.
def casesAgree (kept : List F) : Prop :=
  ∀ a b, SameOn kept a b → ∀ s, fits (read d t) requirements s →
   ∀ v, (∃ p, Valid d t p ∧ s (compile (Scope58.mark 0 p)) ∧ interpret a (Scope58.mark 0 p) = v) ↔
        (∃ p, Valid d t p ∧ s (compile (Scope58.mark 0 p)) ∧ interpret b (Scope58.mark 0 p) = v)

omit [DecidableEq F] [DecidableEq H] in
theorem identity (s : Parsed F H → Prop) (q : fits (read d t) requirements s)
    (w : Env F) (v : List (Tagged H)) :
    Family58.Has (fun x u => run u x) s w v ↔
     ∃ p, Valid d t p ∧ s (compile (Scope58.mark 0 p)) ∧ interpret w (Scope58.mark 0 p) = v := by
  constructor
  · rintro ⟨x,sx,eq⟩
    obtain ⟨p,hp,rfl⟩ := (rows d t x).mp (((fitsIff _ _ _).mp q).1 _ sx)
    exact ⟨p,hp,sx,(correct _ w).symm.trans eq⟩
  · rintro ⟨p,hp,sp,eq⟩
    exact ⟨_,sp,(correct _ w).trans eq⟩

theorem classify {keys : List F} (ok : fromText d t requirements = some keys) :
    (∃ p, Valid d t p) ∧ live (read d t) requirements ∧
    ∀ kept : List F, casesAgree d t requirements kept ↔ keys ⊆ kept := by
  obtain ⟨live,minimum⟩ := exactMinimum (read d t) requirements (fun x w => run w x)
    footprint (fun r _ => ScopeKey58.covers r) _ ok
  obtain ⟨s,hs⟩ := live
  obtain ⟨mem,⟨x,hx⟩,_⟩ := (fitsIff _ _ _).mp hs
  obtain ⟨p,hp,_⟩ := (rows d t x).mp (mem x hx)
  refine ⟨⟨p,hp⟩,⟨_,hs⟩,?_⟩
  intro kept
  rw [← minimum]
  constructor
  · intro test a b eq
    funext z v
    exact propext ((identity _ _ _ _ z.property a v).trans
      ((test a b eq z.val z.property v).trans (identity _ _ _ _ z.property b v).symm))
  · intro safe a b eq s f v
    rw [← identity _ _ _ _ f a v,← identity _ _ _ _ f b v]
    exact Iff.of_eq (congrFun (congrFun (safe a b eq) ⟨_,f⟩) v)
end Spectrum58
#print axioms Spectrum58.enough
#print axioms Spectrum58.admission
#print axioms Spectrum58.exactMinimum
#print axioms Spectrum58.necessary
#print axioms Spectrum58.rows
#print axioms Spectrum58.textLive
#print axioms Spectrum58.identity
#print axioms Spectrum58.classify
