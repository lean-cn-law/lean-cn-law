import Fence60
import Signed60
namespace Release60
open Surface59 Fence60
-- Local policy for proposing a two-or-more-place reading, not automatic legal licensing.
def punctuation := Front60.quotes ++ ["\"".toList,"'".toList,"‘".toList,"’".toList,
  "『".toList,"』".toList,"《".toList,"》".toList]
def Eligible := Txt → Candidate → Bool
def clear (permit : Eligible) (s : Txt) :=
  !Front60.risk s punctuation && (review s).isEmpty && (raw s).all (permit s)
def propose (permit : Eligible) (s : Txt) :=
  if clear permit s then raw s else []
theorem spec (permit : Eligible) (s : Txt) (p : Candidate) :
    p ∈ propose permit s ↔ p ∈ raw s ∧ Front60.risk s punctuation = false ∧
          review s = [] ∧ ∀ t ∈ raw s, permit s t = true := by
  have e : clear permit s = true ↔ Front60.risk s punctuation = false ∧
          review s = [] ∧ ∀ t ∈ raw s, permit s t = true := by
    simp [clear,List.all_eq_true,and_assoc]
  rw [← e]
  cases h : clear permit s <;> simp [propose,h]
theorem safe (permit : Eligible) (s : Txt) (p : Candidate)
    (yes : p ∈ propose permit s) :
    route s p = .ok p ∧ p ∈ tentative s ∧ permit s p = true := by
  obtain ⟨m,_,r,h⟩ := (spec _ _ _).mp yes
  exact ⟨(routable s p m r).1,(routable s p m r).2,h p m⟩
theorem sound (permit : Eligible) (s : Txt) (law : Candidate → Prop)
    (authorised : ∀ p ∈ raw s, permit s p = true → law p) :
    ∀ p ∈ propose permit s, law p := by
  intro p h
  exact authorised p ((spec _ _ _).mp h).1 (safe _ _ _ h).2.2
theorem complete (permit : Eligible) (s : Txt) (law : Candidate → Prop)
    (inhabited : ∃ p, law p) :
    (∀ p, law p → p ∈ propose permit s) ↔
      (∀ p, law p → p ∈ raw s) ∧ clear permit s = true := by
  constructor
  · intro h
    obtain ⟨p,m⟩ := inhabited
    have a := h p m
    refine ⟨fun t b => ((spec _ _ _).mp (h t b)).1,?_⟩
    cases e : clear permit s with
    | false => simp [propose,e] at a
    | true => rfl
  · rintro ⟨sub,c⟩ p m
    simpa [propose,c] using sub p m
def signed (names : List Txt) (l r : Txt) :=
  if Front60.risk (l ++ r) punctuation then [] else Signed60.filterPositive names l r
theorem signedGate (names : List Txt) (l r : Txt) (p : LinkRaw59.Frame) :
    p ∈ signed names l r ↔ Front60.risk (l ++ r) punctuation = false ∧
        p ∈ Signed60.filterPositive names l r := by
  cases t : Front60.risk (l ++ r) punctuation <;> simp [signed,t]
theorem reject (names : List Txt) (l r : Txt) (i : Txt) (m : i ∈ punctuation) (h : i ≠ []) (p : Eligible) :
    propose p (l ++ (i ++ r)) = [] ∧ signed names l (i ++ r) = [] := by
  have risk := (Front60.riskIff (l ++ (i ++ r)) punctuation).mpr ⟨i,m,h,l,r,rfl⟩
  simp [propose,clear,signed,risk]
end Release60

#print axioms Release60.spec
#print axioms Release60.safe
#print axioms Release60.sound
#print axioms Release60.complete
#print axioms Release60.signedGate
#print axioms Release60.reject
