import Anchors
namespace WorkPolicy
open CnLaw.Semantics.ThirdPartyWorkInjury

structure File where
  cause : Bool
  ground : Bool
  suit : Option Bool
  received : Option Bool
  item : BenefitItem

def answer (f : File) :=
  reviewPaymentRefusal f.cause f.ground ⟨f.suit,f.received⟩ f.item

def enabled (f : File) := f.cause && f.ground

-- This mask is sufficient. It deliberately reopens some cases with
-- two different but equally unresolved payment records.
def keep (f g : File) : Bool :=
  if enabled f then
    enabled g && decide (f.suit = g.suit) &&
      (decide (f.suit ≠ some true) || decide (f.item = g.item))
  else !enabled g

theorem ok (f g : File) (h : keep f g = true) : answer f = answer g := by
  by_cases a : enabled f = true
  · simp only [keep,a,ite_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    obtain ⟨⟨b,e⟩,k⟩ := h
    have af : f.cause = true ∧ f.ground = true := Bool.and_eq_true _ _ |>.mp a
    have ag : g.cause = true ∧ g.ground = true := Bool.and_eq_true _ _ |>.mp b
    unfold answer
    rw [af.1,af.2,ag.1,ag.2,← e]
    rcases k with k | k
    · cases z : f.suit with
      | none => rw [(payment_suit_evidence _ _).2,(payment_suit_evidence _ _).2]
      | some v =>
        cases v
        · rw [(payment_suit_evidence _ _).1,(payment_suit_evidence _ _).1]
        · contradiction
    · rw [k]
      exact ManyValues.compensation_independent _ _ _ _ _ _
  · have b : ¬ enabled g = true := by simpa [keep,a] using h
    exact ManyValues.both_out _ _ _ _ _ _ _ _
      (by simpa [enabled] using a) (by simpa [enabled] using b)

theorem not_exact :
    let a : File := ⟨true,true,some true,none,.medical 1 none⟩
    let b : File := ⟨true,true,some true,none,.medical 1 (some 2)⟩
    keep a b = false ∧ answer a = answer b := by decide
end WorkPolicy
