import Neg60
import Status60
namespace Civil60
open Scope60 CnLaw.Organization
-- Four labelled causal cells. The caller must attest the same party, term, and event
-- for each. A link does not follow from coexistence of breach and harm.
structure Causes where
  other : Bool
  missingN : Bool
  asked : Bool
  missingE : Bool
  noticed : Bool
  understood : Bool
  nn : Bool
  ne : Bool
  en : Bool
  ee : Bool
  deriving Repr, DecidableEq
def missingExplanation (x : Causes) := x.asked && x.missingE
def witnessN (x : Causes) (cross : Bool) :=
  !x.noticed && ((x.missingN && x.nn) || (cross && missingExplanation x && x.en))
def witnessE (x : Causes) (cross : Bool) :=
  !x.understood && ((missingExplanation x && x.ee) || (cross && x.missingN && x.ne))
def required (both p q : Bool) := if both then p && q else p || q
def mayClaim (x : Causes) (cross both : Bool) :=
  x.other && required both (witnessN x cross) (witnessE x cross)

theorem demand (x : Causes) (cross both : Bool) (h : mayClaim x cross both = true) :
    x.other = true ∧ (x.missingN = true ∨ (x.asked = true ∧ x.missingE = true)) := by
  simp only [mayClaim, Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  have v := h.2
  cases both <;>
    simp [required,witnessN,witnessE,missingExplanation] at v <;> grind
theorem noCausation (x : Causes) (cross both : Bool) (a : x.nn = false) (b : x.ne = false)
    (c : x.en = false) (d : x.ee = false) : mayClaim x cross both = false := by
  cases both <;> simp [mayClaim,required,witnessN,witnessE,a,b,c,d]
theorem strictSub (x : Causes) (cross : Bool) (h : mayClaim x cross true = true) :
    mayClaim x cross false = true := by
  simp [mayClaim,required] at h ⊢
  exact ⟨h.1,Or.inl h.2.1⟩
theorem eitherSub (x : Causes) (both : Bool) (h : mayClaim x false both = true) :
    mayClaim x true both = true := by
  cases both <;> simp [mayClaim,required,witnessN,witnessE] at h ⊢ <;> grind
theorem linguistic (x : Causes) :
    eval (Neg60.value x.noticed x.understood) Neg60.shared = (!x.noticed || !x.understood) ∧
    eval (Neg60.value x.noticed x.understood) Neg60.wide = (!x.noticed && !x.understood) := by
  change _ ∧ ((!(x.noticed || x.understood)) = (!x.noticed && !x.understood))
  exact ⟨rfl,by cases x.noticed <;> cases x.understood <;> rfl⟩
def C07 : Causes := ⟨true,false,true,true,true,false,false,false,false,true⟩
def off : Causes := ⟨true,true,false,false,true,false,false,true,false,false⟩
theorem divergence : mayClaim C07 false false = true ∧ mayClaim C07 false true = false ∧
    mayClaim off true false = true ∧ mayClaim off false false = false := by decide

def classification (purpose pre unnegotiated : FactStatus) :=
  purpose.and (pre.and unnegotiated)
def repeatBar (business pre unnegotiated noUse sole refutedPurpose : Bool) :=
  business && pre && unnegotiated && noUse && sole && !refutedPurpose
theorem independent :
    repeatBar true true true true true false = true ∧
      classification .undetermined .established .established = .undetermined ∧
      classification .established .established .established = .established ∧
      classification .negated .established .established = .negated := by decide
theorem purposeOpen (p : Bool) :
    Status60.admits (classification .undetermined .established .established) p := Or.inl rfl

-- Distinguish the effect of an exemption itself and the separately disputed reference route.
def loss (harm intentional gross : Bool) := harm && (intentional || gross)
def viaBoth (strict : Bool) (general damage : FactStatus) :=
  if strict then general.and damage else general.or damage
theorem viaDisagreement : loss true false true = true ∧
    viaBoth false .undetermined .established = .established ∧
    viaBoth true .undetermined .established = .undetermined := by decide
end Civil60

#print axioms Civil60.demand
#print axioms Civil60.noCausation
#print axioms Civil60.strictSub
#print axioms Civil60.eitherSub
#print axioms Civil60.linguistic
#print axioms Civil60.divergence
#print axioms Civil60.independent
#print axioms Civil60.purposeOpen
#print axioms Civil60.viaDisagreement
