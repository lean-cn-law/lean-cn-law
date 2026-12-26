import Pinned
namespace Partial41
variable {K : Type}
def agrees (obs : K → Option Bool) (x : K → Bool) :=
  ∀ k b, obs k = some b → x k = b
def allOf (need x : K → Bool) := ∀ k, x k = need k
def fill (obs : K → Option Bool) (d : K → Bool) := fun k => (obs k).getD (d k)
theorem consistent (obs : K → Option Bool) (d : K → Bool) :
    agrees obs (fill obs d) := by
  intro k b h
  simp [fill,h]

theorem possible (obs : K → Option Bool) (d : K → Bool) :
    (∃ x, agrees obs x ∧ allOf d x) ↔ ∀ k, obs k ≠ some (!(d k)) := by
  constructor
  · rintro ⟨x,m,e⟩ k h
    have z := (e k).symm.trans (m k _ h)
    cases u : d k <;> simp [u] at z
  · intro h
    refine ⟨d,?_,fun _ => rfl⟩
    intro k b v
    have t := h k
    rw [v] at t
    cases u : d k <;> cases b <;> simp_all

theorem forced (obs : K → Option Bool) (d : K → Bool) :
    (∀ x, agrees obs x → allOf d x) ↔ ∀ k, obs k = some (d k) := by
  constructor
  · intro h k
    have u := h _ (consistent obs (fun j => !(d j))) k
    unfold fill at u
    cases m : obs k with
    | none => cases a : d k <;> simp [a,m] at u
    | some b => simp [m] at u; rw [u]
  · exact fun h x a k => a k _ (h k)
end Partial41

namespace Stream41
open CnLaw.Examples.GuidingCases Partial41
inductive Gate | clause | similar | permission | request | hard
def obs (r : Stream189) : Gate → Option Bool
  | .clause => r.activeExclusive
  | .similar => r.similarElsewhere
  | .permission => r.consent
  | .request => r.reductionRequested
  | .hard => r.lossHardToDetermine
def need : Gate → Bool
  | .permission => false
  | _ => true
def entry (r : Stream189) :=
  route189 r = .mayConsiderBenefit ∨ route189 r = .benefitEvidenceNeeded
def ready (r : Stream189) := r.activeExclusive = some true ∧ r.similarElsewhere = some true ∧
  r.consent = some false ∧ r.reductionRequested = some true ∧ r.lossHardToDetermine = some true
theorem structureOfRoute (r : Stream189) :
    (entry r ↔ ready r) ∧
    (route189 r = .mayConsiderBenefit ↔ ready r ∧ r.benefitEstablished = some true) := by
  unfold entry route189 ready
  split <;> simp_all
  all_goals split <;> simp_all
  exact Classical.em _

theorem certainEntry (r : Stream189) :
    entry r ↔ ∀ x, agrees (obs r) x → allOf need x := by
  rw [(structureOfRoute r).1,forced]
  constructor
  · rintro ⟨a,b,c,d,e⟩ i
    cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
  · exact fun h => ⟨h .clause,h .similar,h .permission,h .request,h .hard⟩

theorem possibleEntry (r : Stream189) :
    (∃ x, agrees (obs r) x ∧ allOf need x) ↔
      r.activeExclusive ≠ some false ∧ r.similarElsewhere ≠ some false ∧
      r.consent ≠ some true ∧ r.reductionRequested ≠ some false ∧ r.lossHardToDetermine ≠ some false := by
  rw [possible]
  constructor
  · exact fun h => ⟨h .clause,h .similar,h .permission,h .request,h .hard⟩
  · rintro ⟨a,b,c,d,e⟩ i
    cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e

def unsure (q : Option Bool) : Stream189 := ⟨some true,some true,none,q,some true,none⟩
def incomplete : Stream189 := ⟨some true,some true,some false,some true,some true,none⟩
theorem splitMissing :
    route189 (unsure (some true)) = .missing ∧ route189 (unsure (some false)) = .missing ∧
    (∃ x, agrees (obs (unsure (some true))) x ∧ allOf need x) ∧
    ¬ (∃ x, agrees (obs (unsure (some false))) x ∧ allOf need x) := by
  rw [possibleEntry, possibleEntry]
  decide

theorem statusLoss :
    (∀ x, agrees (obs incomplete) x → allOf need x) ∧
    route189 incomplete = .benefitEvidenceNeeded ∧
    route189 incomplete ≠ .mayConsiderBenefit := by
  rw [←certainEntry]
  exact ⟨Or.inr rfl,rfl,by decide⟩
end Stream41

namespace Contract41
open CnLaw.Semantics.LiquidatedDamagesAdjustment
theorem cut (a l : Nat) :
    isExcessiveLd a l = true ↔ a > l ∧ 100 * (a-l) > 30 * l := by
  simp only [isExcessiveLd,decide_eq_true_eq]
  omega

theorem edge (l : Nat) :
    isExcessiveLd (13*l) (10*l) = false ∧ isExcessiveLd (13*l+1) (10*l) = true := by
  simp only [isExcessiveLd,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem denial (i : LdAdjustmentInput) :
    ordinarilyDenyReduction i = true ↔ i.maliciousBreach = true ∧ i.request = .decrease := by
  simp [ordinarilyDenyReduction,and_comm]

theorem wrongEdge :
    (∀ a l, isExcessiveLd a l = true → 13*l ≤ 10*a) ∧
    (13*100 ≤ 10*130 ∧ isExcessiveLd 130 100 = false) ∧
    (isExcessiveLd 131 100 = true ∧ ¬14*100 < 10*131) := by
  refine ⟨?_,by decide⟩
  intro a l h
  simp [isExcessiveLd] at h
  omega
end Contract41

#print axioms Partial41.consistent
#print axioms Partial41.possible
#print axioms Partial41.forced
#print axioms Stream41.structureOfRoute
#print axioms Stream41.certainEntry
#print axioms Stream41.possibleEntry
#print axioms Stream41.splitMissing
#print axioms Stream41.statusLoss
#print axioms Contract41.cut
#print axioms Contract41.edge
#print axioms Contract41.denial
#print axioms Contract41.wrongEdge
