import WorkPolicy
import Updates

/- Exact tests derived from the PREIMAGE of the cached target.
   Raw state equality is stronger than needed. -/
namespace Preimage
open TargetIndex
variable {W V K I F : Type}
def exactAt (D : W → Prop) (key : W → K) (v : W → V) (old : V) :=
  ∃ accepts : K → Prop, ∀ w, D w → (accepts (key w) ↔ v w = old)

theorem at_iff (D : W → Prop) (key : W → K) (v : W → V) (old : V) :
    exactAt D key v old ↔
      ∀ a b, D a → D b → key a = key b → (v a = old ↔ v b = old) := by
  constructor
  · rintro ⟨p,h⟩ a b u t e
    rw [← h a u,← h b t,e]
  · intro h
    refine ⟨fun k => ∃ a, D a ∧ key a = k ∧ v a = old,fun b hb => ⟨?_,?_⟩⟩
    · rintro ⟨a,ha,e,g⟩
      exact (h a b ha hb e).mp g
    · exact fun g => ⟨b,hb,rfl,g⟩

theorem all_anchors (D : W → Prop) (key : W → K) (v : W → V) :
    (∀ y, exactAt D key v y) ↔
    ∀ a b, D a → D b → key a = key b → v a = v b := by
  constructor
  · intro h a b da db e
    exact ((at_iff _ _ _ _).mp (h (v b)) a b da db e).mpr rfl
  · intro h y
    exact (at_iff _ _ _ _).mpr fun a b u t e => by rw [h a b u t e]

-- Route through the common safety theorem. Mask construction requires the
-- old anchor, independent key and predicate, never the runtime fresh value.
def build (D : W → Prop) (ban : W → Frontier.Mask F)
    (key : W → K) (accepts : I → K → Prop) : Index I F :=
  ⟨material D ban (fun _ => True),fun i => material D ban (fun w => ¬ accepts i (key w))⟩

theorem link (t : Safe46.Ticket W I V) (D : W → Prop) (ban : W → Frontier.Mask F)
    (key : W → K) (accepts : I → K → Prop)
    (h : ∀ i w, D w → (accepts i (key w) ↔ t.fresh w i = t.old i)) :
    Faithful t D ban (build D ban key accepts) := by
  have keep : ∀ a : Frontier.Family F, Frontier.Below a a :=
    fun _ m l => ⟨m,l,fun _ x => x⟩
  refine ⟨⟨keep _,?_⟩,keep _,?_⟩
  · rintro i m ⟨w,d,n,e⟩
    exact ⟨m,⟨w,d,fun x => n ((h i w d).mp x).symm,e⟩,fun _ x => x⟩
  · rintro i m ⟨w,d,n,e⟩
    exact ⟨m,⟨w,d,fun x => n ((h i w d).mpr x.symm),e⟩,fun _ x => x⟩

open CnLaw.Semantics.AdministrativePenaltyCapacity
def diminished : State → Bool
  | .covered a b => decide (a = .impaired ∨ b = .impaired)
  | _ => false
def lucid : State → Bool | .lucidInterval => true | _ => false
def undecided : State → Bool
  | .outsideArt31 | .covered .intact .intact => true
  | _ => false

def penalty (old : Effect) (y : Nat) (s : State) : Bool :=
  match old with
  | .noPenalty => decide (y < 14) || ManyValues.absent s
  | .mustLessen => decide (14 ≤ y ∧ y < 18) && !ManyValues.absent s
  | .mayLessen => decide (18 ≤ y) && !ManyValues.absent s && diminished s
  | .mustPenalize => decide (18 ≤ y) && lucid s
  | .noRule => decide (18 ≤ y) && undecided s

theorem penalty_exact (old : Effect) (y : Nat) (s : State) :
    penalty old y s = true ↔ assess y s = old := by
  have negative : ManyValues.absent s = false ↔ ¬ incapable s := by
    rw [← ManyValues.absent_ok]; simp
  cases old with
  | noPenalty => simp [penalty,noPenalty_iff,ManyValues.absent_ok]
  | mustLessen => simp [penalty,mustLessen_iff,negative,and_assoc]
  | mayLessen =>
    rw [mayLessen_iff]
    cases s <;> simp [penalty,diminished,← ManyValues.absent_ok,and_assoc]
  | mustPenalize => cases s <;> simp [penalty,lucid,mustPenalize_iff]
  | noRule =>
    rw [noRule_iff]
    cases s with
    | covered r c => cases r <;> cases c <;> simp [penalty,undecided]
    | _ => simp [penalty,undecided]

open CnLaw.Semantics.ThirdPartyWorkInjury

-- Even with a new amount, this checks a purported old pair by the balance
-- equation. Missing or excessive payments cannot turn into a zero payment.
def paid (old : PaymentRefusalReview) (f : WorkPolicy.File) : Bool :=
  let on := WorkPolicy.enabled f
  let filed := decide (f.suit = some true)
  match old with
  | .outsideParagraph => !on
  | .needsSuitEvidence => on && decide (f.suit = none)
  | .contradictedSuitGround => on && decide (f.suit = some false)
  | .rejectsSuitGround => on && filed && decide (f.item = .nonmedical)
  | .needsPaymentEvidence => on && filed && match f.item with
    | .nonmedical => false
    | .medical _ none => true
    | .medical bill (some p) => decide (bill < p)
  | .medical p rest => on && filed && decide (f.item = .medical (p + rest) (some p))

theorem paid_exact (old : PaymentRefusalReview) (f : WorkPolicy.File) :
    paid old f = true ↔ WorkPolicy.answer f = old := by
  rcases f with ⟨c,g,s,h,i⟩
  by_cases e : (c && g) = true
  · have u := (Bool.and_eq_true _ _).mp e
    have hc := u.1
    have hg := u.2
    subst c; subst g
    cases s with
    | none => cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal]
    | some b =>
      cases b
      · cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal]
      · cases i with
        | nonmedical =>
          cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal]
        | medical x p =>
          cases p with
          | none => cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal]
          | some z =>
            by_cases k : z ≤ x
            · cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal,k] <;> omega
            · cases old <;> simp [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal,k] <;> omega
  · have d : (c && g) = false := by simpa using e
    cases old <;> simp only [paid,WorkPolicy.enabled,WorkPolicy.answer,reviewPaymentRefusal,d] <;> simp

theorem end_to_end (old : PaymentRefusalReview) (D : WorkPolicy.File → Prop)
    (ban : WorkPolicy.File → Frontier.Mask F) (licensed : Prop) (s : Frontier.Mask F) :
    let t : Safe46.Ticket WorkPolicy.File Unit PaymentRefusalReview :=
      ⟨fun _ => old,fun f _ => WorkPolicy.answer f,fun _ => licensed⟩
    let b := build D ban id (fun (_ : Unit) f => paid old f = true)
    Safe46.Correct t (Fibre D ban s) (fun i => ¬ Skip b t.valid s i) ∧
      ∀ q, Safe46.Correct t (Fibre D ban s) q → ∀ i, (¬ Skip b t.valid s i) → q i := by
  intro t b
  apply TargetIndex.least
  exact link t D ban id (fun (_ : Unit) f => paid old f = true)
    (fun _ f _ => paid_exact old f)

end Preimage
