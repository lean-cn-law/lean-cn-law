import Linglib.Semantics.Quantifier.Basic
import Linglib.Semantics.Modality.ForceFlavor

/- AI: Optional study for 宪法第一条第二款第三句.
   The law's binding, validity, and adopted reading are external inputs.
   This represents a proposed reading and supplies no legal determination. -/
namespace LinglibPilot.Modality
open Set Filter

/-- AI: Distinguish the two nominal sorts before supplying a quantifier restrictor. -/
inductive Actor where
  | person (hasChineseNationality : Bool)
  | organization (registeredInChina : Bool)
  deriving DecidableEq

def actorScope (restrictPerson restrictOrganization : Bool) : Set Actor :=
  {actor | match actor with
  | .person citizen => restrictPerson = false ∨ citizen = true
  | .organization registered => restrictOrganization = false ∨ registered = true}

/-- AI: Classification of 禁止. Prohibition's prejacent is the NEGATION of the action. -/
def prohibition : ForceFlavor := (.necessity, .deontic)

def obligatoryNonDestruction {World Actor System : Type}
    (legalAlternatives : World → Set World) (destroys : Actor → System → World → Prop)
    (targets : Set System) (actor : Actor) : Set World :=
  let base := fun w => Filter.principal (legalAlternatives w)
  ModalForce.claim base base {v | ¬ ∃ s ∈ targets, destroys actor s v} prohibition.force

/-- AI: Individual quantification (任何) is outside necessity over compliant worlds (禁止). -/
def clause {World Actor System : Type}
    (eligible : Set Actor) (targets : Set System)
    (legalAlternatives : World → Set World) (destroys : Actor → System → World → Prop)
    (actual : World) : Prop :=
  Quantifier.Det.every eligible
    {actor | actual ∈ obligatoryNonDestruction legalAlternatives destroys targets actor}

theorem clause_iff {World Actor System : Type}
    (eligible : Set Actor) (targets : Set System)
    (legalAlternatives : World → Set World) (destroys : Actor → System → World → Prop)
    (actual : World) :
    clause eligible targets legalAlternatives destroys actual ↔
    ∀ (actor : Actor), actor ∈ eligible → ∀ v ∈ legalAlternatives actual,
      ¬ ∃ s ∈ targets, destroys actor s v := by
  constructor
  · intro h actor ha
    exact h ha
  · intro h actor ha
    exact h actor ha

/-- AI: Toy worlds: destruction actually occurs, but not in any compliant alternative. -/
def strictAlternatives : Bool → Set Bool := fun _ => {false}
def destroyInTrue : Actor → Unit → Bool → Prop := fun _ _ w => w = true

example : prohibition.flavor = .deontic := rfl
example : prohibition.force.quantificational = .universal := rfl
example : Actor.person false ∈ actorScope false true := Or.inl rfl
example : Actor.organization false ∈ actorScope true false := Or.inl rfl
example : Actor.person false ∉ actorScope true false := by simp [actorScope]
example : Actor.organization false ∉ actorScope false true := by simp [actorScope]

example : clause (actorScope false false) (Set.univ : Set Unit)
    strictAlternatives destroyInTrue true := by
  apply (clause_iff ..).mpr
  intro actor _ v hv hx
  obtain ⟨s, _, hs⟩ := hx
  have hv' : v = false := hv
  have hs' : v = true := hs
  cases hv'.symm.trans hs'

example : destroyInTrue (Actor.person true) () true := rfl

/-- AI: Changing the actor restrictor changes the sentence without changing modal force. -/
def outsideAction : Actor → Unit → Unit → Prop
  | .person citizen, _, _ => citizen = false
  | .organization registered, _, _ => registered = false

example : clause (actorScope true true) (Set.univ : Set Unit)
    (fun _ : Unit => Set.univ) outsideAction () := by
  apply (clause_iff ..).mpr
  intro actor ha v _ hx
  obtain ⟨s, _, hs⟩ := hx
  cases actor with
  | person citizen =>
    change true = false ∨ citizen = true at ha
    change citizen = false at hs
    exact ha.elim (by decide) (fun hp => by cases hs.symm.trans hp)
  | organization registered =>
    change true = false ∨ registered = true at ha
    change registered = false at hs
    exact ha.elim (by decide) (fun hp => by cases hs.symm.trans hp)

example : ¬ clause (actorScope false false) (Set.univ : Set Unit)
    (fun _ : Unit => Set.univ) outsideAction () := by
  intro h
  exact (clause_iff ..).mp h (.person false) (Or.inl rfl) () (by simp)
    ⟨(), by simp, rfl⟩

/-- AI: Target revision is independent of actor restriction and modal force. -/
def destroyOtherSystem : Unit → Bool → Unit → Prop := fun _ s _ => s = true

example : clause (Set.univ : Set Unit) ({false} : Set Bool)
    (fun _ : Unit => Set.univ) destroyOtherSystem () := by
  apply (clause_iff ..).mpr
  intro actor _ v _ hx
  obtain ⟨s, htarget, haction⟩ := hx
  change s = false at htarget
  change s = true at haction
  cases htarget.symm.trans haction

example : ¬ clause (Set.univ : Set Unit) (Set.univ : Set Bool)
    (fun _ : Unit => Set.univ) destroyOtherSystem () := by
  intro h
  exact (clause_iff ..).mp h () (by simp) () (by simp) ⟨true, by simp, rfl⟩

/-- AI: Empty alternatives yield vacuity; never treat missing alternatives as confirmed prohibition. -/
theorem emptyAlternativesVacuous {World Actor System : Type}
    (eligible : Set Actor) (targets : Set System)
    (destroys : Actor → System → World → Prop) (actual : World) :
    clause eligible targets (fun _ => ∅) destroys actual := by
  apply (clause_iff ..).mpr
  intro _ _ _ hv
  exact False.elim hv

end LinglibPilot.Modality
