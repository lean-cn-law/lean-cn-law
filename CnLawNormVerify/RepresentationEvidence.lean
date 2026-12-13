import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.Congress
import CnLawNational.N.Constitutional.S002
import CnLaw.Kernel.Interpretation

/-! Dated evidence audit. The 2018 Constitution and the Electoral Law as amended
on 2020-10-17 are examined together on 2020-10-18, its first effective day. -/
namespace NormSemanticsPilot.RepresentationEvidence
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.Congress
open CnLaw.Interpretation

private def electoral : Snapshot :=
  ⟨"cn_02_002", "2020-10-17", CnLawNational.N.Constitutional.S002.items⟩

private def representation := lookup ⟨constitution.law, constitution.edition, ⟨59,0⟩, "1"⟩ constitution
#guard representation.decode (fun rules => do
  let [r] := rules.filter (fun r => r.kind == .duty && r.who == "各少数民族") | none
  return (r.what, r.amt, r.quote)) =
    some ("应当有适当名额的代表", "", "各少数民族都应当有适当名额的代表。")

private def minimum (rules : List Norm) : Option Nat := do
  let [r] := rules.filter (fun r => r.who == "人口特少的民族") | none
  guard (r.kind == .right && r.what == "至少应有代表一人" && r.amt == "至少一人" &&
    r.quote == "人口特少的民族，至少应有代表一人。" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  return 1

private def floorOnReviewedDay (day : Nat) : Option Nat := do
  guard (day == 20201018)
  (lookup ⟨electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode minimum

-- This predicate evaluates only the applicable statutory floor. Qualification
-- as a very small population is externally established, as is the seat count.
private def meetsFloor (floor : Option Nat) (qualifies : FactStatus) (seats : Option Nat) : FactStatus :=
  match floor, qualifies, seats with
  | some n, .established, some k => FactStatus.ofBool (n ≤ k)
  | _, _, _ => .undetermined

#guard floorOnReviewedDay 20201018 = some 1
#guard meetsFloor (floorOnReviewedDay 20201017) .established (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .undetermined (some 1) = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established none = .undetermined
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 0) = .negated
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 1) = .established
#guard meetsFloor (floorOnReviewedDay 20201018) .established (some 2) = .established

-- Reverse audit of the actual public Art. 59 model. An established floor alone
-- supplies no all-things-considered assessment of appropriateness for every group.
example : ¬ minorityRepresentationSupported (fun _ : Unit => .undetermined) := by
  intro h
  cases h ()
example : minorityRepresentationSupported (fun _ : Unit => .established) := fun _ => rfl

-- Synthetic only: two expressly stipulated, equally admissible readings, with
-- distinct fixture source tags. Neither is asserted as an interpretation of Art. 59.
private def reading (tag : String) (threshold : Nat) : Candidate Nat :=
  { id := tag, provisionId := "fixture:threshold", methods := [.literal],
    basis := {kind := .doctrinalOpinion, sourceTitle := tag, effectiveDate := some 20200101,
              scopeNote := "synthetic only"}, status := .admissibleOpen,
    applies := fun _ => True, holds := fun seats => threshold ≤ seats }

private def loose := reading "synthetic-source-A" 1
private def strict := reading "synthetic-source-B" 2

private theorem diverge : loose.holds 1 ∧ ¬ strict.holds 1 := by
  simp [loose, strict, reading]
example (outcome : Prop) : ¬ ConclusionAt [loose, strict] 20201018 1 outcome := by
  intro h
  have a := h.2 loose (by simp) (by exact ⟨rfl, rfl, trivial⟩)
  have b := h.2 strict (by simp) (by exact ⟨rfl, rfl, trivial⟩)
  exact diverge.2 (b.mpr (a.mp diverge.1))

-- Separate synthetic statute, not authority for constitutional representation quotas.
open CnLaw.InterpretiveAuthority
private def instrument : InterpretiveAuthorization :=
  { basis := {kind := .legislativeInterpretation, sourceTitle := "synthetic statute instrument",
              documentNumber := "fixture-A", effectiveDate := some 20201018}
    issuer := .npcStanding, matter := .statuteMeaning
    procedure := {publishedAsOfficialGazette := true, formIsRecognized := true, documentNumber := "fixture-A", documentNumberIssuer := some .npcStanding, numberMatchesForm := true}
    publication := ⟨20201018, 20201018, 20201018, none⟩
    issuerVerified := .established, textVerified := .established, factsVerified := .established }

private def bindingChoices (proof : Option InterpretiveAuthorization) (day : Nat) : List String := Id.run do
  let some a := proof | return []
  let bound := {loose with basis := instrument.basis}
  return ([bound, strict].filter fun c =>
    (AuthorizedCandidate.mk a c).authorizedForConclusion day).map Candidate.id

#guard bindingChoices (some instrument) 20201018 = [loose.id]
#guard bindingChoices none 20201018 = []
#guard bindingChoices (some {instrument with issuerVerified := .undetermined}) 20201018 = []
#guard bindingChoices (some instrument) 20201017 = []

private def boundReading : AuthorizedCandidate Nat :=
  ⟨instrument, {loose with basis := instrument.basis}⟩
private def otherReading : AuthorizedCandidate Nat := ⟨instrument, strict⟩

-- The authorized-conclusion API also checks eligibility in this case.
example : AuthorizedConclusionAt [boundReading, otherReading] 20201018 1 True := by
  constructor
  · exact ⟨boundReading, by simp, rfl, ⟨rfl, rfl, trivial⟩⟩
  · intro ac hmem hbinding _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => diverge.1⟩
    · contradiction

end NormSemanticsPilot.RepresentationEvidence
