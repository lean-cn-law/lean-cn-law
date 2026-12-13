import CnLawNormVerifyTests.Pilot
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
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

-- The National People's Congress is the institution receiving the deputies.
-- Its Standing Committee distributes seats. The qualification for the floor
-- remains an external fact. Read the two sentences together.
open CnLaw.Semantics.OrganizationAuthority in
private def scopedFloor (edition : String) (target : Option OrgId)
    (edit : List Norm → List Norm) : Option Bool := do
  let recipient ← target
  let organ ← representation.decode fun rs => do
    let [r] := rs.filter (fun r => r.kind == .definition) | none
    guard (r.who == "全国人民代表大会" && r.what == "由省、自治区、直辖市、特别行政区和军队选出的代表组成")
    return npcOrgId
  let rules ← (lookup ⟨electoral.law, edition, ⟨18,0⟩, "1"⟩ electoral).decode (some ∘ edit)
  let [allocation] := rules.filter (fun r => r.kind == .duty) | none
  guard (rules.length == 2 && allocation.scope == "全国少数民族" &&
    allocation.who == "全国人民代表大会常务委员会" && allocation.exc.isEmpty &&
    allocation.cond.isEmpty && allocation.refs.isEmpty && allocation.when.isEmpty && allocation.amt.isEmpty &&
    allocation.what == "参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出全国少数民族应选全国人民代表大会代表" &&
    allocation.quote == "全国少数民族应选全国人民代表大会代表，由全国人民代表大会常务委员会参照各少数民族的人口数和分布等情况，分配给各省、自治区、直辖市的人民代表大会选出。")
  let bound ← minimum rules
  guard (bound == 1)
  return organ == recipient

open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) List.reverse == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcscOrgId) id == some false
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor "" (some npcOrgId) id == none
#guard scopedFloor electoral.edition none id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard scopedFloor electoral.edition (some npcOrgId) (List.filter (fun r => r.kind != .duty)) == none

-- Art. 59(2) supplies a second actor anchor. Presiding over elections
-- and allocating seats are different functions of the same committee.
private def presiding := lookup ⟨constitution.law, constitution.edition, ⟨59,0⟩, "2"⟩ constitution

private def sameCommittee (edit : Norm → Norm) : Option Bool := do
  let [chair] ← presiding.decode some | none
  guard (chair.kind == .procedure && chair.what == "主持全国人民代表大会代表的选举" &&
    chair.quote == "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。")
  let rules ← (lookup ⟨electoral.law, electoral.edition, ⟨18,0⟩, "1"⟩ electoral).decode some
  let [alloc] := rules.filter (fun r => r.kind == .duty) | none
  let identify := fun name =>
    if name == "全国人民代表大会常务委员会" then some CnLaw.Semantics.OrganizationAuthority.npcscOrgId
    else if name == "全国人民代表大会" then some CnLaw.Semantics.OrganizationAuthority.npcOrgId
    else none
  let presidingActor ← identify chair.who
  let allocatingActor ← identify (edit alloc).who
  return presidingActor == Function.presideDeputyElection.holder && allocatingActor == presidingActor

#guard sameCommittee id == some true
#guard sameCommittee (fun r => {r with who := "全国人民代表大会"}) == some false
#guard sameCommittee (fun r => {r with who := ""}) == none

-- Combined projection, with the identical edited allocation record used by
-- both checks. Unreviewed duties and scope strings have no supported decoding.
open CnLaw.Semantics.OrganizationAuthority in
private def allocationRole (edition : String) (target : Option OrgId)
    (edit : Norm → Norm) : Option Bool := do
  let scopeMatches ← scopedFloor edition target (List.map (fun r => if r.kind == .duty then edit r else r))
  let sharedActor ← sameCommittee edit
  return scopeMatches && sharedActor

open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId) id == some true
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcOrgId)
  (fun r => {r with what := "全国人民代表大会常务委员会组成人员的名额", scope := "全国人民代表大会常务委员会"}) == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole "" (some npcOrgId) id == none
open CnLaw.Semantics.OrganizationAuthority in
#guard allocationRole electoral.edition (some npcscOrgId) id == some false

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
