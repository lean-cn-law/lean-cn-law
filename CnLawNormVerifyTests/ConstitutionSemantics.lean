import CnLawNormVerifyTests.Pilot
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionSemantics

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution

private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : Provision := ⟨"cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

-- Art. 57 is a definition; Art. 58 has one jointly worded actor field.
private def decodeLegislature (article : Nat) : List Norm → Option (OrgId × OrgId)
  | [r] => do
    -- Reviewed mappings for these exact source fields; no general name splitting.
    match article with
    | 57 =>
      guard (r.kind == .definition && r.who == "中华人民共和国全国人民代表大会" &&
        r.what == "是最高国家权力机关；它的常设机关是全国人民代表大会常务委员会")
      return (npcscOrgId, npcOrgId)
    | 58 =>
      guard (r.kind == .power && r.who == "全国人民代表大会和全国人民代表大会常务委员会" &&
        r.what == "行使国家立法权")
      return (npcOrgId, npcscOrgId)
    | _ => none
  | _ => none

private def legislatureSource (article : Nat) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, "1"⟩ constitution

private def legislatureEvidence (article : Nat) :=
  (legislatureSource article).decode (decodeLegislature article)

example : (legislatureSource 57).agreesWith (decodeLegislature 57)
    (npcOrgId, npcscOrgId) = some false ∧
    (legislatureSource 58).agreesWith (decodeLegislature 58)
    (npcOrgId, npcscOrgId) = some true := by
  simp only [legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

private theorem legislatureEvidence_at :
    legislatureEvidence 57 = some (npcscOrgId, npcOrgId) ∧
    legislatureEvidence 58 = some (npcOrgId, npcscOrgId) := by
  simp only [legislatureEvidence, legislatureSource, lookup, constitution, CnLawNational.N.Constitution.S001.items,
    List.filter_append]
  exact ⟨rfl, rfl⟩

-- Relate the decoded Norm directly to the public model. Article 57 has directed
-- roles; Article 58 specifies both holders without distinguishing their order.
example : (∀ s p, legislatureEvidence 57 = some (s, p) ↔ isStandingOrganOf s p) ∧
    (∀ actor, (legislatureEvidence 58).any (fun (a, b) => actor == a || actor == b) = true ↔
      exercisesStateLegislativePower actor) := by
  rw [legislatureEvidence_at.1, legislatureEvidence_at.2]
  change (∀ s p, some (npcscOrgId, npcOrgId) = some (s, p) ↔ _) ∧
    (∀ actor, (actor == npcOrgId || actor == npcscOrgId) = true ↔ _)
  constructor
  · intro s p
    simp only [Option.some.injEq, Prod.mk.injEq, isStandingOrganOf, highestOrganOfStatePower, orgIdOfBody]
    exact and_congr eq_comm eq_comm
  · intro actor
    simp [stateLegislativePower_iff]

private def constitutionPower := itemPower 67 (StandingCommitteeFunction.interpretConstitution.item - 1)
private def statutePower := itemPower 67 (StandingCommitteeFunction.interpretStatute.item - 1)
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Exact date-specific organization record for a reviewed candidate; an unrecognized name
-- requires review. The source alone supplies neither the legal grant nor the case facts.
private def actorEvidence (power : Option (String × String × String)) (candidate : OrgId)
    (day : Nat) : FactStatus :=
  match power, resolveOrgAt empiricalOrgs candidate day with
  | some (who, _, _), .active record =>
    match empiricalOrgs.filter (fun r => r.name == who && r.activeOn day) with
    | [identified] => FactStatus.ofBool (identified.org == record.org)
    | _ => .undetermined
  | _, _ => .undetermined

example : actorEvidence (some ("未核实的机关名称", "", "")) npcscOrgId 20180311 = .undetermined := by
  decide

private def compareArt67 (power : Option (String × String × String)) (actor : OrgId)
    (f : StandingCommitteeFunction) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == match f with
      | .interpretStatute => "解释法律"
      | .interpretConstitution | .superviseImplementation => "解释宪法，监督宪法的实施")
    | none => .undetermined
  letI : Decidable (holdsArt67Function actor f) := by unfold holdsArt67Function; infer_instance
  (actorEvidence power actor 20180311).and
    ((FactStatus.ofBool (decide (holdsArt67Function actor f))).and scope)

example : compareArt67 statutePower npcscOrgId .interpretStatute = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretConstitution = .established ∧
    compareArt67 constitutionPower npcscOrgId .superviseImplementation = .established ∧
    compareArt67 constitutionPower npcscOrgId .interpretStatute = .negated ∧
    compareArt67 statutePower stateCouncilOrgId .interpretStatute = .negated ∧
    compareArt67 none npcscOrgId .interpretStatute = .undetermined := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

example : holdsArt67Function npcscOrgId .interpretStatute ∧
    ¬ holdsArt67Function stateCouncilOrgId .interpretStatute := by
  simp only [holdsArt67Function_iff]
  decide

private def caseResult (inZone : FactStatus) (matter := "bookkeeping_agency_approval") : CaseApplicability :=
  evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, matter, inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501

private def compareArt89 (power : Option (String × String × String))
    (evidence : Option FactStatus) : FactStatus :=
  let scope := match power with
    | some (_, what, _) => FactStatus.ofBool (what == "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权")
    | none => .undetermined
  (actorEvidence power stateCouncilOrgId 20220501).and (scope.and (art89OtherPower evidence))

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established))) =
    .established := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .undetermined))) =
    .undetermined := by
  rw [identifiedPowers.2.2]
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.2.2.1]
  rfl

example : compareArt89 additionalPower none = .undetermined ∧
    compareArt89 additionalPower (some (art89AdjustmentEvidence (caseResult .established "other"))) =
      .undetermined ∧
    compareArt89 statutePower (some .established) = .negated := by
  rw [identifiedPowers.2.2, identifiedPowers.2.1]
  decide

-- Item (17) also identifies the State Council, but concerns a different power.
example : compareArt89 (itemPower 89 16) (some .established) = .negated := by
  simp only [itemPower, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

end NormSemanticsPilot.ConstitutionSemantics
