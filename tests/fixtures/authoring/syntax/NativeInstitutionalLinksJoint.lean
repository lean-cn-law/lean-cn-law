import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«124-SupervisoryOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«125-SupervisoryLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«126-SupervisoryAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«129-CourtEstablishmentTenure»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«132-CourtSupervision»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«133-CourtAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«135-ProcuratorateEstablishmentTenure»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«137-ProcuratorateLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«138-ProcuratorateAccountability»

namespace CheckInstitutionalLink
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution

private def articles := [GeneralPrinciple.article1,GeneralPrinciple.article2,GeneralPrinciple.article3,
  RuleOfLaw.article5,CongressStatus.article57,CongressTerm.article60,StateInstitution.article62,
  StandingCommitteeAccountability.article69,StateCouncilTerm.article87,
  SupervisoryIdentity.article123,SupervisoryOrganization.article124,SupervisoryLeadership.article125,
  SupervisoryAccountability.article126,CourtEstablishmentTenure.article129,CourtSupervision.article132,
  CourtAccountability.article133,ProcuratorateEstablishmentTenure.article135,
  ProcuratorateLeadership.article137,ProcuratorateAccountability.article138]

private def system : ObjectId := ⟨"cn.classification.state-organ"⟩
private def category (id : String) : ObjectRef := .category system ⟨id⟩
private def superior : ObjectId := ⟨"cn.relation.superiorLevel"⟩
private def immediate : ObjectId := ⟨"cn.relation.immediateSuperiorLevel"⟩
private def creatorRelation : ObjectId := ⟨"cn.constitution.art3.formedByCongress"⟩
private def responsible : ObjectId := ⟨"cn.constitution.art69.responsibility"⟩

private structure Party where
  object : ObjectId
  sourceClass : ObjectRef
  classification : Option Bool := some true

private structure Claim where
  relation : ObjectId
  roles : List (ObjectId × ObjectId)
  status : Bool

-- All facts below are synthetic actual-case witnesses, not facts asserted
-- by the constitution itself. The source being modeled is real.
private def evidence (source : LawSource.SourceText) (day : Nat)
    (parties : List Party) (claims : List Claim) : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
  let reading : LegalModel.ConceptReading :=
    {source,methods := [.literal],conclusion := "synthetic relation observation",scopeNote := "test only"}
  let basis := LegalModel.PropertyBasis.recorded reading.source
  let period : LegalModel.PropertyPeriod Nat := ⟨fun t => t == day⟩
  let life := parties.map (fun p => CnLaw.Objects.RelationClaims.existenceRecord p.object p.object period basis true)
  let classes := parties.filterMap fun p => do
    let .category sys kind := p.sourceClass | none
    let answer ← p.classification
    return CnLaw.Objects.RelationClaims.classificationRecord p.object sys p.object kind period basis answer
  let rows := claims.zipIdx.map fun (claim,i) =>
    let id : ObjectId := ⟨s!"fixture.relation.{i}"⟩
    (⟨fun name => claim.roles.lookup name,
      ⟨id,[],[⟨id,claim.relation,claim.status,period,basis⟩]⟩⟩ :
      CnLaw.Objects.RelationClaims.DatedClaim Nat LawSource.SourceText)
  let definitions : List (CnLaw.LegalModel.TemporalObject Nat ObjectId ObjectId Bool LawSource.SourceText) := (CnLaw.Objects.RelationClaims.classificationKey :: claims.map (·.relation)).eraseDups.map
    (fun id => ⟨id,[reading],[]⟩)
  ⟨day,definitions,life ++ classes ++ rows,fun _ _ => true⟩

private def relationPair (id : ObjectId) (firstRole secondRole : String) (first second : ObjectId)
    (answer : Bool := true) : Claim :=
  ⟨id,[(⟨firstRole⟩,first),(⟨secondRole⟩,second)],answer⟩

private def workCheck (article : Article Edition Label Bindings) (owner nationalName higherName : Lean.Name)
    (edition : Edition) (principal action work : ObjectId) (targets : List ObjectRef)
    (institutionClass : ObjectRef) (military : Option ObjectRef := none) : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor articles).toOption
  let selected ← (db.atEdition (article.key owner) edition).toOption
  let window ← articlePreparedWindows.windowForReference? selected.ref
  let day := window.begins
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,day⟩
  let n ← (query selected nationalName).toOption
  let h ← (query selected higherName).toOption
  let nf ← (n.cursor.predicateContentFor none).toOption
  let hf ← (h.cursor.predicateContentFor none).toOption
  let national ← nf.institutionalLink.toOption
  let hierarchy ← hf.institutionalLink.toOption
  let [actor] := national.actors | none
  guard (actor.head.identity == .object principal && national.targets.map (·.head.identity) == targets &&
    national.matter.map (·.identity) == some work && hierarchy.matter.map (·.identity) == some work)
  let actualTarget : ObjectId := ⟨"fixture.target"⟩
  let actualUpper : ObjectId := ⟨"fixture.upper"⟩
  let actualLower : ObjectId := ⟨"fixture.lower"⟩
  let source := selected.record.site.source
  for target in national.targets do
    let request : InstitutionalLinkCase Nat := ⟨event,actor.head.occurrence,target.head.occurrence,
      principal,actualTarget,some work⟩
    let parties : List Party := [⟨principal,actor.head.identity,some true⟩,
      ⟨actualTarget,target.head.identity,some true⟩]
    let ask := fun data => national.evaluate request articlePreparedWindows data
    let observed ← (ask (evidence source day parties [])).toOption
    guard (observed.action == action && observed.matter == some work &&
      observed.applicability == .established && observed.performance == .undetermined)
    let actionCase : CnLaw.Syntax.RelationClaims.ActionCase :=
      ⟨event.event,principal,action,work,[(⟨"role.target"⟩,actualTarget)]⟩
    let roles ← actionCase.roles?
    let performed := evidence source day parties [⟨action,roles,true⟩]
    let done ← (ask performed).toOption
    let wrongEvent ← (national.evaluate {request with event := {event with event := ⟨"fixture.otherCase"⟩}}
      articlePreparedWindows performed).toOption
    guard (done.performance == .established && wrongEvent.applicability == .established &&
      wrongEvent.performance == .undetermined &&
      (national.evaluate {request with matter := some ⟨"fixture.otherWork"⟩} articlePreparedWindows performed).toOption.isNone)
    if let some kind := military then
      -- Military classification alone is not evidence of the selected
      -- special category; no name-based membership inference.
      let onlyMilitary := evidence source day [⟨principal,actor.head.identity,some true⟩,
        ⟨actualTarget,kind,some true⟩] []
      let missing ← (ask onlyMilitary).toOption
      guard (missing.applicability == .undetermined)
  let [upper] := hierarchy.actors | none
  let [lower] := hierarchy.targets | none
  guard (upper.head.identity == institutionClass && lower.head.identity == institutionClass)
  let request : InstitutionalLinkCase Nat := ⟨event,upper.head.occurrence,lower.head.occurrence,
    actualUpper,actualLower,some work⟩
  let parties : List Party := [⟨actualUpper,institutionClass,some true⟩,⟨actualLower,institutionClass,some true⟩]
  let ask := fun claims => (hierarchy.evaluate request articlePreparedWindows (evidence source day parties claims)).toOption
  let relation := fun answer => relationPair superior "role.superior" "role.subordinate" actualUpper actualLower answer
  guard ((ask [relation true]).any (fun r => r.applicability == .established && r.action == action) &&
    (ask [relation false]).any (fun r => r.applicability == .negated) &&
    (ask []).any (fun r => r.applicability == .undetermined) &&
    (ask [relationPair superior "role.superior" "role.subordinate" actualLower actualUpper]).any
      (fun r => r.applicability == .undetermined) &&
    (ask [relation true,relation false]).any (fun r => r.applicability == .undetermined))
  let missingClass := evidence source day [⟨actualUpper,institutionClass,some true⟩,
    ⟨actualLower,institutionClass,none⟩] [relation true]
  let missing ← (hierarchy.evaluate request articlePreparedWindows missingClass).toOption
  guard (missing.relationship == .established && missing.applicability == .undetermined &&
    (hierarchy.evaluate request articlePreparedWindows {missingClass with instant := day+1}).toOption.isNone)
  return true

private def accountabilityCheck (article : Article Edition Label Bindings) (nationalOwner localOwner nationalName localName : Lean.Name)
    (edition : Edition) (principal : ObjectId) (localClass : ObjectRef)
    (upperClass : Option ObjectRef) (hierarchyId : Option ObjectId) : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor articles).toOption
  let ns ← (db.atEdition (article.key nationalOwner) edition).toOption
  let ls ← (db.atEdition (article.key localOwner) edition).toOption
  let window ← articlePreparedWindows.windowForReference? ns.ref
  let day := window.begins
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.accountability"⟩,day⟩
  let nv ← (query ns nationalName).toOption
  let lv ← (query ls localName).toOption
  let nf ← (nv.cursor.predicateContentFor none).toOption
  let lf ← (lv.cursor.predicateContentFor none).toOption
  let national ← nf.institutionalLink.toOption
  let localLink ← lf.institutionalLink.toOption
  let [nationalActor] := national.actors | none
  let [localActor] := localLink.actors | none
  guard (nationalActor.head.identity == .object principal && localActor.head.identity == localClass &&
    national.targets.map (·.head.identity) == [.object ⟨"cn-npc"⟩,.object ⟨"cn-npcsc"⟩] &&
    national.matter.isNone && localLink.matter.isNone)
  for target in national.targets do
    let .object actual := target.head.identity | none
    let request : InstitutionalLinkCase Nat := ⟨event,nationalActor.head.occurrence,target.head.occurrence,
      principal,actual,none⟩
    let data := evidence ns.record.site.source day [⟨principal,.object principal,some true⟩,
      ⟨actual,target.head.identity,some true⟩] []
    let report ← (national.evaluate request articlePreparedWindows data).toOption
    guard (report.action == responsible && report.applicability == .established &&
      report.performance == .undetermined)
  let creatorClass := category "cn.constitution.statePowerOrgan"
  let [creator] := localLink.targets.filter (·.head.identity == creatorClass) | none
  let localObject : ObjectId := ⟨"fixture.localInstitution"⟩
  let actualCreator : ObjectId := ⟨"fixture.creator"⟩
  let actualUpper : ObjectId := ⟨"fixture.upper"⟩
  let baseParties : List Party := [⟨localObject,localClass,some true⟩,⟨actualCreator,creatorClass,some true⟩]
  let parties := baseParties ++ (upperClass.map (fun ref => (⟨actualUpper,ref,some true⟩ : Party))).toList
  let creatorRequest : InstitutionalLinkCase Nat := ⟨event,localActor.head.occurrence,creator.head.occurrence,
    localObject,actualCreator,none⟩
  let created := fun answer => relationPair creatorRelation "role.created" "role.creator" localObject actualCreator answer
  let ask := fun request claims => (localLink.evaluate request articlePreparedWindows
    (evidence ls.record.site.source day parties claims)).toOption
  guard ((ask creatorRequest [created true]).any (fun report => report.applicability == .established) &&
    (ask creatorRequest [created false]).any (fun report => report.applicability == .negated) &&
    (ask creatorRequest []).any (fun report => report.applicability == .undetermined))
  match upperClass,hierarchyId with
  | none,none =>
    guard (localLink.targets.length == 1 &&
      (ask {creatorRequest with target := actualUpper} []).any (fun report => report.applicability == .undetermined))
  | some cls,some relation =>
    let [upper] := localLink.targets.filter (·.head.identity == cls) | none
    guard (localLink.targets.length == 2)
    let upperRequest : InstitutionalLinkCase Nat := ⟨event,localActor.head.occurrence,upper.head.occurrence,
      localObject,actualUpper,none⟩
    let upperFact := fun answer => relationPair relation "role.subordinate" "role.superior" localObject actualUpper answer
    -- Independent targets: old universal three-valued semantics for creator
    -- and upper relation, no upper liability of a court by analogy.
    for a in [FactStatus.established,.negated,.undetermined] do
      for b in [FactStatus.established,.negated,.undetermined] do
        let facts := (if a == .undetermined then [] else [created (a == .established)]) ++
          (if b == .undetermined then [] else [upperFact (b == .established)])
        guard ((ask creatorRequest facts).any (fun report => report.applicability == a) &&
          (ask upperRequest facts).any (fun report => report.applicability == b))
    if relation == immediate then
      guard ((ask upperRequest [relationPair superior "role.subordinate" "role.superior" localObject actualUpper]).any
        (fun report => report.applicability == .undetermined))
  | _,_ => none
  return true

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  workCheck CourtSupervision.article132 `courtWorkRelation `courtWorkRelation.nationalAction
    `courtWorkRelation.hierarchicalAction e ⟨"cn-spc"⟩ ⟨"cn.action.supervise"⟩ ⟨"cn.constitution.trialWork"⟩
    [category "prc.local_people_court",category "prc.special_people_court"]
    (category "prc.people_court") (some (category "prc.military_court")) == some true &&
  workCheck ProcuratorateLeadership.article137 `procuratorateWorkRelation `procuratorateWorkRelation.nationalAction
    `procuratorateWorkRelation.hierarchicalAction e ⟨"cn-spp"⟩ ⟨"cn.action.lead"⟩ ⟨"cn.constitution.procuratorialWork"⟩
    [category "prc.local_people_procuratorate",category "prc.special_people_procuratorate"]
    (category "prc.people_procuratorate") (some (category "prc.military_procuratorate")) == some true &&
  accountabilityCheck CourtAccountability.article133 `courtNationalAccountability `courtLocalAccountability
    `courtNationalAccountability.answer `courtLocalAccountability.answer e ⟨"cn-spc"⟩
    (category "prc.local_people_court") none none == some true &&
  accountabilityCheck ProcuratorateAccountability.article138 `procuratorateNationalAccountability `procuratorateLocalAccountability
    `procuratorateNationalAccountability.answer `procuratorateLocalAccountability.answer e ⟨"cn-spp"⟩
    (category "prc.local_people_procuratorate") (some (category "prc.people_procuratorate")) (some superior) == some true

#guard workCheck SupervisoryLeadership.article125 `leadership `leadership.lead `leadership.leadUpper
  .amended2018 ⟨"cn-nsc"⟩ ⟨"cn.action.lead"⟩ ⟨"cn.constitution.supervisoryWork"⟩
  [category "prc.local_supervision_commission"] (category "prc.supervision_organ") == some true
#guard accountabilityCheck SupervisoryAccountability.article126 `nationalAccountability `localAccountability
  `nationalAccountability.responsibility `localAccountability.responsibility .amended2018 ⟨"cn-nsc"⟩
  (category "prc.local_supervision_commission") (some (category "prc.supervision_organ")) (some immediate) == some true

end CheckInstitutionalLink
