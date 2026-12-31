-- @audit-tag personal-freedom-runtime-diagnostic























































































































































































































import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Safeguard
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace Source37
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution PersonalFreedom Tests.Sources
private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def firstQuotation := "中华人民共和国公民的人身自由不受侵犯。"
private def secondQuotation :=
  "任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。"
private def thirdQuotation :=
  "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。"

private def source37 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article37]).toOption
  let sites ← HistoricalCorpus.indexed article37 e
  guard (sites.map (fun site => (site.source.provision.paragraph,site.source.quotation)) ==
    [("1", firstQuotation), ("2", secondQuotation), ("3", thirdQuotation)])
  let mut views := []
  for site in sites do
    let s ← (db.atEdition site.identity e).toOption
    let v ← Geometry.ofIndex s.record.tree.index
    guard (s.record.site == site && String.join v.tokens == site.source.quotation)
    views := views ++ [v]
    if site.source.provision.paragraph == "1" then
      let hit ← (query s `personalFreedomInviolable.infringement).toOption
      guard (v.tokens[7]? == some "侵犯" && hit.cursor.spelling == "侵犯" &&
        (← hit.cursor.objectId.toOption).key == "action.infringe.personal-freedom")
    if site.source.provision.paragraph == "2" then
      let root := (← (query s `arrestProtection).toOption).cursor
      let [_,_,verb,_] ← root.children | none
      let [clause,comma,main] ← verb.children | none
      guard (clause.node.row.grammar.link == some .conditional &&
        clause.node.row.group == some (.not .all) &&
        [clause,comma,main].map Cursor.spelling ==
          ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行", "，", "不受逮捕"])
      let [negation,via,route,_,execution] ← clause.children | none
      let [prosecutor,join,court] ← route.children | none
      let [procuratorate,choices] ← prosecutor.children | none
      let [approval,either,decision] ← choices.children | none
      let [tribunal,judgment] ← court.children | none
      let [_,_,executor] ← execution.children | none
      let [police,perform] ← executor.children | none
      guard (negation.spelling == "非" && via.spelling == "经" &&
        route.id == (← (query s `arrestProtection.authorizationRoutes).toOption).id &&
        choices.id == (← (query s `arrestProtection.procuratorateRoutes).toOption).id &&
        [join,either].all (fun i => i.spelling == "或者") &&
        [procuratorate,tribunal,police].all (fun n => n.node.row.grammar.dependency == some .nsubj))
      for (actor,act,subject,key) in
          [(procuratorate,approval,"人民检察院",`arrestProtection.procuratorateApproval),
           (procuratorate,decision,"人民检察院",`arrestProtection.procuratorateDecision),
           (tribunal,judgment,"人民法院",`arrestProtection.courtDecision),
           (police,perform,"公安机关",`arrestProtection.publicSecurityExecution)] do
        guard (actor.spelling == subject && act.id == (← (query s key).toOption).id)
    if site.source.provision.paragraph == "3" then
      let [reading] ← s.attachments.toOption | none
      guard (reading.key == `onlyDeprivation &&
        reading.groups.map (·.map Cursor.spelling) == [["以其他方法"]] &&
        reading.prior.map Cursor.spelling == ["剥夺或者限制"] && reading.target.spelling == "剥夺")
  let [a,b,c] := views | none
  return a.hasSpan "中华人民共和国公民" && a.hasSpan "人身自由" &&
    a.siblings "中华人民共和国公民的" "人身自由" &&
    a.siblings "中华人民共和国公民的人身自由" "不受侵犯" && a.siblings "人身" "自由" &&
    b.hasSpan "人民检察院批准或者决定" && b.hasSpan "人民法院决定" &&
    b.hasSpan "并由公安机关执行" && b.siblings "人民检察院批准或者决定" "人民法院决定" &&
    b.tokens.take 5 == ["任何","公民","，","非","经"] &&
    b.siblings "非" "经" && b.siblings "经" "人民检察院批准或者决定或者人民法院决定" &&
    b.siblings "非" "并由公安机关执行" &&
    b.siblings "人民检察院批准或者决定或者人民法院决定" "并由公安机关执行" &&
    b.siblings "任何公民" "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕" &&
    b.siblings "批准" "决定" &&
    c.siblings "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由" "禁止非法搜查公民的身体" &&
    c.siblings "非法拘禁" "以其他方法非法剥夺或者限制公民的人身自由" &&
    c.siblings "剥夺" "限制"

#guard (HistoricalCorpus.supportedEditions.filterMap fun e => (HistoricalCorpus.metadata e).map (·.1.key)) == editions
#guard HistoricalCorpus.supportedEditions.all fun e => source37 e == some true
end Source37

namespace Procedure37
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom PrivateProperty CitizenshipAndRights
private def procedureCases (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) e).toOption
  let root ← (query s `arrestProtection).toOption
  let p ← root.procedure.toOption
  let person : ObjectId := ⟨"example.person"⟩
  let rule := p.rule 1 person .established .established .established
  let demands := p.demands 1 person
  let keys := [`arrestProtection.procuratorateApproval,`arrestProtection.procuratorateDecision,
    `arrestProtection.courtDecision,`arrestProtection.publicSecurityExecution]
  guard (demands.map Prod.fst == keys && rule.effect == (NKind.prohibition,⟨"cn.constitution.art37.arrest"⟩))
  let agency := fun (key : String) => ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc." ++ key⟩
  let prosecution := agency "people_procuratorate"
  let court := agency "people_court"
  let police := agency "public_security_organ"
  guard (p.steps.map (·.actor) == [prosecution,prosecution,court,police] &&
    p.steps.map (·.action.key) == ["procuratorateApproval","procuratorateDecision",
      "courtDecision","publicSecurityExecution"].map ("cn.constitution.art37." ++ ·))
  let [a,b,c,d] := demands.map Prod.snd | none
  let values := [FactStatus.established,.negated,.undetermined]
  for x in values do
    for y in values do
      for z in values do
        for performed in values do
          let facts := [(a,x),(b,y),(c,z),(d,performed)]
          guard (rule.activeStatus facts == ((x.or (y.or z)).and performed).not)
  let observations := [(a,FactStatus.established),(b,.negated),(c,.negated),(d,.established)]
  let [step,_,_,_] := p.steps | none
  for wrong in [{a with role := .performance person step.action court},
      {a with role := .performance ⟨"other"⟩ step.action prosecution},
      {a with instanceId := 2},{a with occurrence := b.occurrence}] do
    guard (rule.activeStatus ((wrong,.established)::observations.tail) == .undetermined)
  guard (rule.activeStatus ((a,.negated)::observations) == .undetermined)
  let quantified := (← (query s `arrestProtection.quantified).toOption).cursor
  guard (quantified.parent?.map Cursor.id == some p.subject.id &&
    quantified.binding.bind (·.meaning) == some (.quantifier .universal))
  let failed := [(a,FactStatus.negated),(b,.negated),(c,.negated),(d,.established)]
  let [approval,decision,judgment,_] := p.steps | none
  for (actor,act) in [(court,approval.action),(prosecution,judgment.action),(police,decision.action)] do
    let claimed := (p.steps.zip [a,b,c]).map fun (step,key) =>
      (key,FactStatus.ofBool (step.actor == actor && step.action == act))
    guard (rule.activeStatus ((d,.established)::claimed) == .established)
  let .error .undetermined := rule.conclusion observations.dropLast | none
  for status in values do
    guard ((p.rule 1 person status .established .established).activeStatus failed == status &&
      (p.rule 1 person .established status .established).activeStatus failed == status &&
      (p.rule 1 person .established .established status).activeStatus failed == status)
  for granted in [a,b,c] do
    let rest := [a,b,c].map fun k => (k,FactStatus.ofBool (k == granted))
    for performed in values do
      guard (rule.activeStatus ((d,performed)::rest.reverse) == performed.not)
  guard (rule.activeStatus observations.reverse == .negated &&
    rule.activeStatus observations.dropLast == .undetermined &&
    (p.rule 2 person .established .established .established).activeStatus observations == .undetermined)
  let [_,sentence,_] := article37.sentences | none
  let [_,_,predicate,_] ← root.cursor.children | none
  let [condition,_,focus] ← predicate.children | none
  let condRow ← sentence.rows[condition.id]?
  let focusRow ← sentence.rows[focus.id]?
  let changed := fun group => sentence.rows.set condition.id
    {condRow with row := {condRow.row with group}}
  let shifted := (sentence.rows.set condition.id {condRow with row :=
    {condRow.row with grammar := {condRow.row.grammar with link := none}}}).set focus.id
    {focusRow with row := {focusRow.row with grammar := {focusRow.row.grammar with link := some .conditional}}}
  for (rows,i) in [shifted,changed (some (.not .any)),changed none].zipIdx do
    let alt := {article37 with sentences := article37.sentences.set 1 {sentence with rows}}
    let other ← (HistoricalCorpus.registryFor [article3,alt]).toOption
    let variant ← (other.atEdition (alt.key `arrestProtection) e).toOption
    guard (variant.record.site == s.record.site && !validate s s.record.site variant.record.tree.rows)
    let h ← (query variant `arrestProtection).toOption
    if i == 0 then
      let .error .wrongSource := h.procedure | none
      pure ()
    else
      let q ← h.procedure.toOption
      let only := [(a,FactStatus.established),(b,.negated),(c,.negated),(d,.negated)]
      guard (rule.activeStatus only == .established &&
        (q.rule 1 person .established .established .established).activeStatus only == .negated)
  return (match rule.conclusion failed with
    | .ok (.prohibition,act) => act == p.action
    | _ => false) && (match rule.conclusion observations with
    | .error .negated => true
    | _ => false)

#guard HistoricalCorpus.supportedEditions.all fun e => procedureCases e == some true

#print axioms CnLaw.Syntax.Static.Procedure.active

private def citizenshipLinks (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article3,article13,article33,article37]).toOption
  let source ← (db.atEdition (article33.key `defineCitizenship) e).toOption
  let kind ← (query source `defineCitizenship.definitionKind).toOption
  let country := (← (query source `defineCitizenship.citizenshipState).toOption).cursor
  let citizen := (← (query source `defineCitizenship.citizenClass).toOption).cursor
  let value ← citizen.objectId.toOption
  guard (kind.cursor.modality == some .definition && value.key == "cn.constitution.citizen")
  for (owner,name) in [(`personalFreedomInviolable,`citizenClass),(`arrestProtection,`citizenForArrest),
      (`prohibitDetentionAndSearch,`citizenForDeprivation),(`prohibitDetentionAndSearch,`citizenForSearch)] do
    let selected ← (db.atEdition (article37.key owner) e).toOption
    let leaf := (← (query selected (owner ++ name)).toOption).cursor
    let cited ← (leaf.resolve `protectListedOwnership.citizenTerm).toOption
    let host := match e with
      | .amended2004 | .amended2018 => `privatePropertyRight
      | _ => `protectListedOwnership
    guard (cited.targetKey == article13.key host && cited.origin.spelling == "公民" &&
      (← leaf.objectId.toOption) == value &&
      leaf.node.row.grammar.references.any (fun ref => match ref with
        | .alias _ `defineCitizenship.citizenClass _ => true
        | _ => false))
  let first ← (db.atEdition (article37.key `personalFreedomInviolable) e).toOption
  let state := (← (query first `personalFreedomInviolable.country).toOption).cursor
  let term ← (first.term `personalFreedomInviolable.personalFreedomTerm).toOption
  let last ← (db.atEdition (article37.key `prohibitDetentionAndSearch) e).toOption
  let mention := (← (query last `prohibitDetentionAndSearch.libertyScope).toOption).cursor
  let link ← (mention.resolve `personalFreedomInviolable.personalFreedomTerm).toOption
  return (← state.objectId.toOption) == (← country.objectId.toOption) && term.spelling == "人身自由" &&
    link.targetKey == article37.key `personalFreedomInviolable && link.origin.id == term.origin.id

#guard HistoricalCorpus.supportedEditions.all fun e => citizenshipLinks e == some true

private def picked37 : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) .amended2018).toOption
  let root ← (query s `arrestProtection).toOption
  return (← root.procedure.toOption).plan

private def read37 (a b c d : FactStatus) : Facts := fun key =>
  if key == `arrestProtection.procuratorateApproval then a
  else if key == `arrestProtection.procuratorateDecision then b
  else if key == `arrestProtection.courtDecision then c
  else if key == `arrestProtection.publicSecurityExecution then d
  else .undetermined

private def each37 (p : FactStatus → Bool) : Bool :=
  p .established && p .negated && p .undetermined

private def citizenPlan : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article13,article33]).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let kind ← (query s `defineCitizenship.definitionKind).toOption
  let citizen ← (query s `defineCitizenship.citizenClass).toOption
  guard (kind.cursor.modality == some .definition &&
    (← citizen.cursor.objectId.toOption).key == "cn.constitution.citizen")
  (interpret root).toOption

private def eligibility (person nationality : FactStatus) : Option FactStatus :=
  citizenPlan.map fun plan => plan.evaluate fun key =>
    if key == `defineCitizenship.person then person
    else if key == `defineCitizenship.nationality then nationality else .undetermined

-- Operational diagnostic only: these are the original 81 / 9 expressions,
-- evaluated as guards, not substitutes for the untouched kernel theorems.
#guard (each37 fun a => each37 fun b => each37 fun c => each37 fun d =>
    decide ((picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not)) = true
#guard (each37 fun x => each37 fun y =>
    decide (eligibility x y = some (x.and y))) = true

end Procedure37

namespace Link37
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom PrivateProperty CitizenshipAndRights

private abbrev Observation37 := CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText

private def linked (e : Edition) : Option Bool := do
  let person37 : ObjectId := ⟨"case.person"⟩
  let event37 : ObjectId := ⟨"case.arrest"⟩
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article3,article13,article33,article37]).toOption
  let first ← (db.atEdition (article37.key `personalFreedomInviolable) e).toOption
  let second ← (db.atEdition (article37.key `arrestProtection) e).toOption
  let h ← (query first `personalFreedomInviolable).toOption
  let p ← h.passiveRight.toOption
  let proc ← (← (query second `arrestProtection).toOption).procedure.toOption
  let [_,_,court,police] := proc.steps | none
  guard (p.category.key == "cn.constitution.art37.personalFreedom" &&
    p.action.identity == some ⟨"action.infringe.personal-freedom"⟩ &&
    p.holderClass.key == "cn.constitution.citizen" && (h.passivePosition .power).isOk == false)
  let sphere := (← (query first `personalFreedomInviolable.personalSphere).toOption).cursor
  guard (sphere.node.row.grammar.dependency == some .compound &&
    sphere.identity == some ⟨"cn.constitution.art37.personalSphere"⟩)
  let keys ← (p.demands 1 event37 person37).toOption
  for status in [FactStatus.established,.negated,.undetermined] do
    let facts := [(keys.membership,status)]
    let report ← (p.evaluate 1 event37 person37 none .established facts).toOption
    guard (report.applicable == status && report.observance == .undetermined)
  let right37 : LegalModel.ConceptReading := {
    source := first.record.site.source,
    methods := [.literal], conclusion := "人身自由", scopeNote := "第一款" }
  let ban37 := {right37 with source := second.record.site.source, conclusion := "逮捕程序", scopeNote := "第二款"}
  let observed37 (key : ObjectId) (roles : List (ObjectId × ObjectId))
      (answer : Bool) (untilDay : Nat) : Observation37 :=
    let id : ObjectId := ⟨"case.observation"⟩
    ⟨fun role => roles.lookup role,
      ⟨id, [], [⟨id, key, answer, ⟨fun d => d < untilDay⟩, .recorded ban37.source⟩]⟩⟩
  let link37 (key act : ObjectId) (answer : Bool) : Observation37 :=
    observed37 key [(⟨"role.interest"⟩, p.category),
      (⟨"role.prohibited-action"⟩, act),
      (⟨"role.holder-category"⟩, p.holderClass)] answer 20201202
  let data37 (rows : List Observation37) : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
    let keys : List ObjectId := [⟨"relation.safeguards"⟩, ⟨"relation.restricts"⟩,
      proc.action] ++ proc.steps.map (·.action)
    let basis := CnLaw.LegalModel.PropertyBasis.recorded right37.source
    ⟨20201201, [⟨p.category, [right37], []⟩,
        ⟨CnLaw.Objects.RelationClaims.classificationKey, [right37], []⟩] ++
        keys.map (fun id => ⟨id, [ban37], []⟩),
      [CnLaw.Objects.RelationClaims.existenceRecord ⟨"case.exists"⟩ person37
        ⟨fun day => day >= 20200101⟩ basis true,
       CnLaw.Objects.RelationClaims.classificationRecord ⟨"case.category"⟩
         CnLaw.Objects.RelationClaims.identitySystem person37 p.holderClass
         ⟨fun _ => true⟩ basis true] ++ rows, fun _ _ => true⟩
  let protection37 := link37 ⟨"relation.safeguards"⟩ proc.action true
  let case37 (who : ObjectId) (act : ObjectId) (org : Option CnLaw.Objects.ObjectRef) (answer : Bool) :=
    observed37 act ([(⟨"role.holder"⟩, who), (⟨"role.event"⟩, event37)] ++
      match org with
      | some (.category system kind) => [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)]
      | _ => []) answer 20210101
  let result := fun rows event =>
    match p.linked proc (data37 (protection37 :: rows)) person37 with
    | .ok (.ok report) =>
      if report.holder == person37 && report.position == .right &&
         report.interest == p.category && report.prohibited == proc.action then some (report.check event) else none
    | _ => none
  let occurred := case37 person37 proc.action none true
  let executed := fun who org => case37 who police.action (some org) false
  let denied := executed person37 police.actor
  guard (result [] event37 == some .undetermined &&
    result [case37 person37 proc.action none false, denied] event37 == some .negated &&
    result [occurred,denied] event37 == some .established &&
    result [occurred,denied] ⟨"case.other.event"⟩ == some .undetermined &&
    result [occurred,executed person37 (.category ⟨"other.system"⟩ ⟨"prc.public_security_organ"⟩)] event37 == some .undetermined &&
    result [occurred] event37 == some .undetermined &&
    result [occurred,executed ⟨"case.other"⟩ police.actor] event37 == some .undetermined &&
    result [occurred,executed person37 court.actor] event37 == some .undetermined &&
    result [occurred,case37 person37 police.action (some police.actor) true,
      case37 person37 court.action (some court.actor) true] event37 == some .negated)
  let data := data37 [protection37]
  let absent := fun facts who status =>
    match p.linked proc facts who with
    | .ok (.error s) => s == status
    | _ => false
  guard (absent data ⟨"case.other"⟩ .undetermined &&
    absent {data with instant := 20190101} person37 .undetermined &&
    absent {data with instant := 20201202} person37 .undetermined &&
    absent {data with readingApplies := fun reading _ => reading.source != ban37.source} person37 .undetermined &&
    absent {data with definitions := data.definitions ++ [⟨proc.action,[ban37],[]⟩]} person37 .undetermined &&
    absent {data with definitions := data.definitions.map fun d =>
      if d.id == proc.action then ⟨proc.action,[right37],[]⟩ else d} person37 .undetermined &&
    absent (data37 [link37 ⟨"relation.safeguards"⟩ court.action true]) person37 .undetermined &&
    absent (data37 [link37 ⟨"relation.safeguards"⟩ proc.action false]) person37 .negated &&
    absent (data37 [protection37,link37 ⟨"relation.safeguards"⟩ proc.action false]) person37 .undetermined)
  let sentence :: _ := article37.sentences | none
  let row ← sentence.rows[p.modal.id]?
  let some [value] := row.row.value | none
  let changed := {row with row := {row.row with value := some [{value with meaning := some (.modality .power)}]}}
  let alt := {article37 with sentences := article37.sentences.set 0 {sentence with rows := sentence.rows.set p.modal.id changed}}
  let other ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article3,article13,article33,alt]).toOption
  let synthetic ← (other.atEdition (alt.key `personalFreedomInviolable) e).toOption
  guard (!validate first first.record.site synthetic.record.tree.rows)
  let root ← (query synthetic `personalFreedomInviolable).toOption
  guard (!root.passiveRight.isOk)
  let power ← (root.passivePosition .power).toOption
  let restriction ← (other.atEdition (alt.key `arrestProtection) e).toOption
  let steps ← (← (query restriction `arrestProtection).toOption).procedure.toOption
  let limited := data37 [link37 ⟨"relation.restricts"⟩ proc.action true]
  let .ok (.error .undetermined) := power.linked steps data person37 | none
  let .ok (.error .negated) := power.linked steps limited person37 .negated | none
  let .ok (.ok report) := power.linked steps limited person37 | none
  return report.position == .power && report.prohibited == proc.action

#guard HistoricalCorpus.supportedEditions.all fun e => linked e == some true
end Link37

namespace Conduct37
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom PrivateProperty CitizenshipAndRights

private def statuses : List FactStatus := [.established,.negated,.undetermined]

private def conduct (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article3,article13,article33,article37]).toOption
  let source ← (db.atEdition (article37.key `prohibitDetentionAndSearch) e).toOption
  let lib ← (query source `prohibitDetentionAndSearch.libertyScopeTest).toOption
  let body ← (query source `prohibitDetentionAndSearch.searchScope).toOption
  let search ← body.incidentScope.toOption
  let .error .absent := lib.incidentScope (some `absent) | none
  let .error .wrongSource := body.incidentScope (some `onlyDeprivation) | none
  let [unlawful,act] := search.inputs | none
  let category : ObjectId := ⟨"cn.constitution.citizen"⟩
  let feature := fun (name : String) => (⟨"cn.constitution.art37." ++ name⟩ : ObjectId)
  guard (unlawful.identity == feature "unlawfulSearch" && act.identity == feature "search" &&
    search.inputs.all fun i => i.target == some (feature "body") && i.owner == some category)
  for scope in statuses do
    for citizen in statuses do
      for x in statuses do
        for y in statuses do
          guard (search.evaluate scope (fun _ => citizen)
            (fun n => if n == act.name then x else y) == (scope.and citizen).and (x.and y))
  for choice in [none,some `onlyDeprivation] do
    let rule ← (lib.incidentScope choice).toOption
    let [illegal,detention,method,other,deprive,restrict] := rule.inputs | none
    guard (rule.inputs.map (·.identity) == ["unlawfulDetention","detention","otherMeans",
      "unlawfulOther","deprivation","restriction"].map feature)
    guard ([illegal,detention].all (fun i => i.target.isNone && i.owner.isNone) &&
      method.target == some (feature "otherMethodsCharacter") &&
      [other,deprive,restrict].all (fun i =>
        i.target == some (feature "personalFreedom") && i.owner == some category))
    if e == .amended2018 then
      guard (statuses.all fun scope => statuses.all fun citizen =>
        statuses.all fun d => statuses.all fun i => statuses.all fun m =>
        statuses.all fun a => statuses.all fun b => statuses.all fun u =>
          let limited := if choice.isSome then b else b.and m
          let alt := ((a.and m).or limited).and (citizen.and u)
          let values := rule.plan.inputs.zip [i,d,m,u,a,b]
          rule.evaluate scope (fun _ => citizen) (fun n => (values.lookup n).getD .undetermined) ==
            scope.and ((d.and i).or alt))
    let event : ObjectId := ⟨"case.event"⟩
    let person : ObjectId := ⟨"case.person"⟩
    let person2 : ObjectId := ⟨"case.another"⟩
    let known := fun (id : ObjectId) => FactStatus.ofBool (id == category)
    for (plan,action,qualification,target) in [(rule,detention,illegal,person),
        (rule,deprive,other,feature "personalFreedom"),(rule,restrict,other,feature "personalFreedom"),
        (search,act,unlawful,feature "body")] do
      let demands := plan.demands 1 event person
      let some key := demands.lookup action.name | none
      guard (key.role == .incident event person (some target) action.identity none)
      let observe := fun (x y m : FactStatus) => demands.map fun (n,k) =>
        (k,if n == action.name then x else if n == qualification.name then y
          else if n == method.name then m else .negated)
      let result := plan.assess 1 event person .established known
      for x in statuses do
        for y in statuses do
          guard (result (observe x y .established) == x.and y)
        let required := action.name == deprive.name || (action.name == restrict.name && choice.isNone)
        guard (result (observe .established .established x) == if required then x else .established)
      let facts := observe .established .established .established
      let wrong := facts.map fun (k,status) =>
        if k == key then ({k with role := .incident event person (some person2) action.identity none},status)
        else (k,status)
      guard (result wrong == .undetermined && result ((key,.negated) :: facts) == .undetermined &&
        plan.assess 1 person2 person .established known facts == .undetermined &&
        plan.assess 1 event person2 .established known facts == .undetermined &&
        plan.assess 2 event person .established known facts == .undetermined)
  return true
#guard HistoricalCorpus.supportedEditions.all fun e => conduct e == some true
end Conduct37
