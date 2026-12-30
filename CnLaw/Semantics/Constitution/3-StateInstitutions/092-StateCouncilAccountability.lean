import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 国务院负责与报告工作

分号前指全国人大。分号后只有全国人大闭会期间适用，接收机关为全国人大常委会。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article92
  retained_from .enacted1982
  where
  | S accountability source 92 "1"
    | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as cabinet
    | VERB
      | VERB model regularDuty : NKind := .duty
        | ADP .adjunction .obl
          , { description := "负责与报告共用这一实际受领机关。", adjunctDistribution := .distributive }
          | ADP "对" => model receives : ArgumentStructure.ThetaRole := .recipient => { explanation := "负责与报告均面向这个机关。" }
          | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as recipient
        | VERB
          | VERB "负责" =>
              model responsibility := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
                { explanation := "负责与实际报告是不同义务。" }
          | CCONJ "并", { explanation := "负责与报告两者并列。" }
          | VERB .conj
            | VERB "报告" =>
                model report := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                  { explanation := "报告指定机关。" }
            | NOUN "工作" .obj =>
                model work : ObjectId := ⟨"cn.constitution.art92.work"⟩ =>
                  { explanation := "报告国务院的工作。" }

      | PUNCT "；"
      | VERB .conj model recessDuty : NKind := .duty
        | ADP .adjunction .advmod
          , { description := "该时间条件只共同限定闭会分句内的两项义务。", adjunctDistribution := .distributive }
          | ADP "在", { explanation := "仅本分句有时间条件。" }
          | NOUN .obl
            | VERB .adjunction .acl
              | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as recessOf
              | VERB "闭会" =>
                  model recess : ObjectId := ⟨"cn.constitution.art92.recess"⟩ =>
                    { explanation := "形成本分句的全国人大闭会条件。" }
            | NOUN "期间" =>
                model timing : PredicativeNominalContent := .duringEvent =>
                  { explanation := "当次事项处在该机关闭会期间。" }
        | PUNCT "，"
        | VERB
          | ADP .adjunction .obl
            , { description := "负责与报告共用这一实际受领机关。", adjunctDistribution := .distributive }
            | ADP "对" => model receivesDuring : ArgumentStructure.ThetaRole := .recipient => { explanation := "负责与报告均面向这个机关。" }
            | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as recipient2
          | VERB
            | VERB "负责" =>
                model responsibility2 := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
                  { explanation := "负责与实际报告是不同义务。" }
            | CCONJ "并", { explanation := "负责与报告两者并列。" }
            | VERB .conj
              | VERB "报告" =>
                  model report2 := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                    { explanation := "报告指定机关。" }
              | NOUN "工作" .obj => model work2 := accountability.work => { explanation := "报告国务院的工作。" }


    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Semantics.Constitution.Tests.Semantics.DirectedEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«092-StateCouncilAccountability»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckDirected92
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StateCouncilAccountability Tests.DirectedEvidence

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article92] article92).getD []
private def reference := CnLawNational.N.Constitution.S001.i_196.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]

-- Review reads the same checked source; display never treats a conditional
-- event as observed or assigns it to the other directed branch.
private def reviewFacts (row : Lean.Json) : Option (Array Lean.Json) := do
  let bundle ← (row.getObjVal? "grammarReview").toOption
  let facts ← (bundle.getObjVal? "facts").toOption
  facts.getArr?.toOption

private def reviewField (row : Lean.Json) (key : String) : Option String :=
  (row.getObjValAs? String key).toOption

private def reviewDirected (facts : Array Lean.Json) (node : Nat) : Bool :=
  facts.any fun f => reviewField f "kind" == some "directedAction" &&
    (f.getObjValAs? Nat "nodeId").toOption == some node

private def reviewTargets (facts : Array Lean.Json) (node : Nat) (role : String) : List Nat :=
  (facts.toList.filterMap fun f =>
    if reviewField f "kind" == some "argument" && reviewField f "mode" == some role &&
        (f.getObjValAs? Nat "nodeId").toOption == some node then
      (f.getObjValAs? (List Nat) "targetIds").toOption else none).flatten.eraseDups

private def check92 : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article2,CongressStatus.article57,
    StateInstitution.article62, StandingCommitteeAccountability.article69,
    StateCouncilIdentity.article85, article92]).toOption
  let windows := articlePreparedWindows.windowIndex article92.domain.editions
  let council : ObjectId := ⟨"cn-state-council"⟩
  let work : ObjectId := ⟨"cn.constitution.art92.work"⟩
  let recess : ObjectId := ⟨"cn.constitution.art92.recess"⟩
  for (epoch,day) in days do
    let s ← (select db (article92.key `accountability) (windows.selectionAtLegalDay day)).toOption
    guard (s.edition == epoch)
    let origin := s.record.site.source
    let review := epoch == .enacted1982 || epoch == .amended2018
    let displayed ← if review then
      (CnLawNormVerify.ReviewSyntaxFacts.reviewRow s).toOption >>= reviewFacts
      else some #[]
    let matrix ← (query s `accountability.cabinet).toOption
    let mut seen := []
    for (act,submission,recipient) in
        [(`accountability.responsibility,`accountability.report,npc),
         (`accountability.responsibility2,`accountability.report2,committee)] do
      let a ← (← (query s act).toOption).cursor.activity.toOption
      let b ← (← (query s submission).toOption).cursor.predication.toOption
      let obligation ← a.directedAction.toOption
      let reporting ← b.directedAction.toOption
      guard (obligation.action == answer && reporting.action == report &&
        obligation.object.isNone && reporting.object == some work &&
        obligation.addressee.id == reporting.addressee.id)
      for action in [obligation,reporting] do
        guard (action.kind == .duty && action.actor == council && action.institution.isNone &&
          action.recipients == [recipient] && !seen.contains action.predicate.id)
        seen := action.predicate.id :: seen
        if recipient == npc then guard action.during.isNone
        else
          let some gate := action.during | none
          guard (gate.actor == npc && gate.event == recess)
        if review then
          let id := action.predicate.id
          guard (reviewDirected displayed id && reviewTargets displayed id "directedActor" == [matrix.id] &&
            reviewTargets displayed id "directedRecipient" == [action.addressee.id])
          if let some gate := action.during then
            guard (reviewTargets displayed id "duringScope" == [gate.source.id] &&
              reviewTargets displayed id "duringActor" == [gate.actorSource.id] &&
              reviewTargets displayed id "duringEvent" == [gate.eventSource.id])
          else guard ((reviewTargets displayed id "duringScope").isEmpty &&
            (reviewTargets displayed id "duringActor").isEmpty && (reviewTargets displayed id "duringEvent").isEmpty)
        for value in states do
          let occurs := fun organ event matter =>
            if organ == npc && event == recess && matter == first then value else .undetermined
          let due := action.applicability council recipient first occurs
          guard (due == (if recipient == npc then .established else value) &&
            action.applicability other recipient first occurs == .negated &&
            action.applicability council other first occurs == .negated &&
            action.applicability council recipient other occurs ==
              (if recipient == npc then .established else .undetermined))
          for doneSo in states do
            let proof := data origin day (claim origin day council none committee first report (some work) doneSo)
            let result := status (action.performance recipient first proof)
            let expected := if recipient == committee && action.action == report then doneSo else .undetermined
            guard (result == expected && due.and result == due.and expected)
        let evidence := data origin day
          (claim origin day council none recipient first report (some work) .established ++
           claim origin day council none recipient first answer none .negated)
        guard (action.performance recipient first evidence == some action.object.isSome)
        let wrong := data origin day (claim origin day council none recipient first action.action
          (if action.object.isSome then none else some work) .established)
        guard (action.performance recipient first wrong).isNone
    guard (seen.length == 4)
    let altered := s.record.tree.rows.map fun row =>
      if row.names.contains `accountability.timing then {row with value := none} else row
    guard ((← prepare altered).text == s.record.tree.index.text && !validate s s.record.site altered)
    -- The during-event relative is an actual verbal clause with its own
    -- explicitly expressed actor, independent of the matrix subject.
    let duty ← (← (query s `accountability.responsibility2).toOption).cursor.activity.toOption
    let [periodScope] := duty.distributed.filter
      (·.node.row.grammar.dependency == some .advmod) | none
    let temporal ← periodScope.duringEvent.toOption
    let embeddedActor ← temporal.content.subject
    let sourceActor ← (query s `accountability.recessOf).toOption
    let sourceEvent ← (query s `accountability.recess).toOption
    let matrixActor ← (query s `accountability.cabinet).toOption
    guard (embeddedActor.id == sourceActor.id && embeddedActor.id != matrixActor.id &&
      embeddedActor.objectId.toOption == some npc && temporal.content.predicate.id == sourceEvent.id &&
      temporal.content.object.isNone)
    -- The same printed words with the local actor reclassified as object or
    -- qualifier may not inherit the matrix actor or establish a due event.
    for wrongRole in [UD.DepRel.obj,.amod] do
      let editedRows := s.record.tree.rows.zipIdx.map fun (row,i) =>
        if i == sourceActor.id then {row with grammar := {row.grammar with dependency := some wrongRole}}
        else row
      let tree ← certify editedRows
      guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site editedRows)
      let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
      let owner := article92.key `accountability
      let alternative (k : ProvisionId) (e : Edition) :
          Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
        if k == owner && e == epoch then Except.ok replacement else db.record k e
      let edited : Registry Edition := {db with record := alternative}
      let selected ← (select edited owner (windows.selectionAtLegalDay day)).toOption
      let moved ← (← (query selected `accountability.responsibility2).toOption).cursor.activity.toOption
      guard (moved.directedAction.toOption.isNone)
      if review then
        let changed ← (CnLawNormVerify.ReviewSyntaxFacts.reviewRow selected).toOption >>= reviewFacts
        guard (!reviewDirected changed moved.predicate.id &&
          (reviewTargets changed moved.predicate.id "duringEvent").isEmpty)
  return true
#guard check92 == some true

end CheckDirected92
CNLAW-END-TESTS -/
