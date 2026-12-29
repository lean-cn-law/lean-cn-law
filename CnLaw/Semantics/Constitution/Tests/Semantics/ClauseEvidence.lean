-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

namespace CnLaw.Semantics.Constitution.Tests.ClauseEvidence
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static

def states := [FactStatus.established,.negated,.undetermined]
def person : ObjectId := ⟨"holder"⟩
def event : ObjectId := ⟨"occasion"⟩
def other : ObjectId := ⟨"other"⟩
def committee : ObjectId := ⟨"cn-npcsc"⟩
def chair : ObjectId := ⟨"cn.constitution.art65.chair"⟩
def deputy : ObjectId := ⟨"cn.constitution.art65.viceChair"⟩
def secretary : ObjectId := ⟨"cn.constitution.art65.secretaryGeneral"⟩

variable {db : Registry Edition} {k : ProvisionId} {s : Selected db k}

def assistanceCases (source : Selected db k) (actors : List ObjectId)
    (action recipient work : ObjectId) : Option Bool := do
  let h ← (query source `assistance.assist).toOption
  let activity ← h.cursor.activity.toOption
  let c ← activity.clausalAction.toOption
  guard (c.kind == .duty && c.actors == actors && c.action == action &&
    c.participant == recipient && c.content == work)
  for actor in actors do
    let key : FactKey ObjectId := ⟨source.record.site,h.id,event,.action actor action person work recipient⟩
    for value in states do
      let rows := [(key,value)]
      guard (c.assess event actor person recipient rows == value &&
        c.assess other actor person recipient rows == .undetermined &&
        c.assess event actor other recipient rows == .undetermined &&
        c.assess event recipient person recipient rows == .negated &&
        c.assess event actor person other rows == .negated &&
        c.assess event actor person recipient (rows ++ rows) == .undetermined &&
        actors.all fun second => second == actor || c.assess event second person recipient rows == .undetermined)
  let host ← h.cursor.parent?
  let clause ← host.role .ccomp
  let nested ← clause.role .nsubj
  for (i,wrongRole) in [(clause.id,UD.DepRel.advcl),(nested.id,.obj)] do
    let rows := source.record.tree.rows.zipIdx.map fun (row,j) =>
      if j == i then {row with grammar := {row.grammar with dependency := some wrongRole}} else row
    let tree ← certify rows
    guard (tree.index.text == source.record.tree.index.text && !validate source source.record.site rows)
    let alt (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == k && e == source.edition then .ok ⟨source.record.site,tree⟩ else db.record id e
    let edited : Registry Edition := { db with record := alt }
    let selected ← (edited.atEdition k source.edition).toOption
    let altered ← (query selected `assistance.assist).toOption
    guard ((altered.cursor.activity.bind Activity.clausalAction).toOption.isNone)
  return true

def power (source : Selected db k) (name : Lean.Name) (office action body : ObjectId)
    (targets : List ObjectId) : Option Bool := do
  let h ← (query source name).toOption
  let p ← h.cursor.predication.toOption
  let members ← p.targets.toOption
  let actual ← members.mapM fun m => do
    guard ((← m.member.institutionalOwner.toOption) == body)
    (← m.member.nominalHead.toOption).objectId.toOption
  guard (p.modality == some .power && (← p.subject.participantIds.toOption) == [office] &&
    (← p.predicate.objectId.toOption) == action && actual == targets)
  if let some employer ← (p.subject.nominalModifier .compound).toOption then
    guard ((← employer.objectId.toOption) == body)
  return true

end CnLaw.Semantics.Constitution.Tests.ClauseEvidence
