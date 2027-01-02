import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace NativeNominalChoiceGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel

edition_family for registered "native-nominal-choice" titled "Source-bound nested nominal choices" where
  enacted ("first",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedfirst where
  | S selected source 1 "1"
    | NOUN .nsubj
        | PROPN "Council" => model first : ObjectId := ⟨"fixture.same-council"⟩ => { explanation := "First occurrence." }
        | CCONJ "or" .any
        | NOUN .conj
          | PROPN "Council" => model second := selected.first => { explanation := "Same identity, different actual source." }
          | CCONJ "and" .all
          | NOUN "members" .conj => model members : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Another actual actor in nested scope." }
    | VERB "propose" => model propose : ObjectId := ⟨"fixture.propose"⟩ => { explanation := "Actual act." }
    | PUNCT "."
  | S ordinary source 1 "2"
    | NOUN .nsubj
        | PROPN "Council" => model council := selected.first => { explanation := "Ordinary argument, not explicit logical condition." }
        | CCONJ "and"
        | NOUN "members" .conj => model members := selected.members => { explanation := "Ordinary list." }
    | VERB "propose" => model propose := selected.propose => { explanation := "Actual act." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (para,words) ← if id == fixture.key `selected then
      some ("1","CouncilorCouncilandmemberspropose.")
    else if id == fixture.key `ordinary then some ("2","Councilandmemberspropose.") else none
  return ⟨id,⟨"fixture","nominal-choice-digest",1,[← para.toNat?]⟩,.paragraph para,
    LawSource.SourceText.inEdition ref 1 para words⟩

private def archive : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def check (e : Edition) : Bool := (show Option Bool from do
  let db ← archive
  let key := fixture.key `selected
  let s ← (db.atEdition key e).toOption
  let root ← (query s `selected).toOption
  let verb ← (query s `selected.propose).toOption
  let content ← (verb.cursor.predicateContentFor none).toOption
  let subject ← content.subject
  let actual ← subject.coordination
  let [first,nested] := actual.members | none
  let next ← nested.coordination
  let [second,third] := next.members | none
  let sameCouncil : ObjectId := ⟨"fixture.same-council"⟩
  let membersId : ObjectId := ⟨"fixture.members"⟩
  guard (first.objectId.toOption == some sameCouncil && second.objectId.toOption == some sameCouncil &&
    first.id != second.id && third.objectId.toOption == some membersId &&
    subject.node.row.group == some .any && nested.node.row.group == some .all &&
    [first.id,second.id,third.id].Nodup)
  let selectedMembers ← subject.nominalSelections.toOption
  guard (selectedMembers.map (·.head.id) == [first.id,second.id,third.id])
  let (plan,inputs) ← root.conditionInputs.toOption
  let keys := [`selected.first,`selected.second,`selected.members]
  guard (plan.inputs == keys && inputs.map (·.binding.id) == [first.id,second.id,third.id])
  let statuses := [FactStatus.established,.negated,.undetermined]
  guard (statuses.all fun a => statuses.all fun b => statuses.all fun c =>
    plan.evaluate (fun n => ((keys.zip [a,b,c]).lookup n).getD .undetermined) == a.or (b.and c))
  let ordinary ← (db.atEdition (fixture.key `ordinary) e).toOption
  let ordinaryRoot ← (query ordinary `ordinary).toOption
  let ordinaryVerb ← (query ordinary `ordinary.propose).toOption
  let other ← (ordinaryVerb.cursor.predicateContentFor none).toOption
  let otherSubject ← other.subject
  let ordinaryGroup ← otherSubject.coordination
  guard (otherSubject.node.row.group.isNone && ordinaryGroup.members.all (·.node.row.group.isNone) &&
    ordinaryRoot.conditionInputs.toOption.isNone)
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => if i == third.id then
    {row with grammar.dependency := some .obj} else row
  let changed ← certify rows
  guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let replace (k : ProvisionId) (ed : Edition) : Except Failure (Record Label Bindings) :=
    if k == key && ed == e then .ok ⟨s.record.site,changed⟩ else db.record k ed
  let alt : Registry Edition := {db with record := replace}
  let selected ← (alt.atEdition key e).toOption
  let altered ← (query selected `selected).toOption
  let action ← (query selected `selected.propose).toOption
  -- The abstract condition algebra itself is not a grammatical argument
  -- reader. The actual nominal shape must validate before using its plan.
  let checked := do
    let frame ← (action.cursor.predicateContentFor none).toOption
    let subject ← frame.subject
    let _ ← subject.nominalSelections.toOption
    altered.conditionInputs.toOption
  guard (checked.isNone)
  return true).getD false

#guard articleOrdinals.editions.all check
end NativeNominalChoiceGeometry
