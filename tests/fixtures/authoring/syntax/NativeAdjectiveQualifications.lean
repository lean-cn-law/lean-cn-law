import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctAdjectiveControls
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects

private def archive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,text) ← printed id e
    return (⟨id,⟨"fixture","fixture-digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

private def field {E : Type} {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def edit {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (change : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => change i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
  return {db with record := replace}

namespace Local
edition_family for registered "native-shared-adjective-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article nestedPredicateQualificationsFixture retained_from .enacted2020 where
  | S qualifiedWork source 936 "1"
    | NOUN as workFrame
      | NOUN .nmod
        | VERB .adjunction .acl
          | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engages"⟩ => { explanation := "Actual activity relation." }
          | NOUN "field" .obj => model field : ObjectId := ⟨"fixture.field"⟩ => { explanation := "Actual activity field." }
        | NOUN "person" => model person : ObjectId := ⟨"fixture.workPerson"⟩ => { explanation := "Actual owner." }
      | ADJ .adjunction .amod
        | ADP .adjunction .obl
          | ADP "to", { explanation := "Actual beneficiary." }
          | NOUN "people" .obl => model people : ObjectId := ⟨"fixture.workPeople"⟩ => { explanation := "Actual beneficiary." }
        | ADJ "useful" => model useful : ObjectId := ⟨"fixture.workUseful"⟩ => { explanation := "Actual benefit predicate." }
      | ADJ "creative" .amod => model creative : ObjectId := ⟨"fixture.workCreative"⟩ => { explanation := "Actual attribute." }
      | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual outer head." }


private def geometryCheck : Bool := (show Option Bool from do
  let key := nestedPredicateQualificationsFixture.key `qualifiedWork
  let db ← archive [nestedPredicateQualificationsFixture] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == key then some (936,"1","engagedfieldpersontopeopleusefulcreativework") else none)
  let s ← (db.atEdition key .enacted2020).toOption
  let host ← field s `qualifiedWork.workFrame
  let work ← field s `qualifiedWork.work
  let person ← field s `qualifiedWork.person
  let creative ← field s `qualifiedWork.creative
  let engages ← field s `qualifiedWork.engages
  let useful ← field s `qualifiedWork.useful
  let actualField ← field s `qualifiedWork.field
  let people ← field s `qualifiedWork.people
  let [member] ← host.nominalGroupReferenceQualifications.toOption | none
  let [acl,amod] := member.qualifiers.relative | none
  let [oblique] := amod.frame.obliques | none
  let (_,complement) ← oblique.adposition .obl
  guard (member.head.occurrence == work.id &&
    member.qualifiers.nominal.map (fun q => (q.governor,q.member.occurrence)) ==
      [(work.id,person.id),(work.id,creative.id)] &&
    acl.governor.occurrence == person.id && acl.attachment.node.row.grammar.dependency == some .acl &&
    acl.frame.predicate.id == engages.id && acl.frame.object.any (·.id == actualField.id) &&
    amod.governor.occurrence == work.id && amod.attachment.node.row.grammar.dependency == some .amod &&
    amod.frame.predicate.id == useful.id && complement.id == people.id &&
    amod.frame.object.isNone && acl.frame.subject.isNone && amod.frame.subject.isNone)
  let badDb ← edit s fun i row =>
    if i == oblique.id then { row with grammar := {row.grammar with dependency := some .nmod} } else row
  let badS ← (badDb.atEdition key .enacted2020).toOption
  let badHost ← field badS `qualifiedWork.workFrame
  return badHost.nominalGroupReferenceQualifications.toOption.isNone).getD false

#guard geometryCheck

end Local
end SharedAdjunctAdjectiveControls
