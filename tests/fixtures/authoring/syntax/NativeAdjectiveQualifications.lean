import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctAdjectiveControls
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects
open AuthoringFixtureSupport (archive field selectedEdit)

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
  let badDb ← selectedEdit s fun i row =>
    if i == oblique.id then { row with grammar := {row.grammar with dependency := some .nmod} } else row
  let badS ← (badDb.atEdition key .enacted2020).toOption
  let badHost ← field badS `qualifiedWork.workFrame
  return badHost.nominalGroupReferenceQualifications.toOption.isNone).getD false

#guard geometryCheck

end Local
end SharedAdjunctAdjectiveControls
