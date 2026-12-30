import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedNestedNativeControls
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
edition_family for registered "native-nested-shared-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

formalized_article sharedNestedModifierFixture retained_from .enacted2020 where
  | S qualifiedSharedOwner source 996 "1"
    | NOUN as planFrame
      | NOUN .adjunction .nmod
        | NOUN .adjunction .nmod
          , { description := "The owner governs both directions.", adjunctDistribution := .distributive }
          | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.nestedOwner.public"⟩ => { explanation := "Qualification of the one actual owner." }
          | NOUN "agency" => model agency : ObjectId := ⟨"fixture.nestedOwner.agency"⟩ => { explanation := "Actual owner." }
        | NOUN
          | NOUN "reform" => model reform : ObjectId := ⟨"fixture.nestedOwner.reform"⟩ => { explanation := "First direction." }
          | CCONJ "and"
          | NOUN "training" .conj => model training : ObjectId := ⟨"fixture.nestedOwner.training"⟩ => { explanation := "Second direction." }
      | NOUN "plan" => model plan : ObjectId := ⟨"fixture.nestedOwner.plan"⟩ => { explanation := "Outer nominal head." }
  | S repeatedQualification source 996 "2"
    | NOUN as qualificationFrame
      | ADJ "public" .amod => model first : ObjectId := ⟨"fixture.repeated.public"⟩ => { explanation := "First source occurrence." }
      | ADJ "public" .amod => model second : ObjectId := ⟨"fixture.repeated.anotherPublic"⟩ => { explanation := "A second independent qualification at a distinct occurrence." }
      | NOUN "agency" => model agency : ObjectId := ⟨"fixture.repeated.agency"⟩ => { explanation := "Actual owner." }


private def nestedCheck : Bool := (show Option Bool from do
  let key := sharedNestedModifierFixture.key `qualifiedSharedOwner
  let repeated := sharedNestedModifierFixture.key `repeatedQualification
  let db ← archive [sharedNestedModifierFixture] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == key then some (996,"1","publicagencyreformandtrainingplan")
      else if k == repeated then some (996,"2","publicpublicagency") else none)
  let s ← (db.atEdition key .enacted2020).toOption
  let host ← field s `qualifiedSharedOwner.planFrame
  let plan ← field s `qualifiedSharedOwner.plan
  let agency ← field s `qualifiedSharedOwner.agency
  let reform ← field s `qualifiedSharedOwner.reform
  let training ← field s `qualifiedSharedOwner.training
  let publicKind ← field s `qualifiedSharedOwner.publicKind
  let [(actual,edges)] ← host.nominalGroupQualifications.toOption | none
  guard (actual.occurrence == plan.id &&
    (edges.filter (·.governor == plan.id)).map (·.member.occurrence) == [reform.id,training.id] &&
    (edges.filter (·.member.occurrence == agency.id)).length == 2 &&
    (edges.filter (·.member.occurrence == publicKind.id)).length == 1 &&
    edges.any (fun q => q.relation == .amod && q.governor == agency.id && q.member.occurrence == publicKind.id) &&
    [reform.id,training.id].all (fun direction => edges.any (fun q =>
      q.relation == .nmod && q.governor == direction && q.member.occurrence == agency.id)))
  let wrongDb ← edit s fun i row =>
    if i == publicKind.id then { row with grammar := {row.grammar with dependency := some .obj} } else row
  let wrongS ← (wrongDb.atEdition key .enacted2020).toOption
  let wrongHost ← field wrongS `qualifiedSharedOwner.planFrame
  guard wrongHost.nominalGroupQualifications.toOption.isNone
  let r ← (db.atEdition repeated .enacted2020).toOption
  let frame ← field r `repeatedQualification.qualificationFrame
  let first ← field r `repeatedQualification.first
  let second ← field r `repeatedQualification.second
  guard frame.nominalGroupQualifications.toOption.isSome
  let badDb ← edit r fun i row =>
    if i == second.id then {row with value := row.value.map (fun values => values.map (fun binding =>
      {binding with identity := first.identity}))} else row
  let badS ← (badDb.atEdition repeated .enacted2020).toOption
  let badFirst ← Cursor.at? badS first.id
  let badSecond ← Cursor.at? badS second.id
  let badFrame ← Cursor.at? badS frame.id
  guard (badFirst.id != badSecond.id && badFirst.identity.isSome &&
    badFirst.identity == badSecond.identity)
  return badFrame.nominalGroupQualifications.toOption.isNone).getD false
#guard nestedCheck

end Local
end SharedNestedNativeControls
