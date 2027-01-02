import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace PredicativeNominalConduct
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "predicative-nominal-conduct" titled "Independent conduct and qualification" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S norms source 1 "1"
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual holder category." }
    | VERB
      | VERB as required
        | VERB "has" => model ascription : NormativeAscription := .ascribes => { explanation := "Ascription." }
        | NOUN .obj
          | NOUN "duty" => model dutyKind : NKind := .duty => { explanation := "Norm kind." }
          | VERB .adjunction .acl
            | VERB "safeguard" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Required action." }
            | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual object." }
      | PUNCT ";"
      | VERB .conj as forbidden
        | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Independent prohibition." }
        | VERB "engage" as carrier, { explanation := "Grammatical conduct carrier." }
        | NOUN .obj
          | NOUN "conduct" => model conductContent : PredicativeNominalContent := .conduct => { explanation := "Its actual predicate is the prohibited conduct." }
          | VERB .adjunction .acl
            | VERB "disclose" => model disclose : ObjectId := ⟨"fixture.disclose"⟩ => { explanation := "Independent conduct." }
            | NOUN "records" .obj => model sameRecords := norms.records => { explanation := "Same legal object, different occurrence." }
      | PUNCT ";"
      | VERB .conj as ordinary
        | VERB "preserve" => model ordinaryDuty : NKind := .duty => { explanation := "Duty to preserve the object." }
        | NOUN .obj
          | NOUN "documents" => model documents : ObjectId := ⟨"fixture.documents"⟩ => { explanation := "Actual ordinary object." }
          | VERB .adjunction .acl
            | VERB "containing" => model containsRecords : ObjectId := ⟨"fixture.containsRecords"⟩ => { explanation := "Ordinary qualification, not required conduct." }
            | NOUN "records" .obj => model containedRecords := norms.records => { explanation := "Contained object." }

private def person : ObjectId := ⟨"fixture.person"⟩
private def registry48 : Option (Registry Edition) := do
  let key := fixture.key `norms
  let pin := fun (k : ProvisionId) (e : Edition) => do
    guard (k == key)
    let ref ← editionFamily.reference? e
    return (⟨key,⟨"fixture","conduct-digest",1,[1]⟩,.paragraph "1",
      LawSource.SourceText.inEdition ref 1 "1" "licensedoperatorhasdutysafeguardrecords;must notengageconductdiscloserecords;preservedocumentscontainingrecords"⟩ : Site)
  (registry editionFamily.reference? (fun k ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin k e) pin [fixture]).toOption

private def requirements {db : Registry Edition} {key : ProvisionId} (s : Selected db key) :
    Option (FactKey Nat × FactKey Nat × FactKey Nat) := do
  let root ← (query s `norms).toOption
  let required ← (query s `norms.required).toOption
  let protect ← (query s `norms.protect).toOption
  let records ← (query s `norms.records).toOption
  let a ← (root.cursor.ascribedActionAt required.cursor protect.cursor).toOption
  let holder := a.position.holder
  let (holderClass,qualifiers) ← holder.qualifiedConditionObject.toOption
  let target ← a.object
  let actual ← target.objectOccurrence.toOption
  guard (a.position.kind == .duty && actual.occurrence == records.id && actual.identity == (⟨"fixture.records"⟩ : ObjectId) &&
    holderClass.identity == (⟨"fixture.actor"⟩ : ObjectId) && qualifiers.map (·.member.identity) == [⟨"fixture.licensed"⟩])
  let duty ← (a.conductDemand (0 : Nat) person).toOption
  let carrier ← (query s `norms.carrier).toOption
  let banFrame ← (carrier.cursor.predicateContentFor none).toOption
  let projection ← banFrame.nominalConduct.toOption
  let disclose ← (query s `norms.disclose).toOption
  let marker ← (query s `norms.conductContent).toOption
  let sameRecords ← (query s `norms.sameRecords).toOption
  let target ← projection.action.object
  let op ← target.objectOccurrence.toOption
  guard (projection.modal.modality == some .prohibition && projection.holder.id == holder.id &&
    projection.marker.id == marker.id && projection.action.predicate.id == disclose.id && op.occurrence == sameRecords.id &&
    op.occurrence != actual.occurrence && op.identity == actual.identity)
  let ban ← (projection.conductDemand (0 : Nat) person).toOption
  let holderKey : FactKey Nat := ⟨s.record.site,holder.id,0,.qualifiedMembership person holderClass (qualifiers.map SourceQualificationOccurrence.asReference)⟩
  let .relation dutyPerson action dutyTarget := duty.role | none
  let .relation banPerson banAct banTarget := ban.role | none
  guard (dutyPerson == person && banPerson == person && action == (⟨"fixture.protect"⟩ : ObjectId) && banAct == (⟨"fixture.disclose"⟩ : ObjectId) &&
    dutyTarget == actual.identity && banTarget == actual.identity && duty.occurrence == protect.id && ban.occurrence == disclose.id)
  return (holderKey,duty,ban)

private def states := [FactStatus.established,.negated,.undetermined]
#guard (show Option Bool from do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `norms) .enactedinitial).toOption
  let ordinary ← (query s `norms.ordinaryDuty).toOption
  let containing ← (query s `norms.containsRecords).toOption
  let document ← (query s `norms.documents).toOption
  let records ← (query s `norms.containedRecords).toOption
  let p ← ordinary.cursor.predication.toOption
  let content ← (ordinary.cursor.predicateContentFor none).toOption
  let [demand] ← (p.participationDemands (0 : Nat)).toOption | none
  let .participation actual := demand.role | none
  let [relative] := actual.relative | none
  return p.modality == some .duty && content.nominalConduct.toOption.isNone &&
    actual.predicate.occurrence == ordinary.id && actual.target.occurrence == document.id &&
    relative.actual.predicate.occurrence == containing.id && relative.actual.predicate.identity == some ⟨"fixture.containsRecords"⟩ &&
    relative.actual.object.any (·.occurrence == records.id) && actual.predicate.occurrence != relative.actual.predicate.occurrence).getD false

#guard (show Option Bool from do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `norms) .enactedinitial).toOption
  let (holder,required,forbidden) ← requirements s
  guard (required.occurrence != forbidden.occurrence)
  return states.all fun h => states.all fun a => states.all fun b =>
    let observations := [(holder,h),(required,a),(forbidden,b)]
    holder.read observations == h && required.read observations == a && forbidden.read observations == b &&
    required.read [(forbidden,b)] == .undetermined && forbidden.read [(required,a)] == .undetermined).getD false

-- Same quotation, independently selected changed grammar. The original
-- selected evidence refuses the changed source; even a separately certified
-- changed source cannot substitute an unmarked qualifier as legal conduct.
private def wrong (field : Lean.Name) (change : Row Label Bindings → Row Label Bindings) : Bool := (show Option Bool from do
  let db ← registry48
  let key := fixture.key `norms
  let s ← (db.atEdition key .enactedinitial).toOption
  let target ← (query s field).toOption
  let rows := s.record.tree.rows.set target.id (change target.node.row)
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && rows != s.record.tree.rows && !validate s s.record.site rows)
  let changed : Registry Edition := {db with record := fun k e => if k == key && e == .enactedinitial then .ok ⟨s.record.site,tree⟩ else db.record k e}
  let selected ← (changed.atEdition key .enactedinitial).toOption
  guard (validate selected s.record.site rows)
  let carrier ← (query selected `norms.carrier).toOption
  return (match carrier.cursor.predicateContentFor none with
    | .error _ => true
    | .ok frame => frame.nominalConduct.toOption.isNone) && (requirements selected).isNone).getD false
#guard wrong `norms.conductContent (fun row => {row with value := row.value.map (List.map fun b => {b with meaning := none})})
#guard wrong `norms.disclose (fun row => {row with grammar := {row.grammar with dependency := some .obj}})
end PredicativeNominalConduct
