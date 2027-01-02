import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Predication

/-! Synthetic source: embedded actors, shared content and local scope. -/
namespace AscribedActionBoundary
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

edition_family for registered "fixture-ascribed-actions" titled "Ascribed action boundary" where
  enacted ("2020-01-01", 20200101)

formalized_article examples retained_from .enacted2020 where
  | S explicitActor source 1 "1"
    | NOUN "H" .nsubj => model holder : ObjectId := ⟨"holder"⟩ => { explanation := "Synthetic source annotation." }
    | VERB
      | VERB "has" => model ascribes : NormativeAscription := .ascribes => { explanation := "Synthetic source annotation." }
      | NOUN .obj
        | S .adjunction .acl
          | NOUN "A" .nsubj => model actor : ObjectId := ⟨"actor"⟩ => { explanation := "Synthetic source annotation." }
          | VERB
            | VERB "V" => model action : ObjectId := ⟨"action"⟩ => { explanation := "Synthetic source annotation." }
            | NOUN "O" .obj => model target : ObjectId := ⟨"object"⟩ => { explanation := "Synthetic source annotation." }
        | NOUN "right" => model norm : NKind := .right => { explanation := "Synthetic source annotation." }
  | S unresolvedScope source 1 "2"
    | NOUN "H" .nsubj => model holder : ObjectId := ⟨"holder"⟩ => { explanation := "Synthetic source annotation." }
    | VERB
      | VERB "has" => model ascribes : NormativeAscription := .ascribes => { explanation := "Synthetic source annotation." }
      | NOUN .obj
        | VERB .adjunction .acl
          | ADP .adjunction .obl
            | ADP "by"
            | NOUN "law" .obl => model basis : ObjectId := ⟨"law"⟩ => { explanation := "Synthetic source annotation." }
          | VERB "X" => model first : ObjectId := ⟨"first"⟩ => { explanation := "Synthetic source annotation." }
          | CCONJ "and"
          | VERB "Y" .conj => model second : ObjectId := ⟨"second"⟩ => { explanation := "Synthetic source annotation." }
        | NOUN "duty" => model norm : NKind := .duty => { explanation := "Synthetic source annotation." }
  | S distributedScope source 1 "3"
    | NOUN "H" .nsubj => model holder : ObjectId := ⟨"holder"⟩ => { explanation := "Synthetic source annotation." }
    | VERB
      | VERB "has" => model ascribes : NormativeAscription := .ascribes => { explanation := "Synthetic source annotation." }
      | NOUN .obj
        | VERB .adjunction .acl
          | ADP .adjunction .obl
            | ADP "by"
            | NOUN "law" .obl => model basis : ObjectId := ⟨"law"⟩ => { explanation := "Synthetic source annotation." }
            , { description := "Shared actual modifier.", adjunctDistribution := .distributive }
          | VERB "X" => model first : ObjectId := ⟨"first"⟩ => { explanation := "Synthetic source annotation." }
          | CCONJ "and"
          | VERB "Y" .conj => model second : ObjectId := ⟨"second"⟩ => { explanation := "Synthetic source annotation." }
        | NOUN "duty" => model norm : NKind := .duty => { explanation := "Synthetic source annotation." }

private def check : Bool := Id.run do
  let ref := editionFamily.reference? .enacted2020
  let texts := [(examples.key `explicitActor,"1","HhasAVOright"),
    (examples.key `unresolvedScope,"2","HhasbylawXandYduty"),
    (examples.key `distributedScope,"3","HhasbylawXandYduty")]
  let pin := fun (key : ProvisionId) (_ : Edition) => do
    let r ← ref
    let [(_,p,q)] := texts.filter (·.1 == key) | none
    return (⟨key,⟨"fixture","digest",1,[← p.toNat?]⟩,.paragraph p,
      LawSource.SourceText.inEdition r 1 p q⟩ : Site)
  let .ok db := registry editionFamily.reference? (fun key _ => pin key Edition.enacted2020) pin [examples] | return false
  let .ok s := db.atEdition (examples.key `explicitActor) .enacted2020 | return false
  let .ok root := query s `explicitActor | return false
  let .ok action := query s `explicitActor.action | return false
  let .ok content := root.cursor.ascribedAction action.cursor | return false
  unless content.position.holder.identity == some ⟨"holder"⟩ &&
     content.subject.bind Cursor.identity == some ⟨"actor"⟩ &&
     content.object.bind Cursor.identity == some ⟨"object"⟩ && content.position.kind == .right do return false
  let .ok s := db.atEdition (examples.key `unresolvedScope) .enacted2020 | return false
  let .ok root := query s `unresolvedScope | return false
  let .ok x := query s `unresolvedScope.first | return false
  let .ok y := query s `unresolvedScope.second | return false
  unless (root.cursor.ascribedAction x.cursor).toOption.isNone && (root.cursor.ascribedAction y.cursor).toOption.isNone do return false
  let .ok s := db.atEdition (examples.key `distributedScope) .enacted2020 | return false
  let .ok root := query s `distributedScope | return false
  let .ok x := query s `distributedScope.first | return false
  let .ok y := query s `distributedScope.second | return false
  let .ok first := root.cursor.ascribedAction x.cursor | return false
  let .ok second := root.cursor.ascribedAction y.cursor | return false
  return first.subject.isNone && second.subject.isNone && first.object.isNone && second.object.isNone &&
    first.modifiers.map (·.spelling) == ["bylaw"] && second.modifiers.map (·.spelling) == ["bylaw"] &&
    first.modifiers.map (·.id) == second.modifiers.map (·.id) && first.predicate.id != second.predicate.id
#guard check
end AscribedActionBoundary
