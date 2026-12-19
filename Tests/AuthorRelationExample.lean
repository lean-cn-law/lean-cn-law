import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.TemporalQuery

/-! Executable example for the author guide. The rule and sources are synthetic. -/
namespace CnLaw.AuthorRelationExample

open CnLaw.Organization CnLaw.LegalModel CnLaw.Objects CnLaw.TemporalValidity

edition_family for registered "fixture-author-relation" titled "作者建模示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  | S acceptApplication source 1 "1"
    | VERB
      | S
        | NOUN "凭证"
        | ADJ "齐备"
        | CCONJ "且"
        | ADP "在"
        | NOUN "有效期"
        | NOUN "内"
      | PUNCT "，"
      | S
        | NOUN "机关" =>
            model_word root_field office : ObjectId := ⟨"example.office"⟩ =>
              { explanation := "", value := .term office }
        | VERB "受理" =>
            model_word root_field process : ObjectId := ⟨"example.process"⟩ =>
              { explanation := "", value := .term process }
        | NOUN "申请" =>
            model_word root_field application : ObjectId := ⟨"example.application"⟩ =>
              { explanation := "", value := .term application }
        , { description := "绑定受理的主体、行为和对象，不认定实际已发生。"
            formalization := fun node =>
              model_phrase scope : (Instant : Type) → EditionClock Instant →
                TemporalRelation Instant ObjectId ObjectId ObjectId :=
                (fun _ clock => ⟨office, process, application,
                  ⟨fun instant => exampleArticle.retainedWindow.statusAtInstant
                    clock instant == .inForce⟩, .interpreted acceptApplication.reading, true⟩) => node }
      , { description := "把齐备和在有效期内都作为受理条件。"
          formalization := fun node =>
            model_phrase root_field conditions : FactStatus → FactStatus → FactStatus :=
              FactStatus.and => node }
    | PUNCT "。"

#guard acceptApplication.model.quotation == "凭证齐备且在有效期内，机关受理申请。"
#guard acceptApplication.model.expected.conditions .established .established == .established
#guard acceptApplication.model.expected.conditions .negated .established == .negated
#guard acceptApplication.model.expected.conditions .established .negated == .negated
#guard acceptApplication.model.expected.conditions .established .undetermined == .undetermined
#guard acceptApplication.model.expected.conditions .undetermined .established == .undetermined

-- Bind the three coordinates in one query. The clock is provided by the caller.
private def query (who action what : ObjectId) (inside : Bool) : Option Bool :=
  let scope := acceptApplication.scope Bool ⟨fun t => if t then 20200101 else 20191231⟩
  TemporalRelation.uniqueTruthAt [scope] (fun _ _ => true) who action what inside

#guard query acceptApplication.office acceptApplication.process acceptApplication.application true == some true
#guard query ⟨"other.office"⟩ acceptApplication.process acceptApplication.application true == none
#guard query acceptApplication.office ⟨"other.action"⟩ acceptApplication.application true == none
#guard query acceptApplication.office acceptApplication.process ⟨"other.object"⟩ true == none
#guard query acceptApplication.office acceptApplication.process acceptApplication.application false == none

/-- Check the actual query, not just the condition function or the annotation.
None means the coordinates or legal window do not match this rule. -/
private def acceptance (who : ObjectId) (inside : Bool)
    (ready valid : FactStatus) : Option FactStatus := do
  let applies ← query who ⟨"example.process"⟩ ⟨"example.application"⟩ inside
  if applies then some (acceptApplication.model.expected.conditions ready valid) else none

-- The expected results are written from the sentence, not from the model.
#guard acceptance ⟨"example.office"⟩ true .established .established == some .established
#guard acceptance ⟨"example.office"⟩ true .negated .established == some .negated
#guard acceptance ⟨"example.office"⟩ true .established .negated == some .negated
#guard acceptance ⟨"example.office"⟩ true .undetermined .established == some .undetermined
#guard acceptance ⟨"example.office"⟩ true .established .undetermined == some .undetermined
#guard acceptance ⟨"other.office"⟩ true .established .established == none
#guard acceptance ⟨"example.office"⟩ false .established .established == none

end CnLaw.AuthorRelationExample
