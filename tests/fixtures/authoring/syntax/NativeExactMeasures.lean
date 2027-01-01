import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace ExactMeasuresFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open AuthoringFixtureSupport (singleArchive edited)
open CnLaw.Quantitative CnLaw.Syntax.Static
edition_family for registered "exact-measures-fixture" titled "Source exact measures" where
  enacted ("initial", 20260101)
formalized_article test retained_from .enactedinitial where
  | S rule source 1 "1"
    | NOUN "authority" .nsubj => model holder : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Holder." }
    | VERB as setTerm
      | VERB "sets" => model set : ObjectId := ⟨"fixture.set"⟩ => { explanation := "Actual setting." }
      | NOUN .obj
        | NOUN
          | NOUN "term" => model term : ObjectId := ⟨"fixture.term"⟩ => { explanation := "First legal quantity." }
          | NOUN .nmod
            | NUM "five" .nummod => model five : Nat := 5 => { explanation := "Stated magnitude." }
            | NOUN "years" => model years : CnLaw.Quantitative.Unit := .calendarYear => { explanation := "Stated unit." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN "notice" => model notice : ObjectId := ⟨"fixture.notice"⟩ => { explanation := "Second legal quantity." }
          | NOUN .nmod
            | NUM "five" .nummod => model noticeFive : Nat := 5 => { explanation := "Independent magnitude." }
            | NOUN "days" => model noticeDays : CnLaw.Quantitative.Unit := .calendarDay => { explanation := "Independent unit." }

private def key := test.key `rule
private def corpus := singleArchive [test] editionFamily.reference? [.enactedinitial] key
  "authoritysetstermfiveyearsandnoticefivedays"

private def measures {db : Registry Edition} (s : Selected db key) :
    Option (List (List (Measure s))) := do
  let f ← (query s `rule.setTerm).toOption
  let obj ← f.cursor.role .obj
  let entries ← obj.nominalSelections.toOption
  entries.mapM fun entry =>
    entry.dependents.mapM fun part => part.measure.toOption

private def check (which : Nat) : Bool := (show Option Bool from do
  let db ← corpus
  let s ← (db.atEdition key .enactedinitial).toOption
  let [[a],[b]] ← measures s | none
  if which == 0 then
    return [(a.amount,a.scale),(b.amount,b.scale)] == [(5,.calendarYear),(5,.calendarDay)]
  if which == 1 then
    return a.number.id != b.number.id && a.unit.id != b.unit.id &&
      a.number.node.row.names.contains `rule.five && b.number.node.row.names.contains `rule.noticeFive
  let bad ← edited s fun row =>
    if which == 2 && row.names.contains `rule.five then
      {row with grammar := {row.grammar with dependency := some .amod}}
    else if which == 3 && row.names.contains `rule.years then
      {row with value := row.value.map (List.map fun p => {p with meaning := none})}
    else row
  let changed ← (bad.atEdition key .enactedinitial).toOption
  return changed.record.tree.index.text == s.record.tree.index.text && (measures changed).isNone).getD false
#guard check 0
#guard check 1
#guard check 2
#guard check 3

-- Same quantity, two actual lexical comparison markers and one exact
-- subunit proposal. No rounded integer-unit approximation.
formalized_article boundedTest retained_from .enactedinitial where
  | S bounded source 2 "1"
    | VERB as levy
      | VERB "sets " => model set : ObjectId := ⟨"fixture.set"⟩
      | NOUN .obj
        | NUM .nummod
          | NUM
            | NUM "five " .nummod => model low : Nat := 5
            | NOUN "yuan " => model lowUnit : CnLaw.Quantitative.Unit := .yuan
          | ADJ "minimum " => model lower : NumericComparison true true := .ge
        | NUM .nummod
          | NUM
            | NUM "ten " .nummod => model high : Nat := 10
            | NOUN "yuan " => model highUnit : CnLaw.Quantitative.Unit := .yuan
          | ADJ "maximum " => model upper : NumericComparison true true := .le
        | NOUN "fee" => model fee : ObjectId := ⟨"fixture.fee"⟩

private def boundedKey := boundedTest.key `bounded
private def boundedCorpus := AuthoringFixtureSupport.archive [boundedTest] editionFamily.reference? [.enactedinitial] fun key _ =>
  if key == boundedKey then some (2,"1","sets five yuan minimum ten yuan maximum fee") else none

private def rangeAt {db : Registry Edition} (s : Selected db boundedKey) : Option (BoundedQuantity s) := do
  let levy ← (query s `bounded.levy).toOption
  let object ← levy.cursor.role .obj
  object.boundedQuantity.toOption

#guard (show Option Bool from do
  let db ← boundedCorpus
  let s ← (db.atEdition boundedKey .enactedinitial).toOption
  let band ← rangeAt s
  let lower ← (query s `bounded.lower).toOption
  let upper ← (query s `bounded.upper).toOption
  let fee ← (query s `bounded.fee).toOption
  guard (band.lower.operator.id == lower.id && band.upper.operator.id == upper.id &&
    band.target.occurrence == fee.id && band.lower.limit.amount == 5 && band.upper.limit.amount == 10)
  let person : ObjectId := ⟨"hypothetical:person"⟩
  let key := band.demand (1 : Nat) person
  let sample := fun amount => (⟨amount,.yuan,100⟩ : ScaledMagnitude)
  let facts := [(key,sample 500)]
  guard ([499,500,501,1000,1001].map (fun amount => band.assess 1 person [(key,sample amount)]) ==
    [.negated,.established,.established,.established,.negated] &&
    band.assess 1 person [(key,⟨500,.calendarDay,100⟩)] == .undetermined &&
    band.assess 1 person [(key,⟨500,.yuan,0⟩)] == .undetermined &&
    band.assess 2 person facts == .undetermined &&
    band.assess 1 ⟨"hypothetical:other"⟩ facts == .undetermined &&
    band.assess 1 person [] == .undetermined &&
    band.assess 1 person (facts ++ facts) == .undetermined)
  let wrong ← edited s fun row =>
    if row.names.contains `bounded.highUnit then
      {row with value := row.value.map (List.map fun p => {p with meaning := some (.quantityUnit .calendarDay)})}
    else row
  let chosen ← (wrong.atEdition boundedKey .enactedinitial).toOption
  return chosen.record.tree.index.text == s.record.tree.index.text && (rangeAt chosen).isNone).getD false

end ExactMeasuresFixture
