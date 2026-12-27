import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.LegalModel

edition_family for registered "fixture.alias-availability" titled "Alias availability" where
  enacted ("initial", 20000101)
  amended ("middle", 20010101)
  amended ("current", 20020101)

formalized_article exampleLaw retained_from .enactedinitial where
  | S later source 7 "1" retained_from .amendedmiddle
    | NOUN "later" => model termValue : String := "shared" =>
      { explanation := "A later term.", value := .term termValue }
    | PUNCT "."
  | S earlier source 7 "2"
    | NOUN "earlier" => model aliasValue := later.termValue =>
      { explanation := "Original wording remains in force.", value := .term aliasValue }
    | PUNCT "."

-- An actual local occurrence remains when the implementation-level value
-- alias has no printed target in the selected edition.
#guard (earlier.aliasValue.queryAt .enactedinitial).any fun query =>
  query.reference.isNone && query.value == "shared" &&
    query.reading.source.quotation == "earlier."
#guard (later.termValue.queryAt .enactedinitial).isNone
-- In both subsequent editions the genuine target occurrence is retained.
#guard [Edition.amendedmiddle, .amendedcurrent].all fun edition =>
  (earlier.aliasValue.queryAt edition).any fun query =>
    query.reading.source.quotation == "earlier." &&
    (later.termValue.queryAt edition).any fun target =>
      query.reference.any fun origin =>
        origin.name == target.name &&
        origin.reading.source == target.reading.source &&
        origin.value == target.value
