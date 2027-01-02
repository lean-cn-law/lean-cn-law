import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace StaticEnum
open CnLaw CnLaw.Syntax.Static

edition_family for registered "fixture-enum" titled "Synthetic evidence" where
  enacted ("2000-01-01", 20000101)
  amended ("2001-01-01", 20010101)

@[legal_model, legal_action] inductive Act where
  | old | current | unbound | sameIdentity
  deriving DecidableEq

instance : Encode Act where
  encode n a := ⟨some n, some ⟨match a with
    | .old => "old" | .current => "current" | .unbound => "unbound" | .sameIdentity => "old"⟩, none, none⟩

def unused := Act.unbound

formalized_article sample retained_from .enacted2000 where
  | S authority source 1 "2"
    | PROPN "甲" .nsubj as issuer
    | VERB
      | NOUN
        | NOUN "乙" => model power : NKind := .power => { explanation := "赋权" }
      | VERB as items
        | VERB source "2[1].1"
          | VERB "丙" as action
  | S exampleSentence source 1 "1"
    | VERB retained_from .enacted2000 through .enacted2000
      | VERB "甲" => model prior : Act := .old => { explanation := "前版" }
    | VERB retained_from .amended2001
      | VERB "甲" => model later : Act := .current => { explanation := "后版" }

end StaticEnum
