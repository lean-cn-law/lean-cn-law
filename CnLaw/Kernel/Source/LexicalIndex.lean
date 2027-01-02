import CnLaw.Kernel.Interpretation.Model
import Lean.Data.Json

/-! AI: Discovery metadata is independent of legal application and interpretation. -/
namespace CnLaw.Lexical
open Lean

structure Definition where
  declaration : Name
  pinyin : String
  english : String
  chinese : String
  kind : String

/-- AI: A typed binding can expose its registered vocabulary entry. Spelling alone
does not determine the binding. -/
class Identity (Object : Type u) where
  definition : Object → Option Definition

instance (priority := low) : Identity (Object : Type u) := ⟨fun _ => none⟩

instance [Identity Key] : Identity (CnLaw.LegalModel.TemporalConcept Key) :=
  ⟨fun object => Identity.definition object.id⟩

def Definition.toJson (entry : Definition) : Json :=
  Json.mkObj [("definition", Lean.toJson (toString entry.declaration)), ("pinyin", Lean.toJson entry.pinyin),
    ("english", Lean.toJson entry.english), ("chinese", Lean.toJson entry.chinese), ("kind", Lean.toJson entry.kind)]

end CnLaw.Lexical
