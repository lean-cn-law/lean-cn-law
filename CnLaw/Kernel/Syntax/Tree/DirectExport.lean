import CnLaw.Kernel.Syntax.Tree.Static
namespace CnLaw.Syntax.Static

/-- Structural identity of a direct exported object at a named source and
edition. This is not a selected legal judgment: it uses the actual registered
edition's instrument, active source declaration, unique printed position and
existing realization, but does not authenticate corpus text or interpret a
citation or alias. Use the ordinary selected-source reader for that evidence.
Keeping this structural projection separate avoids reducing the whole
independent corpus to construct a stable compatibility identifier. -/
def Article.directExportIdentityAt {E : Type}
    (source : Article E Label Bindings) (reference : E → Option CnLaw.Edition.Reference)
    (edition : E) (owner : Lean.Name) (number : ArticleId)
    (address : LawSource.ArticlePosition) (term : Lean.Name) : Option Objects.ObjectId := do
  let ref ← reference edition
  guard (ref.instrument == source.instrument && !term.isAnonymous)
  let [sentence] := source.sentences.filter (·.owner == owner) | none
  let ordinal ← source.domain.ordinal? edition
  guard (source.scope.contains ordinal && sentence.scope.contains ordinal)
  let [(_,actualNumber)] := sentence.numbers.filter (fun row => row.1.contains ordinal) | none
  let [(_,actualAddress)] := sentence.addresses.filter (fun row => row.1.contains ordinal) | none
  guard (actualNumber == number && actualAddress == address)
  let rows ← (realize sentence.rows ordinal).toOption
  let name := owner ++ term
  let [row] := rows.filter (·.exports.contains name) | none
  guard ((row.exports.filter (· == name)).length == 1)
  let [bound] := (← row.value) | none
  guard (bound.referent.isNone && bound.meaning.isNone &&
    !row.grammar.references.any (fun link =>
      match link with | .exported _ | .alias .. => true | _ => false))
  bound.identity

end CnLaw.Syntax.Static
