import CnLaw.Kernel.Syntax.Tree.Static

namespace CnLawNormVerify.GeometryRegression
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static

/-- A warning carries the candidate lexical interval and a previously checked
constituent whose direct distinction that leaf now hides. Offsets refer only to
actual selected legal quotation characters, not author-language source code. -/
structure Finding where
  first : Nat
  stop : Nat
  priorFirst : Nat
  priorStop : Nat
  deriving DecidableEq, Repr

/-- A distinction is proven by an independent typed payload or an actual
syntactic edge, not word count, spelling, writing system, or the mere existence
of a model on the parent. Flat/fixed/compound form alone is not evidence of a
separate interpretation; an independently represented child still is. -/
private def independent (row : Row Label Bindings) : Bool :=
  row.value.any (fun xs => xs.any fun x =>
    x.identity.isSome || x.referent.isSome || x.meaning.isSome) ||
  !row.grammar.references.isEmpty || !row.exports.isEmpty || row.input.isSome || row.group.isSome ||
  row.grammar.dependency.any (fun rel =>
    [UD.DepRel.amod,.nmod,.det,.nummod,.acl,.advcl,.obj,.iobj,.nsubj,.csubj,
      .ccomp,.xcomp,.obl,.aux,.cop,.case,.mark,.conj,.cc,.appos,.advmod,.clf].contains rel)

private def meaningfulBranch (index : Index Label Bindings) (node : Occurrence Label Bindings) : Bool := Id.run do
  let some children := node.children.mapM (fun id => index.nodes[id]?) | return false
  -- Punctuation alone does not manufacture two linguistic words. An independently
  -- represented punctuation role elsewhere is still audited by existing gates.
  let linguistic := children.filter (fun child => child.row.grammar.category != .lex .PUNCT)
  return linguistic.length > 1 && linguistic.any (fun child => independent child.row)

/-- Each selected source already has an independent pin and certified tree.
Only the same physical registered instrument, edition, address and exact full
quotation may be compared. A declaration rename does not change this identity;
changed source or another edition supplies no prior evidence and returns none. -/
def comparable {E F : Type} {before : Registry E} {after : Registry F}
    {k l : ProvisionId} (old : Selected before k) (new : Selected after l) : Bool :=
  old.ref == new.ref && old.record.site.source == new.record.site.source &&
    old.record.site.address == new.record.site.address &&
    old.record.site.position.path == new.record.site.position.path

/-- An additive strict regression check over the existing selected indexes.
It never rebuilds trees or enumerates editions. Each old checked constituent
is mapped to the candidate leaf at its start using the ordered leaf column.
The first proven hidden branch per leaf is reported; unproven subdivisions of
an atomic term are not treated as a collapse. `none` is incomparable/unknown,
not a passed comparison and not a semantic or style exemption. -/
def regressions {E F : Type} {before : Registry E} {after : Registry F}
    {k l : ProvisionId} (old : Selected before k) (new : Selected after l) : Option (List Finding) := Id.run do
  unless comparable old new do return none
  let prior := old.record.tree.index
  let current := new.record.tree.index
  let mut leaves : Std.TreeMap Nat Nat := {}
  for leaf in current.nodes do
    if let .token _ := leaf.row.shape then
      leaves := leaves.insert leaf.first leaf.stop
  let mut findings : Std.TreeMap Nat Finding := {}
  for node in prior.nodes do
    if meaningfulBranch prior node then
      if let some (first,stop) := leaves.getEntryLE? node.first then
        if node.stop ≤ stop && !(findings.contains first) then
          findings := findings.insert first ⟨first,stop,node.first,node.stop⟩
  return some (findings.toList.map Prod.snd)

end CnLawNormVerify.GeometryRegression
