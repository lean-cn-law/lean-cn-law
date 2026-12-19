import CnLaw.Syntax.Article

/-! AI: Transport an existing compiled projection, with no handwritten token list or edges.
The Linglib-only consumer reads the resulting data, not this project's dependencies. -/
namespace LinglibPilot
open Lean CnLaw.Syntax CnLaw.LawSource

structure WireNode where
  parent : Option Nat
  word : Option String
  syntaxCategory : Option String
  phraseKind : Option String
  deriving ToJson

/-- AI: Wire labels come from the Linglib category and phrase kind already on
the compiled node, never from a manually authored review category. -/
private def syntaxCategory (c : ReviewCategory) :
    Option String :=
  match c.linguistic with
  | some (.lex pos) => (reprStr pos).splitOn "." |>.getLast?
  | some .S => some "S"
  | none => none

mutual
  private def encodeTree (tree : Tree) (parent : Option Nat) (nodes : Array WireNode) :
      Array WireNode :=
    match tree with
    | RoseTree.node (.terminal c text) _ => nodes.push ⟨parent, some text, syntaxCategory c, none⟩
    | RoseTree.node label children =>
      let here := some nodes.size
      let phraseKind := match label with
        | .phrase _ .projection => some "projection"
        | .phrase _ .adjunction => some "adjunction"
        | _ => none
      encodeChildren children here (nodes.push ⟨parent, none, syntaxCategory label.cat, phraseKind⟩)
  private def encodeChildren (trees : List Tree) (parent : Option Nat) (nodes : Array WireNode) :
      Array WireNode :=
    match trees with
    | [] => nodes
    | first :: rest => encodeChildren rest parent (encodeTree first parent nodes)
end

private def encodeSentence (row : SentenceProjection) : Json :=
  let p := row.source.provision
  let (law, registration, pendingTitle) := match p.law with
    | .registered id => (id, "registered", none)
    | .pending key title => (key, "pending", some title)
  Json.mkObj [("law", toJson law), ("registration", toJson registration),
    ("pendingTitle", toJson (pendingTitle : Option String)), ("edition", toJson p.edition), ("article", toJson p.article.key),
    ("paragraph", toJson p.paragraph), ("key", toJson row.key.toString),
    ("legacyDeclarationKey", toJson row.legacyDeclarationKey.toString),
    ("quotation", toJson row.source.quotation), ("nodes", toJson (encodeTree row.tree none #[]))]

def dumpCompiledSyntax (projection : ArticleProjection) : IO Unit :=
  IO.println (Json.arr (projection.sentences.toArray.map encodeSentence)).compress

end LinglibPilot
