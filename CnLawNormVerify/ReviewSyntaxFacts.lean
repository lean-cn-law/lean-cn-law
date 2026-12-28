import Lean
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

/-! Optional review-export projection. No presentation language or legal
inference is defined here; the existing realized tree owns the geometry. -/
namespace CnLawNormVerify.ReviewSyntaxFacts

open Lean CnLaw.Syntax

private def shape (tree : Tree) : Json :=
  tree.fold fun label children =>
    match label with
    | .terminal _ text => toJson #["token", text]
    | _ => .arr #[.str "phrase", .arr children.toArray]

private def fact (kind : String) (path : List Nat)
    (targets : List (List Nat) := []) (mode : Option String := none) : Json :=
  Json.mkObj [("kind", toJson kind), ("path", toJson path),
    ("targets", toJson targets), ("mode", toJson mode)]

private def dependencyCode : UD.DepRel → String
  | .acl => "acl"
  | .advcl => "advcl"
  | .advmod => "advmod"
  | .amod => "amod"
  | .appos => "appos"
  | .aux => "aux"
  | .case => "case"
  | .cc => "cc"
  | .ccomp => "ccomp"
  | .clf => "clf"
  | .compound => "compound"
  | .conj => "conj"
  | .cop => "cop"
  | .csubj => "csubj"
  | .dep => "dep"
  | .det => "det"
  | .discourse => "discourse"
  | .dislocated => "dislocated"
  | .expl => "expl"
  | .fixed => "fixed"
  | .flat => "flat"
  | .goeswith => "goeswith"
  | .iobj => "iobj"
  | .list => "list"
  | .mark => "mark"
  | .nmod => "nmod"
  | .nsubj => "nsubj"
  | .nummod => "nummod"
  | .obj => "obj"
  | .obl => "obl"
  | .orphan => "orphan"
  | .parataxis => "parataxis"
  | .punct => "punct"
  | .reparandum => "reparandum"
  | .root => "root"
  | .vocative => "vocative"
  | .xcomp => "xcomp"

private def distributionCode : AdjunctDistribution → String
  | .distributive => "distributive"
  | .collective => "collective"
  | .unresolved => "unresolved"

/-- Checked coordination and attachment paths, and native UD label codes.
No normative modality is reconstructed from a display note or a lexical token. -/
def facts (tree : Tree) : List Json :=
  let localFacts := tree.positionedSubtrees.flatMap fun (path, node) =>
    let here := path.toList
    let coordination := (Tree.coordinationLayout? node).toList.map fun layout =>
      fact "coordination" here (layout.members.map (fun i => here ++ [i]))
    let dependency := node.value.cat.dependency.toList.map fun rel =>
      fact "dependency" here [] (some (dependencyCode rel))
    coordination ++ dependency
  localFacts ++ tree.sharedAdjunctAttachments.map fun edge =>
    fact "sharedAdjunct" edge.source [edge.target] (some (distributionCode edge.distribution))

/-- Attach this object as grammarReview in the existing selected syntax row.
An unregistered or mismatched realized source emits nothing. The workbench
source/edition, exact quotation and native shape must match before rendering. -/
def bundle? (row : SentenceProjection) : Option Json := do
  let key ← row.source.provision.registeredKey?
  guard (String.join row.tree.tokens == row.source.quotation)
  return Json.mkObj [
    ("sourceKey", toJson key),
    ("quotation", toJson row.source.quotation),
    ("shape", shape row.tree),
    ("facts", toJson (facts row.tree))]

end CnLawNormVerify.ReviewSyntaxFacts
