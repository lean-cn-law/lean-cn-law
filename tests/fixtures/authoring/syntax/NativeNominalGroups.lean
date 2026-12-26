import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-nominal-group" titled "Native nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article groupFixture retained_from .enactedinitial where
  | S qualified source 1 "1"
    | NOUN as frames : (List SourceNominalFrame)
      | NOUN .adjunction .nmod
        | NOUN "owner" => model owner : ObjectId := ⟨"fixture.owner"⟩ => { explanation := "Owner." }
        | PART "of", { explanation := "Possessor.", value := .fromSyntax }
        , { description := "Owner of both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Qualification." }
        , { description := "Each is qualified.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second." }
#guard qualified.frames.map (·.head) == [qualified.rights, qualified.interests]
#guard qualified.frames.all (fun frame => (frame.modifierAt? .nmod).map (·.value) == some qualified.owner && (frame.modifierAt? .amod).map (·.value) == some qualified.lawful)
#guard qualified.frames.all (fun frame => frame.directQualifications.all (fun edge => edge.governed.source == frame.headBinding.source))
#guard qualified.frames.map (fun frame => frame.headBinding.source.toList) == [[0,2,0],[0,2,2]]
#guard qualified.frames.all (fun frame => (frame.modifierAt? .nmod).map (·.source.toList) == some [0,0,0] && (frame.modifierAt? .amod).map (·.source.toList) == some [0,1,0])
#guard (qualified.syntax.nominalFrameFor? ``qualified.frames).isNone
#guard
  let tree : ClauseTree ReviewTypeBinding := qualified.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nmod then node.withDependency .obj else node
  tree.components.map (·.text) == qualified.syntax.components.map (·.text) &&
    (tree.nominalProjectFor? (Value := List SourceNominalFrame) ``qualified.frames).isNone
end NativeNominalGroup

namespace NativeNominalVersionGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "nominal-version-geometry" titled "Nominal version geometry" where
  enacted ("initial", 20260101)
  amended ("second", 20270101)
  amended ("third", 20280101)
formalized_article fixture retained_from .enactedinitial where
  | S versioned source 1 "1"
      ({ conclusion := "Protection", scopeNote := "Actual categories", value := some frames })
    | NOUN "state" .nsubj => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual actor." }
    | VERB "protect" => model protect : ObjectId := ⟨"fixture.protect"⟩ => { explanation := "Actual action." }
    | NOUN .obj as frames : (List SourceNominalFrame)
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN as first
            | ADJ "individual" .amod => model firstKind : ObjectId := ⟨"fixture.individual"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model firstHead : ObjectId := ⟨"fixture.firstHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedsecond as second
            | PUNCT ","
            | ADJ "private" .amod => model secondKind : ObjectId := ⟨"fixture.private"⟩ => { explanation := "Independent category." }
            | NOUN "economy" => model secondHead : ObjectId := ⟨"fixture.secondHead"⟩ => { explanation := "Category head." }
          | NOUN .conj retained_from .amendedthird
            | PART "other", { explanation := "Open category.", value := .fromSyntax }
            | NOUN as third
              | ADJ "non-public" .amod => model thirdKind : ObjectId := ⟨"fixture.nonpublic"⟩ => { explanation := "Independent category." }
              | NOUN "economy" => model thirdHead : ObjectId := ⟨"fixture.thirdHead"⟩ => { explanation := "Category head." }
        | PART "of", { explanation := "Ownership.", value := .fromSyntax }
        , { description := "Classes apply to both.", adjunctDistribution := .distributive }
      | ADJ .adjunction .amod
        | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual qualification." }
        , { description := "Each object must be lawful.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First object." }
        | CCONJ "and"
        | NOUN "interests" .conj => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "Second object." }
private def categories (edition : Edition) : List ObjectId :=
  [versioned.firstHead] ++ (if edition == .enactedinitial then [] else [versioned.secondHead]) ++
    (if edition == .amendedthird then [versioned.thirdHead] else [])
#guard [Edition.enactedinitial, .amendedsecond, .amendedthird].all fun edition =>
  (versioned.modelAt edition).any fun model =>
    model.expected.map (·.head) == [versioned.rights, versioned.interests] &&
    model.expected.all (fun frame => (frame.directQualifications.filter (·.role == .nmod)).map (·.modifier.value) == categories edition &&
      (frame.modifierAt? .amod).map (·.value) == some versioned.lawful &&
      frame.directQualifications.all (fun edge => edge.governed.source == frame.headBinding.source))
#guard [Edition.enactedinitial, .amendedsecond, .amendedthird].all fun edition =>
  (versioned.retainedSyntax edition).join.any fun original =>
    let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.dependency == some .amod && label.cat.fields.isEmpty && !children.isEmpty then node.withDependency .obj else node
    changed.components.map (·.text) == original.components.map (·.text) &&
    (versioned.retainedSource.evaluate edition changed).isNone
#guard (versioned.retainedSyntax .amendedthird).join.any fun tree =>
  (versioned.retainedSource.evaluate .enactedinitial tree).isNone
end NativeNominalVersionGeometry