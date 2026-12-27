import CnLaw.Kernel.Syntax.Reference.Terminology
import CnLaw.Kernel.Syntax.Reference.PredicativeReference
import CnLaw.Kernel.Normative.Effect
import CnLaw.Kernel.Quantitative.QuantityCriteria
import Linglib.Semantics.ArgumentStructure.EntailmentProfile.ThetaRole

namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: The semantic domain is registered with the type, not restated at each source node.
This is distinct from both the phrase's syntactic role and the shape of the projected model. -/
inductive ReviewForm where
  | set | qualifier | relation | propertyCategory
  deriving DecidableEq

def ReviewForm.labels : ReviewForm → String × String
  | .set => ("集合", "Set")
  | .qualifier => ("限定条件", "Qualifier")
  | .relation => ("关系", "Relation")
  | .propertyCategory => ("属性类别", "Property category")

class ReviewDomain (Object : Type) where
  key : String
  label : String
  labelEn : String
  form : Option ReviewForm := none

/-- AI: Bind the noun's actual object and derive its display domain. -/
def classifiedComponent [domain : ReviewDomain Object] (text explanation : String)
    (object : Object) (model : Object → Component)
    (facets : List ReviewScopeFacet := []) (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) :
    SourceComponent Component :=
  ⟨text, domain.key, explanation, model object, facets, ai⟩

/-- A legal relation's identity, participant role or attribute is a
semantic annotation of its actual source node. These keys are independent
of linguistic dependencies: a grammatical subject need not be an actor. -/
inductive SourceRelationSlot where
  | identity
  | participant (role : CnLaw.Objects.ObjectId)
  | attribute (key : CnLaw.Objects.ObjectId)
  deriving BEq

/-- A value of a recognized, independent legal semantic type. This is
not an ObjectId or a grammatical role; the source binding carries the
actual typed value without relying on a declaration's spelling. -/
inductive SourceAtomicMeaning where
  | quantifier (value : ScopeQuantifier)
  | quantity (value : CnLaw.Semantics.ComparisonConditions.QuantityCriterion)
  | quantityMagnitude (value : Nat)
  | quantityUnit (value : CnLaw.Semantics.ComparisonConditions.Unit)
  | relationalEffect (kind : CnLaw.NKind) (distribution : Option ScopeQuantifier)
  | modality (value : CnLaw.NKind)
  | ascription (value : CnLaw.NormativeAscription)
  | legalBasis (value : CnLaw.NormativeBasis)
  | normativeTrigger (value : CnLaw.NormativeTrigger)
  -- The lexical predication determines its understood participant role;
  -- a grammatical subject is not automatically the agent.
  | participantRole (value : ArgumentStructure.ThetaRole)
  | enumerationExtent (value : CnLaw.Interpretation.EnumerationExtent)
  | appositionReading (value : CnLaw.Interpretation.AppositionReading)
  | predicativeContent (value : CnLaw.PredicativeNominalContent)
  | referentConstraint (value : ReferentConstraint)
  | numericComparison (value : CnLaw.NumericComparison true true)
  deriving BEq

/-- A relational norm can carry its actual quantifier without erasing its
independent legal interpretation or duplicating a semantic source node. -/
def SourceAtomicMeaning.quantifier? : SourceAtomicMeaning → Option ScopeQuantifier
  | .quantifier value => some value
  | .relationalEffect _ distribution => distribution
  | _ => none

/-- An actual typed source model can carry a stable legal object identity
or an independently typed referent, including a category. An unbound name
or arbitrary object key never manufactures either kind of referent. -/
structure SourcePayloadBinding where
  declaration : Option Lean.Name
  identity : Option CnLaw.Objects.ObjectId
  referent : Option CnLaw.Objects.ObjectRef
  meaning : Option SourceAtomicMeaning := none
  deriving BEq

/-- Only a selected native label change authorizes an edition-local change
of the immediate parent role used by a shared lexical anchor. The original
anchor stays attached to the same child, and the actual selected role is
independently checked, not inferred from its spelling. -/
structure RetainedRoleSelection where
  original : PhraseKind
  selected : PhraseKind
  deriving BEq

/-- AI: Review policies and terminology belong to a node's category metadata.
Neither is a constituent, and adding either must not shift Linglib positions. -/
structure ClauseCategory (Component : Type u) where
  linguistic : Option PhraseStructure.Cat := none
  dependency : Option UD.DepRel := none
  kind : Option PhraseKind := none
  retainedRole : Option RetainedRoleSelection := none
  conditionGrouping : Option ConditionGrouping := none
  conditionInput : Option Lean.Name := none
  /-- A generated edge, not a copy of the subject's condition or its value. -/
  conditionSubject : Option Lean.Name := none
  /-- The actual ObjectId model owned by this named source node.
  A bound value is not an assertion of reference, membership, or a condition.
  Each query derives its role from the realized syntax tree. -/
  payloads : List SourcePayloadBinding := []
  relationSlot : Option SourceRelationSlot := none
  note : Option PhraseReview := none
  link : Option (Clause.Linking × Option Nat × Option Nat) := none
  tokenLayout : Layout := .token
  anchor : Option Anchor := none
  fields : List Lean.Name := []
  references : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => []
  terms : List (Terminology.TermId × Bool × List Terminology.Offer) := []
  termParts : List (Terminology.TermId × List String) := []
  interpretationSources : List Terminology.TermId := []
  ownedOrganization : Option (String × Lean.Name) := none
  lexicalTerm : Option CnLaw.Lexical.Definition := none
  reviews : List ((CnLaw.LawSource.SourceText → SourceComponent Component →
    Option (SourceComponent Component)) × (CnLaw.LawSource.SourceText → List ArticleSubreading)) := []

/-- Object identity and referent are projections of the same named
payload registry. Keep ambiguity distinct from an empty source. -/
def ClauseCategory.objectBindings (category : ClauseCategory Component) :
    List (Lean.Name × CnLaw.Objects.ObjectId) :=
  category.payloads.filterMap fun bound => do
    let name ← bound.declaration
    let value ← bound.identity
    return (name, value)

def ClauseCategory.objectBinding (category : ClauseCategory Component) :
    Option (Lean.Name × CnLaw.Objects.ObjectId) :=
  match category.objectBindings with
  | [value] => some value
  | _ => none

/-- A condition selects its exact declaration at this occurrence. A local
marker is the lexical binder name declared on the same node, never a
search through neighbouring nodes or through a different declaration. -/
def ClauseCategory.ownsConditionDeclaration (category : ClauseCategory Component)
    (declaration : Lean.Name) : Bool :=
  category.conditionInput.any fun key =>
    key == declaration || match key, declaration with
      | .str .anonymous localName, .str _ declaredName => localName == declaredName
      | _, _ => false

/-- The condition identity is a projection of the registered typed source
payload, not an independently stored copy. An ambiguous or untyped binding
cannot establish a condition's object. -/
def ClauseCategory.conditionObject (category : ClauseCategory Component) :
    Option CnLaw.Objects.ObjectId := do
  let [binding] := category.payloads.filter (fun payload =>
    payload.declaration.any category.ownsConditionDeclaration) | none
  binding.identity

def ClauseCategory.objectReferent (category : ClauseCategory Component) :
    Option CnLaw.Objects.ObjectRef :=
  match (category.payloads.filterMap (·.referent)).eraseDups with
  | [value] => some value
  | _ => none

/-- AI: A category label that can be used directly in Linglib's `ltree%`. -/
def ClauseCategory.coordination : ClauseCategory Component :=
  { kind := some .coordination }

def ClauseCategory.sentence : ClauseCategory Component := { kind := some .sentence }
def ClauseCategory.predicate : ClauseCategory Component := { kind := some .predicate }
def ClauseCategory.modifier : ClauseCategory Component := { kind := some .modifier }
def ClauseCategory.nominal : ClauseCategory Component := { kind := some .nominal }

/-- AI: Forward Linglib's clause and lexical categories; law-specific metadata
does not define a parallel set of parts of speech. -/
def ClauseCategory.S : ClauseCategory Component :=
  { linguistic := some .S, kind := some .sentence }

def ClauseCategory.N : ClauseCategory Component :=
  { linguistic := some .N, kind := some .nominal }

def ClauseCategory.V : ClauseCategory Component :=
  { linguistic := some .V, kind := some .predicate }


/-- AI: The authored tree is a Linglib constituency tree. Its yield is the
single ordered sequence of typed statute tokens. -/
abbrev ClauseTree (Component : Type u) :=
  PhraseStructure.Tree (ClauseCategory Component) (SourceComponent Component)

/-- Source coordinates of a declared syntax alternative, derived from
the actual tree rather than re-entered as words by the author. -/
structure SyntaxCandidateOrigin where
  key : Lean.Name
  host : Nat × Nat
  modifiers : List (List (Nat × Nat))
  fromTargets : List (Nat × Nat)
  target : Nat × Nat
  hostPath : GornAddress
  modifierPaths : List (List GornAddress)
  fromTargetPaths : List GornAddress
  targetPath : GornAddress
  deriving BEq, DecidableEq

/-- The typed, selected source of a directly referenced payload.
The citing occurrence is kept on the query itself; the reference path
records intermediate declarations, not just the terminal spelling. -/
structure SourceQueryReference (Component : Type u) (Value : Type) where
  tree : ClauseTree Component
  reading : ConceptReading
  name : Lean.Name
  value : Value
  syntaxOrigins : Option (List SyntaxCandidateOrigin)
  path : List (Lean.Name × ConceptReading)
  selectedProvision : Option LawSource.Provision := some reading.source.provision

/-- A query entry for a named source payload, not another sentence field.
Its model and attachment evidence are derived from the realized source. -/
structure SourceQuery (Component : Type u) (Value : Type) where
  tree : ClauseTree Component
  reading : ConceptReading
  name : Lean.Name
  value : Value
  syntaxOrigins : Option (List SyntaxCandidateOrigin) := none
  reference : Option (SourceQueryReference Component Value) := none
  /-- The provision retained by the actual source selector. Replacing a
  reading cannot change this independently of a new source selection. -/
  selectedProvision : Option LawSource.Provision := some reading.source.provision

def SourceQuery.hasSelectedProvision (query : SourceQuery Component Value) : Bool :=
  query.selectedProvision == some query.reading.source.provision

/-- A direct reference keeps the citing source and the referenced typed
source. Alias chains resolve to the actual semantic declaration. -/
def SourceQuery.withReference (citing target : SourceQuery Component Value) : SourceQuery Component Value :=
  { citing with reference := some (match target.reference with
    | some origin => { origin with
        path := (target.name, target.reading) :: origin.path
        selectedProvision := if target.hasSelectedProvision then origin.selectedProvision else none }
    | none => ⟨target.tree, target.reading, target.name, target.value, target.syntaxOrigins,
        [(target.name, target.reading)], target.selectedProvision⟩) }

/-- Semantic evaluation uses the same query type and actual source tree,
not a second evaluator. Local occurrence inspection still has its own source. -/
def SourceQuery.resolved (query : SourceQuery Component Value) : SourceQuery Component Value :=
  match query.reference with
  | none => query
  | some origin => ⟨origin.tree, origin.reading, origin.name, origin.value, origin.syntaxOrigins, none,
      if query.hasSelectedProvision then origin.selectedProvision else none⟩

def SourceQuery.model (query : SourceQuery Component Value) : LegalModel Value :=
  ⟨query.reading, query.value⟩

def SourceQuery.field (query : SourceQuery Component Value) : ClauseField Value Value :=
  ⟨query.name, id⟩


namespace ClauseTree

def word (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal {} component

/-- AI: A literal carries its original Linglib part of speech, independently
of its legal interpretation. Plain punctuation only records the text boundary. -/
def writtenToken (pos : UD.UPOS) (text : String) : ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.terminal { linguistic := some (.lex pos) }
    ⟨text, if pos == .PUNCT then "punctuation" else "", "", .term text, [], []⟩

/-- AI: Native phrases carry only the Linglib category and attachment. -/
def nativePhrase (pos : UD.UPOS) (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  let category : ClauseCategory Component := { linguistic := some (.lex pos) }
  match attachment with
  | .adjunction => PhraseStructure.Tree.adjoin category children
  | .projection => PhraseStructure.Tree.node category children

/-- An attached clause preserves Linglib's clausal category rather than
treating the author syntax tag S as a lexical part of speech. -/
def nativeClause (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  match attachment with
  | .adjunction =>
    PhraseStructure.Tree.adjoin { ClauseCategory.S with kind := some .modifier } children
  | .projection => PhraseStructure.Tree.node ClauseCategory.S children

def named (anchor : Anchor) (component : SourceComponent Component)
    (fields : List Lean.Name := []) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, anchor := some anchor, fields } component

def citing (anchor : Anchor) (component : SourceComponent Component)
    (resolve : CnLaw.LawSource.SourceText → List ArticleFieldUse) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, references := resolve } component

def projected (projection : Layout) (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := projection } component

def phrase (kind : PhraseKind) (description : String) (children : List (ClauseTree Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  PhraseStructure.Tree.node { kind := some kind, note := some { description, model, examples, scope } } children

def linked (relation : Clause.Linking) (kind : PhraseKind) (description : String)
    (children : List (ClauseTree Component)) (supporting focal : Option Nat) : ClauseTree Component :=
  PhraseStructure.Tree.node
    { kind := some kind, note := some { description },
      link := some (relation, supporting, focal) } children

def annotate (update : ClauseCategory Component → ClauseCategory Component) :
    ClauseTree Component → ClauseTree Component
  | RoseTree.node (.terminal c w) children => RoseTree.node (.terminal (update c) w) children
  | RoseTree.node (.phrase c k) children => RoseTree.node (.phrase (update c) k) children
  | RoseTree.node (.trace n c) children => RoseTree.node (.trace n (update c)) children
  | RoseTree.node (.bind n c) children => RoseTree.node (.bind n (update c)) children

/-- An input anchor is local to its source node. The query must resolve it
to evidence; the marker itself does not assert that evidence. -/
def withConditionInput (tree : ClauseTree Component) (name : Lean.Name) :
    ClauseTree Component :=
  annotate (fun c => { c with conditionInput := some name }) tree

/-- Only an actual typed identity-bearing payload can provide an ObjectId.
Time-dependent concepts expose their stable identity, without treating
their currently selected interpretation as the identity. -/
class SourceObjectIdentity (Payload : Type) where
  identity : Payload → CnLaw.Objects.ObjectId

instance : SourceObjectIdentity CnLaw.Objects.ObjectId where
  identity := id

instance : SourceObjectIdentity (TemporalConcept CnLaw.Objects.ObjectId) where
  identity := TemporalConcept.id

/-- Only a payload of the actual reference type supplies this
interpretation; there is deliberately no generic ObjectId conversion. -/
class SourceObjectReference (Payload : Type) where
  reference : Payload → CnLaw.Objects.ObjectRef

instance : SourceObjectReference CnLaw.Objects.ObjectRef where
  reference := id

/-- Project an independently typed semantic value through the same source
payload registration as object identity and reference. No lexical default
or arbitrary coercion supplies a semantic interpretation. -/
class SourceAtomicValue (Payload : Type) where
  meaning : Payload → SourceAtomicMeaning

instance : SourceAtomicValue ScopeQuantifier where
  meaning := .quantifier

instance : SourceAtomicValue CnLaw.Semantics.ComparisonConditions.QuantityCriterion where
  meaning := .quantity

instance : SourceAtomicValue Nat where
  meaning := .quantityMagnitude

instance : SourceAtomicValue CnLaw.Semantics.ComparisonConditions.Unit where
  meaning := .quantityUnit

instance : SourceAtomicValue RelationalNormEffect where
  meaning effect := .relationalEffect effect.kind effect.distribution

instance : SourceAtomicValue CnLaw.NKind where
  meaning := .modality

instance : SourceAtomicValue CnLaw.NormativeAscription where
  meaning := .ascription

instance : SourceAtomicValue CnLaw.NormativeBasis where
  meaning := .legalBasis

instance : SourceAtomicValue CnLaw.NormativeTrigger where
  meaning := .normativeTrigger

instance : SourceAtomicValue ArgumentStructure.ThetaRole where
  meaning := .participantRole

instance : SourceAtomicValue CnLaw.Interpretation.EnumerationExtent where
  meaning := .enumerationExtent

instance : SourceAtomicValue CnLaw.Interpretation.AppositionReading where
  meaning := .appositionReading

instance : SourceAtomicValue CnLaw.PredicativeNominalContent where
  meaning := .predicativeContent

instance : SourceAtomicValue ReferentConstraint where
  meaning := .referentConstraint

/-- Preserve the actual numerical relation independently of its operands. -/
instance : SourceAtomicValue (CnLaw.NumericComparison true true) where
  meaning := .numericComparison

/-- Register the actual typed model of a word or phrase at that exact
occurrence. Multiple models do not overwrite one another. -/
def withSourcePayload (tree : ClauseTree Component) (name : Lean.Name)
    (identity : Option CnLaw.Objects.ObjectId) (referent : Option CnLaw.Objects.ObjectRef)
    (meaning : Option SourceAtomicMeaning := none) : ClauseTree Component :=
  if identity.isNone && referent.isNone && meaning.isNone then tree
  else annotate (fun c => { c with payloads :=
    (⟨some name, identity, referent, meaning⟩ :: c.payloads).eraseDups }) tree

/-- Replace object bindings when constructing or mutating a source tree;
normal compiler registration uses withSourcePayload. -/
def withObjectBinding (tree : ClauseTree Component)
    (bound : Option (Lean.Name × CnLaw.Objects.ObjectId)) : ClauseTree Component :=
  annotate (fun c => { c with payloads :=
    (bound.toList.map fun (name, value) => ⟨some name, some value, none, none⟩) ++
      (c.payloads.filterMap fun payload =>
        if payload.referent.isSome || payload.meaning.isSome then some { payload with identity := none } else none) }) tree

def withRelationSlot (tree : ClauseTree Component) (slot : SourceRelationSlot) :
    ClauseTree Component :=
  annotate (fun c => { c with relationSlot := some slot }) tree

def withObjectReferent (tree : ClauseTree Component) (referent : Option CnLaw.Objects.ObjectRef) :
    ClauseTree Component :=
  annotate (fun c => { c with payloads :=
    (referent.toList.map fun value => ⟨none, none, some value, none⟩) ++
      (c.payloads.filterMap fun payload =>
        if payload.identity.isSome || payload.meaning.isSome then some { payload with referent := none } else none) }) tree

def withConditionSubject (tree : ClauseTree Component) (key : Lean.Name) : ClauseTree Component :=
  annotate (fun c => { c with conditionSubject := some key }) tree

def withConditionGrouping (tree : ClauseTree Component) (group : ConditionGrouping) :
    ClauseTree Component :=
  annotate (fun c => { c with conditionGrouping := some group }) tree

/-- Attach a Linglib clause relation to the existing node without rebuilding its
children or changing its original text, grammatical category, or review.
If supplied, the endpoints are zero-based positions among its immediate children. -/
def withClauseLink (tree : ClauseTree Component) (relation : Clause.Linking)
    (supporting focal : Option Nat := none) : ClauseTree Component :=
  annotate (fun c => { c with link := some (relation, supporting, focal) }) tree

/-- Canonical declaration identities on this precise source occurrence.
Adding an identity does not add a field to the public sentence model. -/
def withModelNames (tree : ClauseTree Component) (names : List Lean.Name) : ClauseTree Component :=
  annotate (fun cat => { cat with fields := (names ++ cat.fields).eraseDups }) tree

/-- Native clausal modifiers depend on a nominal or a non-core predicate role. -/
private def isClausalModifier (relation : UD.DepRel) : Bool :=
  match relation.kind with
  | .cell .nominalDependent .clause | .cell .nonCore .clause => true
  | _ => false

private def nativeClauseRole (tree : ClauseTree Component) (modifier : Bool) : PhraseKind :=
  if modifier then .modifier else
    match tree.value with
    | .phrase _ .adjunction => .modifier
    | _ => .sentence

/-- A native dependency belongs to the dependent node, not its category.
For a coordinated clause the external modifying role belongs to the group
and its direct members. The compiled review role is derived here once; the
native category and every child's own dependency remain unchanged. -/
def withDependency (tree : ClauseTree Component) (relation : UD.DepRel) : ClauseTree Component :=
  let tree := annotate (fun c => { c with dependency := some relation }) tree
  if tree.value.cat.linguistic != some .S then tree else
    let modifier := isClausalModifier relation
    let coordinated := tree.children.any (·.value.cat.dependency == some .conj)
    let role := if coordinated && modifier then .coordination else nativeClauseRole tree modifier
    let authored := annotate (fun c => { c with kind := some role }) tree
    if !coordinated then authored else
      RoseTree.node authored.value (authored.children.map fun child =>
        if child.value.cat.linguistic == some .S &&
            (child.value.cat.dependency.isNone || child.value.cat.dependency == some .conj) then
          annotate (fun c => { c with kind := some (nativeClauseRole child modifier) }) child
        else child)

/-- AI: Keep a typed leaf's review and source evidence, while adding the
native Linglib token category. The spelling is passed once from the header. -/
def writtenTokenUsing (pos : UD.UPOS) (text : String)
    (render : String → ClauseTree Component) : ClauseTree Component :=
  annotate (fun c => { c with linguistic := some (.lex pos) }) (render text)

/-- AI: Attach review prose to an existing constituent without changing its tree. -/
def withReview (node : ClauseTree Component) (description : String)
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  annotate (fun c => { c with note := some { description, model, examples, scope } }) node

def describe (node : ClauseTree Component) (description : String) : ClauseTree Component :=
  node.withReview description

/-- AI: Publish compatible claims next to their phrase. Reuse the same offers
for terminology export and review; no case or proof pair is synthesized. -/
def withParallelInterpretations (node : ClauseTree Component)
    (offers : List Terminology.Offer) : ClauseTree Component :=
  let scopes := offers.filterMap fun offer =>
    offer.parallelRole.map fun role => ("文义解释 · " ++ role.label, offer.proposal)
  annotate (fun category =>
    let note := category.note.map (fun note => { note with scope := note.scope ++ scopes })
    { category with note }) node

def terminology (node : ClauseTree Component) (term : Terminology.TermId)
    (declaresTerm : Bool) (models : List Terminology.Offer) : ClauseTree Component :=
  withParallelInterpretations (annotate (fun c => { c with terms := (term, declaresTerm, models) :: c.terms }) node) models

/-- Attach an explicit term export assembled from selected direct constituents.
The selectors record only the source pieces; they do not create word leaves. -/
def withTermParts (node : ClauseTree Component) (term : Terminology.TermId)
    (parts : List String) : ClauseTree Component :=
  annotate (fun c => { c with termParts := (term, parts) :: c.termParts }) node

/-- Cite interpretation ownership without adding an occurrence of another term,
duplicating its offers, or selecting a reading at this node. -/
def inheritInterpretations (node : ClauseTree Component)
    (sources : List Terminology.TermId) : ClauseTree Component :=
  annotate (fun category => { category with interpretationSources := sources }) node

/-- An exported proper name supplies the organization value at the same node.
It contributes metadata to that term, not a second organization term. -/
def indexOwnedOrganization (node : ClauseTree Component)
    (id : CnLaw.Objects.ObjectId) (definition : Lean.Name) : ClauseTree Component :=
  annotate (fun category => { category with ownedOrganization := some (id.key, definition) }) node

/-- AI: The typed object picks the lexical entry. Its three names are not inferred
by splitting text, and a matched word says nothing about adoption of a reading. -/
def indexLexical (node : ClauseTree Component) [CnLaw.Lexical.Identity Object] (object : Object) :
    ClauseTree Component :=
  match CnLaw.Lexical.Identity.definition object, node with
  | some entry, RoseTree.node (.terminal category token) children =>
    if token.text == entry.chinese then
      RoseTree.node (.terminal { category with lexicalTerm := some entry } token) children
    else node
  | _, _ => node

def editionReview (node : ClauseTree Component)
    (choose : CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component))
    (retained : CnLaw.LawSource.SourceText → List ArticleSubreading := fun _ => []) : ClauseTree Component :=
  annotate (fun c => { c with reviews := c.reviews ++ [(choose, retained)] }) node

end ClauseTree

/-- AI: A typed phrase composes meaning and review syntax from the same operands.
The semantic projection does not reparse the words or use their display labels. -/
structure ComposedPhrase (Component : Type u) (Value : Type v) where
  syntaxTree : ClauseTree Component
  value : Value

def ComposedPhrase.word (value : Value)
    (render : Value → SourceComponent Component) : ComposedPhrase Component Value :=
  ⟨.word (render value), value⟩

def ComposedPhrase.binary (kind : PhraseKind) (description : String)
    (left : ComposedPhrase Component Left) (right : ComposedPhrase Component Right)
    (compose : Left → Right → Value) : ComposedPhrase Component Value :=
  ⟨.phrase kind description [left.syntaxTree, right.syntaxTree],
    compose left.value right.value⟩

/-- AI: The alternatives have equal syntactic status; the connective remains in source order. -/
def ComposedPhrase.alternatives (description : String)
    (left : ComposedPhrase Component Left) (connective : ClauseTree Component)
    (right : ComposedPhrase Component Right) (join : Left → Right → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .disjunction .coordination description [left.syntaxTree, connective, right.syntaxTree]
      none none,
    join left.value right.value⟩

/-- AI: Keep the condition and consequence in one tree. Indices are positions
among the immediate children, including authored markers and punctuation. -/
def ComposedPhrase.conditional (description : String)
    (leading : List (ClauseTree Component)) (condition : ComposedPhrase Component Condition)
    (separator : List (ClauseTree Component)) (consequence : ComposedPhrase Component Consequence)
    (trailing : List (ClauseTree Component)) (assemble : Condition → Consequence → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .conditional .sentence description
      (leading ++ [condition.syntaxTree] ++ separator ++ [consequence.syntaxTree] ++ trailing)
      (some leading.length) (some (leading.length + 1 + separator.length)),
    assemble condition.value consequence.value⟩

/-- AI: A display role is derived from the native tree, not stored as a
second syntax field. Older non-native labels remain readable. -/
def ClauseTree.reviewPhraseKind
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (hasConjunct : Bool) : Option PhraseKind :=
  label.cat.kind.orElse fun _ =>
    match label with
    | .phrase { linguistic := some (.lex pos), .. } attachment =>
      if hasConjunct then some .coordination else
        match attachment with
        | .adjunction => some .modifier
        | .projection =>
          match pos with
          | .NOUN | .PROPN => some .nominal
          | .VERB | .AUX | .ADJ => some .predicate
          | _ => none
    | _ => none

/-- An endpoint is local to this sentence. Count matching nodes rather than
spellings or aliases, so two labels on one node do not create ambiguity. -/
private def hasSyntaxReference
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (name : Lean.Name) : Bool :=
  let c := label.cat
  (c.note.any fun note => note.syntaxRef == some name) ||
  (c.terms.any fun entry =>
    match entry.1.declaration with | .str _ suffix => Lean.Name.mkSimple suffix == name | _ => false) ||
  (match c.tokenLayout with | .projected p => p.anchor.slot == name | _ => false)

private def ClauseTree.syntaxReferenceMatches (node : ClauseTree Component) (name : Lean.Name) :
    List (ClauseTree Component) :=
  node.subtrees.filter fun part => hasSyntaxReference part.value name

/-- Source-coordinate identity is independent of names and unary wrappers. -/
abbrev CandidateSpan := Nat × Nat

private def spanOverlap (a b : CandidateSpan) : Bool :=
  a.1 < b.2 && b.1 < a.2

/-- Pair native occurrence addresses with the half-open interval in the
printed token sequence. Structural leaves such as traces consume no tokens. -/
def sourceOccurrences (node : ClauseTree Component) :
    List (GornAddress × CandidateSpan ×
      PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :=
  let walk := node.fold fun label children => fun (path : GornAddress) (start : Nat) =>
    let (finish, entries) := children.zipIdx.foldl (fun (cursor, entries) (child, i) =>
      let (next, found) := child (path * ⟨[i]⟩) cursor
      (next, entries ++ found)) (start + (if label.terminal?.isSome then 1 else 0), [])
    (finish, (path, (start, finish), label) :: entries)
  (walk ⟨[]⟩ 0).2

/-- The single source representation of a resolved binding. It is a
computed view of the realized tree, never a second author-written
relationship. A grammatical role and an independent legal semantic role
remain distinct; non-object payloads may still have a declaration. -/
structure SourceBinding (Value : Type) where
  source : GornAddress
  declaration : Lean.Name
  dependency : Option UD.DepRel
  semanticSlot : Option SourceRelationSlot
  referent : Option CnLaw.Objects.ObjectRef
  value : Value
  meaning : Option SourceAtomicMeaning := none
  deriving BEq

def SourceBinding.rebase (binding : SourceBinding Value) (origin : GornAddress) :
    SourceBinding Value :=
  { binding with source := origin * binding.source }

/-- A concretely bound object and an explicitly interpreted category use the
same source reference. An absent identity stays absent. -/
def SourceBinding.reference? (binding : SourceBinding (Option CnLaw.Objects.ObjectId)) :
    Option CnLaw.Objects.ObjectRef :=
  binding.referent.orElse (fun _ => binding.value.map CnLaw.Objects.ObjectRef.object)

def SourceBinding.object? (binding : SourceBinding (Option CnLaw.Objects.ObjectId)) :
    Option (SourceBinding CnLaw.Objects.ObjectId) := do
  let object ← binding.value
  return ⟨binding.source, binding.declaration, binding.dependency, binding.semanticSlot, binding.referent, object, binding.meaning⟩

/-- Resolve the actual typed node payload once, preserving the declared
name even where an object identity is inapplicable. An ambiguous
non-object occurrence does not acquire an invented identity. -/
def sourceBindingOf (source : GornAddress)
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :
    Option (SourceBinding (Option CnLaw.Objects.ObjectId)) := do
  let cat := label.cat
  let named := cat.payloads.filter (·.declaration.isSome)
  let payload : Option SourcePayloadBinding :=
    match named with
    | [one] => some one
    | [] => match cat.fields with
      | [name] => some ⟨some name, none, cat.objectReferent, none⟩
      | _ => none
    | _ => none
  let some binding := payload | none
  let some declaration := binding.declaration | none
  return ⟨source, declaration, cat.dependency, cat.relationSlot, binding.referent, binding.identity, binding.meaning⟩

/-- Explicitly name one model on a source with several distinct
payloads. The caller cannot use a different occurrence with the same text. -/
def sourceBindingOfNamed (source : GornAddress) (name : Lean.Name)
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :
    Option (SourceBinding (Option CnLaw.Objects.ObjectId)) := do
  let cat := label.cat
  guard (cat.fields.contains name)
  let payload : Option SourcePayloadBinding :=
    match cat.payloads.filter (·.declaration == some name) with
    | [one] => some one
    | [] => some ⟨some name, none, none, none⟩
    | _ => none
  let some binding := payload | none
  return ⟨source, name, cat.dependency, cat.relationSlot, binding.referent, binding.identity, binding.meaning⟩

def ClauseTree.sourceBindingAt? (tree : ClauseTree Component) (source : GornAddress) :
    Option (SourceBinding (Option CnLaw.Objects.ObjectId)) := do
  let some node := tree.subtreeAt source | none
  sourceBindingOf source node.value

/-- The unique actual direct grammatical head selected by the consumer's
native category/role requirements. Do not search a dependent subtree
or guess an identity from spelling. -/
def ClauseTree.uniqueSourceChild? (node : ClauseTree Component)
    (eligible : ClauseTree Component → Bool) :
    Option (Nat × ClauseTree Component) := do
  let [(child, index)] := node.children.zipIdx.filter (fun (child, _) => eligible child) | none
  return (index, child)

/-- Nouns, proper names and pronouns can realize a nominal argument.
Their grammatical category alone does not invent a referent. -/
def ClauseCategory.isNominalConstituent (category : ClauseCategory Component) : Bool :=
  [some (.lex .NOUN), some (.lex .PROPN), some (.lex .PRON)].contains category.linguistic

/-- One actual adpositional head and its immediate grammatical
complement. The nominal and clausal readings share this selection. An
extra core argument or unmarked nominal cannot supply the complement. -/
structure AdpositionalProjection where
  headIndex : Nat
  complementIndex : Nat

def ClauseTree.adpositionalProjection? (node : ClauseTree Component) (role : UD.DepRel) :
    Option AdpositionalProjection := do
  guard (node.value.cat.linguistic == some (.lex .ADP))
  let some (head, _) := node.uniqueSourceChild? (fun part =>
    part.value.cat.dependency.isNone && part.value.cat.linguistic == some (.lex .ADP)) | none
  let some (complement, _) := node.uniqueSourceChild? (fun part =>
    part.value.cat.dependency == some role &&
      match role with
      | .obl => part.value.cat.isNominalConstituent
      | .xcomp => [some .S, some (.lex .VERB), some (.lex .ADJ)].contains part.value.cat.linguistic
      | .ccomp => part.value.cat.linguistic == some .S
      | _ => false) | none
  guard (node.children.zipIdx.all fun (part, index) =>
    index == head || index == complement ||
    (!part.value.cat.dependency.any (fun role =>
      [UD.DepRel.nsubj,.csubj,.obj,.iobj,.obl,.ccomp,.xcomp,.advcl].contains role) &&
      !(part.value.cat.dependency.isNone && part.value.cat.isNominalConstituent)))
  return ⟨head, complement⟩

def ClauseTree.uniqueSourceHead? (node : ClauseTree Component)
    (eligible : ClauseTree Component → Bool) :
    Option (SourceBinding (Option CnLaw.Objects.ObjectId)) := do
  let some (index, child) := node.uniqueSourceChild? eligible | none
  sourceBindingOf ⟨[index]⟩ child.value

private def candidateLocations (node : ClauseTree Component) :
    List (CandidateSpan × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :=
  (sourceOccurrences node).map Prod.snd

/-- Source gaps between a direct conjunct and its preceding sibling.
The native relation provides the scope; punctuation is not a legal operator. -/
private def candidateCoordinationGaps (node : ClauseTree Component) :
    List (CandidateSpan × String) :=
  let isMarker := fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) =>
    label.terminal?.isSome &&
      match label.cat.linguistic with
      | some (.lex .PUNCT) | some (.lex .CCONJ) => true
      | _ => false
  let walk : Nat → Nat × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component) ×
      List (CandidateSpan × String) := node.fold fun label children => fun start =>
    let (finish, direct, nested) := children.foldl
      (fun (cursor, direct, nested) child =>
        let (last, childLabel, gaps) := child cursor
        (last, direct ++ [((cursor, last), childLabel)], nested ++ gaps))
      (start + (if label.terminal?.isSome then 1 else 0),
        ([] : List (CandidateSpan × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))),
        ([] : List (CandidateSpan × String)))
    let gaps : List (CandidateSpan × String) := direct.zipIdx.filterMap fun ((_, right), index) =>
      if right.cat.dependency != some .conj then none else
        let previous := (direct.take index).reverse
        let markers := previous.takeWhile (isMarker ∘ Prod.snd)
        match markers.getLast?, markers.head? with
        | some first, some last =>
          if markers.length >= previous.length then none else
            let text := String.join (markers.reverse.filterMap fun (_, marker) =>
              marker.terminal?.map (fun word => word.2.text))
            some ((first.1.1, last.1.2), text)
        | _, _ => none
    (finish, label, nested ++ gaps)
  (walk 0).2.2

/-- Check this attachment delta against the same edition's tree, not against
the displayed names. The delta retains the original word leaves. It does not
prove that either analysis is preferable or has a different legal effect. -/
def ClauseTree.syntaxReferenceProblems (node : ClauseTree Component) : List String := Id.run do
  let located := candidateLocations node
  let active := located.flatMap fun (span, part) =>
    part.cat.note.toList.flatMap fun note =>
      note.syntaxCandidates.map fun candidate => (span, candidate)
  if active.isEmpty then return []
  let resolve := fun name =>
    match located.filter (fun (_, part) => hasSyntaxReference part name) with
    | [(span, _)] => some span
    | _ => none
  let refs := (active.flatMap fun (_, candidate) =>
    candidate.modifiers.flatten ++ candidate.fromTargets ++ [candidate.target]).eraseDups
  let unavailable := refs.filterMap fun name => match (node.syntaxReferenceMatches name).length with
    | 0 => some s!"missing syntax candidate reference `{name}`"
    | 1 => none
    | n => some s!"ambiguous syntax candidate reference `{name}` ({n} matching nodes)"
  if !unavailable.isEmpty then return unavailable
  let keys := active.filterMap (fun (_, candidate) => candidate.key)
  if keys.length != active.length then return ["syntax candidate needs a key"]
  if keys.eraseDups.length != keys.length then return ["duplicate syntax candidate key"]
  return active.flatMap fun (host, candidate) =>
    let groups := if candidate.modifiers.isEmpty then [[host]]
      else candidate.modifiers.map (·.filterMap resolve)
    let pieces := groups.flatten
    let sourceTargets := candidate.fromTargets.filterMap resolve
    let target := resolve candidate.target |>.getD (0, 0)
    let empty := fun span : CandidateSpan => span.1 == span.2
    let paired := (groups.zip sourceTargets).any fun (parts, current) =>
      parts.any (fun part => spanOverlap part current)
    let hasDuplicates := (pieces.zipIdx).any fun (left, i) =>
      (pieces.drop (i + 1)).any (spanOverlap left)
    let continuous := groups.all fun group =>
      (group.zip (group.drop 1)).all fun (left, right) => left.2 == right.1
    (if sourceTargets.length != groups.length then ["syntax candidate needs one current target per modifier group"] else []) ++
    (if candidate.reason.trimAscii.isEmpty then ["syntax candidate needs a stated reason"] else []) ++
    (if groups.any (·.isEmpty) || (pieces ++ sourceTargets ++ [target]).any empty then
      ["syntax candidate has an empty source span"] else []) ++
    (if hasDuplicates || !continuous then ["syntax candidate modifier pieces must be disjoint and contiguous within each group"] else []) ++
    (if paired || pieces.any (fun span => spanOverlap span target) then
      ["syntax candidate attaches a source span to an overlapping target"] else []) ++
    (if !sourceTargets.isEmpty && sourceTargets.all (· == target) then
      ["syntax candidate changes no attachment"] else [])

/-- Inference never falls back to the default after an explicit failed choice. -/
inductive SyntaxSelectionError where
  | invalidCandidateTree | unknownCandidate | noRuleForCandidate
  deriving DecidableEq, Repr

/-- Evidence distinguishes the chosen model on the same input, or proves that
the selected observation is unchanged. The latter does not fabricate a counterexample. -/
inductive SyntaxModelEvidence {Model Input Output : Type} (observe : Model → Input → Output) (defaultModel alternative : Model) where
  | equivalent (proof : ∀ input, observe alternative input = observe defaultModel input)
  | different (input : Input) (proof : observe alternative input ≠ observe defaultModel input)

structure SyntaxModelAlternative {Model Input Output : Type} (defaultModel : Model) (observe : Model → Input → Output) where
  key : Lean.Name
  model : Model
  evidence : SyntaxModelEvidence observe defaultModel model

/-- Enumerate the checked syntax alternatives of this edition. Existence here
does not claim that a typed rule has been supplied. -/
def ClauseTree.checkedSyntaxCandidates (tree : ClauseTree Component) :
    Except SyntaxSelectionError (List LocalSyntaxCandidate) := do
  unless tree.syntaxReferenceProblems.isEmpty do throw .invalidCandidateTree
  return tree.subtrees.flatMap fun part =>
    part.value.cat.note.toList.flatMap (·.syntaxCandidates)

/-- The single resolved candidate origin retains both actual tree paths and
printed spans. The latter additionally disambiguate the visible occurrence;
an identical span never substitutes another node's path. -/
def ClauseTree.resolvedSyntaxAttachments? (tree : ClauseTree Component) :
    Option (List SyntaxCandidateOrigin) := do
  let .ok candidates := tree.checkedSyntaxCandidates | none
  if candidates.isEmpty then return []
  let occurrences := sourceOccurrences tree
  let resolve (ref : Lean.Name) : Option (GornAddress × CandidateSpan) :=
    match occurrences.filter (fun (_, _, label) => hasSyntaxReference label ref) with
    | [(path, span, _)] => some (path, span)
    | _ => none
  (occurrences.flatMap fun (path, span, label) =>
    (label.cat.note.toList.flatMap (·.syntaxCandidates)).map ((path, span), ·)).mapM fun (host, candidate) => do
      let key ← candidate.key
      let modifiers ← if candidate.modifiers.isEmpty then some [[host]]
        else candidate.modifiers.mapM (·.mapM resolve)
      let fromTargets ← candidate.fromTargets.mapM resolve
      let target ← resolve candidate.target
      return ⟨key, host.2, modifiers.map (·.map Prod.snd), fromTargets.map Prod.snd, target.2,
        host.1, modifiers.map (·.map Prod.fst), fromTargets.map Prod.fst, target.1⟩

/-- Capture the original endpoints using the same checked candidate
locations. A later supplied realization cannot silently move a reference
to a different span of otherwise identical text. -/
def ClauseTree.syntaxOrigins? (tree : ClauseTree Component) : Option (List SyntaxCandidateOrigin) :=
  tree.resolvedSyntaxAttachments?

/-- Resolve a selected attachment only against the actual selected source's
recorded origins. The selected provision and complete origin equivalence are
both required; neither lexical text nor a repeated reference name attests
the original endpoint. Missing selection is not a new interpretation. -/
def SourceQuery.checkedSyntaxAttachment? (query : SourceQuery Component Value)
    (key : Lean.Name) : Option SyntaxCandidateOrigin :=
  if query.hasSelectedProvision = true ∧ query.tree.syntaxOrigins? = query.syntaxOrigins then do
    let origins ← query.syntaxOrigins
    let [origin] := origins.filter (·.key == key) | none
    return origin
  else none

/-- Successful selection certifies exact selected-provision identity and
original resolved endpoint equality, including all actual Gorn paths. -/
theorem SourceQuery.checkedSyntaxAttachment_selected (query : SourceQuery Component Value)
    (key : Lean.Name) (origin : SyntaxCandidateOrigin)
    (success : query.checkedSyntaxAttachment? key = some origin) :
    query.hasSelectedProvision = true ∧ query.tree.syntaxOrigins? = query.syntaxOrigins := by
  unfold checkedSyntaxAttachment? at success
  split at success
  · assumption
  · simp at success

/-- A correctly selected unique candidate can be used without constructing a
second tree or replaying historical modifications. -/
theorem SourceQuery.checkedSyntaxAttachment_exact (query : SourceQuery Component Value)
    (key : Lean.Name) (origin : SyntaxCandidateOrigin) (origins : List SyntaxCandidateOrigin)
    (provision : query.hasSelectedProvision = true)
    (actual : query.tree.syntaxOrigins? = query.syntaxOrigins)
    (recorded : query.syntaxOrigins = some origins)
    (unique : origins.filter (·.key == key) = [origin]) :
    query.checkedSyntaxAttachment? key = some origin := by
  simp [checkedSyntaxAttachment?, provision, actual, recorded, unique]

theorem SourceQuery.checkedSyntaxAttachment_wrongProvision (query : SourceQuery Component Value)
    (key : Lean.Name) (wrong : query.hasSelectedProvision = false) :
    query.checkedSyntaxAttachment? key = none := by
  simp [checkedSyntaxAttachment?, wrong]

theorem SourceQuery.checkedSyntaxAttachment_wrongOrigin (query : SourceQuery Component Value)
    (key : Lean.Name) (wrong : query.tree.syntaxOrigins? ≠ query.syntaxOrigins) :
    query.checkedSyntaxAttachment? key = none := by
  simp [checkedSyntaxAttachment?, wrong]

theorem SourceQuery.checkedSyntaxAttachment_missing (query : SourceQuery Component Value)
    (key : Lean.Name) (missing : query.syntaxOrigins = none) :
    query.checkedSyntaxAttachment? key = none := by
  unfold checkedSyntaxAttachment?
  split <;> simp [missing]

/-- Identical source spans are not equal origin witnesses when the actual
tree paths differ. -/
theorem SyntaxCandidateOrigin.ne_of_targetPath_ne {first second : SyntaxCandidateOrigin}
    (different : first.targetPath ≠ second.targetPath) : first ≠ second :=
  fun equal => different (congrArg SyntaxCandidateOrigin.targetPath equal)

/-- Use the actual declaration and its source-derived attachment evidence.
No author-supplied parallel list of candidate endpoints is needed. -/
def SourceQuery.forNode (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : SourceQuery Component Value :=
  ⟨tree, reading, name, value, tree.syntaxOrigins?, none, some reading.source.provision⟩

@[simp] theorem SourceQuery.forNode_resolved (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) :
    (SourceQuery.forNode tree reading name value).resolved = SourceQuery.forNode tree reading name value := rfl

@[simp] theorem SourceQuery.forNode_value (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : (SourceQuery.forNode tree reading name value).value = value := rfl

/-- An edition query exposes the actual selected typed model and reading. -/
def SourceQuery.forModel (tree : ClauseTree Component) (name : Lean.Name)
    (model : LegalModel Value) : SourceQuery Component (LegalModel Value) :=
  SourceQuery.forNode tree model.reading name model

/-- Verify the ordered, source-present endpoints used by a rule for a candidate.
Reject duplicate occurrences of an expected quotation: spelling is only an
assertion about an already resolved node, never a way to choose between nodes.
Unary wrappers around one occurrence do not create a second source span. -/
def ClauseTree.matchesSyntaxAttachment (tree : ClauseTree Component) (key : Lean.Name)
    (modifiers : List (List String)) (current : List String) (target : String) : Bool := Id.run do
  let .ok alternatives := tree.checkedSyntaxCandidates | return false
  let [candidate] := alternatives.filter (·.key == some key) | return false
  let locations := candidateLocations tree
  let tokens := (PhraseStructure.Tree.yield tree).map SourceComponent.text
  let spelling := fun (span : CandidateSpan) =>
    String.join ((tokens.drop span.1).take (span.2 - span.1))
  let matchesEndpoint := fun (ref : Lean.Name) (expected : String) =>
    match locations.filter (fun (_, label) => hasSyntaxReference label ref) with
    | [(span, _)] => spelling span == expected &&
        ((locations.map Prod.fst).filter (fun other => spelling other == expected)).eraseDups == [span]
    | _ => false
  let matchesList := fun (refs : List Lean.Name) (expected : List String) =>
    refs.length == expected.length && (refs.zip expected).all (fun (ref, text) => matchesEndpoint ref text)
  return candidate.modifiers.length == modifiers.length &&
    (candidate.modifiers.zip modifiers).all (fun (refs, texts) => matchesList refs texts) &&
    matchesList candidate.fromTargets current && matchesEndpoint candidate.target target

/-- Verify the structural candidate on this tree before looking up its typed
model. A syntax-only candidate is visible but explicitly unavailable to reasoning.
The caller supplies the tree for the selected edition. -/
def ClauseTree.selectSyntaxModel {Component : Type u} {Model Input Output : Type} (tree : ClauseTree Component) (key : Option Lean.Name)
    (defaultModel : Model) {observe : Model → Input → Output}
    (alternatives : List (SyntaxModelAlternative defaultModel observe)) :
    Except SyntaxSelectionError Model := do
  let some name := key | return defaultModel
  let candidates ← tree.checkedSyntaxCandidates
  unless candidates.any (fun candidate => candidate.key == some name) do throw .unknownCandidate
  match alternatives.filter (·.key == name) with
  | [alternative] => return alternative.model
  | [] => throw .noRuleForCandidate
  | _ => throw .invalidCandidateTree

def validateSyntaxReferences (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.syntaxReferenceProblems
  unless problems.isEmpty do
    throwError "{key}: {String.intercalate "; " problems}"

/-- Present a shared child's lexical anchor under the checked native parent
role. Only direct lexical layouts are affected; nested phrases retain their
own independent anchors and all underlying source payloads. -/
private def RetainedRoleSelection.layout (selection : RetainedRoleSelection) : Layout → Layout
  | .anchored anchor =>
    if anchor.role == selection.original || anchor.role == .coordination then
      .anchored { anchor with role := selection.selected }
    else .anchored anchor
  | .native category none inner note dependency =>
    .native category none (selection.layout inner) note dependency
  | other => other

def ClauseTree.layout (node : ClauseTree Component) : Layout :=
  let resolve := fun (name : Lean.Name) =>
    match node.syntaxReferenceMatches name with
    | [part] => some (String.join (PhraseStructure.Tree.yield part |>.map SourceComponent.text))
    | _ => none
  (node.fold fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
      (children : List (Layout × Bool × List (SourceComponent Component))) =>
    let tokens := label.terminal?.toList.map (·.2) ++ children.flatMap (·.2.2)
    let alternatives := (label.cat.note.toList.flatMap (·.syntaxCandidates)).filterMap fun candidate => do
      let modifiers ← if candidate.modifiers.isEmpty then
        some [String.join (tokens.map SourceComponent.text)]
        else candidate.modifiers.mapM fun refs => (refs.mapM resolve).map String.join
      let target ← resolve candidate.target
      let evidence ← if candidate.modifiers.length < 2 then some "" else do
        let locations := candidateLocations node
        let resolveSpan := fun name =>
          match locations.filter (fun (_, label) => hasSyntaxReference label name) with
          | [(span, _)] => some span
          | _ => none
        let spans ← candidate.modifiers.mapM (·.mapM resolveSpan)
        let gaps := candidateCoordinationGaps node
        pure (String.join ((spans.zip (spans.drop 1)).zipIdx.flatMap
          fun ((left, right), index) =>
            match left.getLast?, right.head? with
            | some a, some b => gaps.filterMap fun (gap, text) =>
                if a.2 == gap.1 && b.1 == gap.2 then
                  some s!"第{index + 1}、{index + 2}项之间有「{text}」，"
                else none
            | _, _ => []))
      let subjects := String.join (modifiers.map fun text => s!"「{text}」")
      let action := if modifiers.length == 1 then "也可直接修饰" else "并列修饰"
      pure ("句法候选（非默认）", s!"{subjects}{action}「{target}」。{evidence}{candidate.reason}")
    let note := if alternatives.isEmpty then label.cat.note else
      let note := label.cat.note.getD { description := "" }
      some { note with scope := note.scope ++ alternatives }
    let childLayouts := children.map Prod.fst
    let kind := ClauseTree.reviewPhraseKind label (children.any (·.2.1))
    let childLayouts := match label.cat.retainedRole with
      | some selection => if kind == some selection.selected then childLayouts.map selection.layout else childLayouts
      | none => childLayouts
    let layout := match kind with
      | some kind => .phrase kind childLayouts note
      | none => label.cat.tokenLayout
    let layout := match label, label.cat.linguistic with
      | .phrase _ kind, some category => Layout.native category (some kind) layout (dependency := label.cat.dependency)
      | .terminal _ _, some category => Layout.native category none layout note label.cat.dependency
      | _, _ => layout
    (layout, label.cat.dependency == some .conj, tokens)).1

/-- Bind the already-typed value to the selected tree. Only a missing
occurrence gives explicit absence; ambiguity or a role mismatch is an error. -/
def ClauseTree.boundValueAt (node : ClauseTree Component)
    (anchor : Anchor) (value : Value) : Option (Option Value) :=
  match node.layout.requiredAnchors.filter (fun found => found.slot == anchor.slot) with
  | [] => some none
  | [found] => if found == anchor then some (some value) else none
  | _ => none

/-- An edition-selected action marker must be on its actual source word.
Missing slots remain absent, while a moved or duplicated slot fails closed. -/
def ClauseTree.boundWordValueAt (node : ClauseTree Component)
    (anchor : Anchor) (spelling : String) (value : Value) : Option (Option Value) := do
  match ← node.boundValueAt anchor value with
  | none => return none
  | some bound =>
    let [(_, word)] := (PhraseStructure.Tree.terminals node).filter (fun (category, _) =>
      category.tokenLayout.requiredAnchors.any (fun candidate => candidate.slot == anchor.slot))
      | none
    guard (word.text == spelling)
    return some bound

/-- A first conjunct may enter or leave the phrase between printings.
Only direct, selected siblings can turn a lexical phrase into a coordination. -/
def Anchor.inSelection (a : Anchor) (hasConjunct : Bool) : Anchor :=
  if hasConjunct && a.role != .sentence then { a with role := .coordination } else a

/-- Specialize both copies of the lexical anchor after edition filtering.
The role kept by the reader is independent of this assembled occurrence. -/
def ClauseTree.selectConjuncts (tree : ClauseTree Component) : ClauseTree Component :=
  if !tree.children.any (·.value.cat.dependency == some .conj) then tree else
    RoseTree.node tree.value (tree.children.map fun child =>
      match child.value with
      | .terminal cat word =>
        match cat.anchor, cat.tokenLayout with
        | some a, .anchored b =>
          if a == b then
            let selected := a.inSelection true
            RoseTree.node (.terminal { cat with anchor := some selected, tokenLayout := .anchored selected } word) child.children
          else child
        | _, _ => child
      | _ => child)

/-- Actual lexical occurrences indexed once for a retained sentence evaluation.
Keep every duplicate and the independently computed direct-parent roles. -/
def ClauseTree.localAnchorIndex (tree : ClauseTree Component) :
    List (Anchor × Option PhraseKind × Option PhraseKind × Bool × Option RetainedRoleSelection) :=
  tree.subtrees.flatMap fun parent =>
    let coordinated := parent.children.any (·.value.cat.dependency == some .conj)
    let role := ClauseTree.reviewPhraseKind parent.value coordinated
    let base := ClauseTree.reviewPhraseKind parent.value false
    parent.children.filterMap fun child =>
      child.value.cat.anchor.map fun actual => (actual, role, base, coordinated, parent.value.cat.retainedRole)

/-- Match the authored role against the indexed selected occurrence. Missing,
ambiguous and misattached slots retain their different outcomes. -/
def ClauseTree.localIndexedValueAt
    (index : List (Anchor × Option PhraseKind × Option PhraseKind × Bool × Option RetainedRoleSelection))
    (anchor : Anchor) (value : Value) : Option (Option Value) := do
  match index.filter (fun hit => hit.1.slot == anchor.slot) with
  | [] => return none
  | [(actual, some role, base, coordinated, selectedRole)] =>
    let selected := anchor.inSelection coordinated
    guard (actual == selected)
    let expectedRole := (selectedRole.map (·.selected)).getD selected.role
    let originalBase := (selectedRole.map (·.original)).orElse fun _ => base
    guard (role == expectedRole)
    guard (anchor.role == .coordination || originalBase == some anchor.role)
    return some value
  | _ => none

/-- Read only a direct lexical child of its actual parent. -/
def ClauseTree.localValueAt (tree : ClauseTree Component) (anchor : Anchor) (value : Value) :
    Option (Option Value) :=
  ClauseTree.localIndexedValueAt tree.localAnchorIndex anchor value

/-- An edition-selected node, retaining the spelling, typed binding, and
whether the author attached the phrase as a modifier. -/
structure SelectedNode (Value : Type u) where
  spelling : String := ""
  binding : Option Value := none
  isModifier : Bool := false
  adjunctDistribution : AdjunctDistribution := .unresolved
  sourceAddress : Option (Option CnLaw.ArticleId × CnLaw.LawSource.ArticlePosition) := none
  isPunctuation : Bool := false
  isCoordinator : Bool := false

/-- An edition-selected numbered group retains its actual source location
in addition to the checked typed operand projection. -/
structure NumberedSource (Operand : Type) where
  origin : Option GornAddress
  items : List (String × RoseTree (SelectedNode Operand))

/-- A numbered phrase can determine the enclosing sentence model. Consumers
may read the actual source frames instead of reifying grammatical roles as types. -/
class NumberedSentence (Context Operand : Type) (Value : outParam Type) where
  conclusion : String
  scopeNote : String
  evaluate : ClauseTree ReviewTypeBinding → Context → NumberedSource Operand → Option Value

/-- The sibling source addresses, not a typed operand shape or the displayed
numbering token, determine the direct numbered items of a constituent. Both
retained typed projections and direct source-frame readers use this check. -/
private def numberedChildren? {Label : Type u} (parent : RoseTree Label)
    (address : Label → Option (Option CnLaw.ArticleId × CnLaw.LawSource.ArticlePosition))
    (display : Label → Option String) : Option (List (String × RoseTree Label)) :=
  if parent.children.length ≤ 1 then none else do
    let item (node : RoseTree Label) :
        Option ((Option CnLaw.ArticleId × String × Nat × List Nat) × Nat × String × RoseTree Label) := do
      let some (article, .sentence paragraph sentence path) := address node.value | none
      let some number := path.getLast? | none
      let label := match node.children.head? with
        | some child => (display child.value).getD ""
        | none => ""
      return ((article, paragraph, sentence, path.dropLast), number, label, node)
    let items ← parent.children.mapM item
    let some (owner, _, _, _) := items.head? | none
    -- A relative address inherits the selected article. It does not
    -- conflict with an explicit identity for another child of the same
    -- source parent. Conflicting explicit identities cannot form a group;
    -- the selected root is checked when resolving the printed source.
    let explicitArticles := items.filterMap (fun (actual, _, _, _) => actual.1)
    if items.all (fun (actual, _, _, _) => actual.2 == owner.2) &&
        explicitArticles.eraseDups.length ≤ 1 &&
        (items.map (fun (_, number, _, _) => number) == List.range' 1 items.length) then
      return items.map (fun (_, _, label, node) => (label, node))
    else none


/-- Resolve the direct numbered children of the actual owning source node.
Keep each original subtree and its exact occurrence for ordinary predicate,
nominal, relation and condition readers; missing bindings are then checked
by those readers rather than silently changing the numbered boundary. -/
def ClauseTree.numberedItemsAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List (GornAddress × String × ClauseTree Component)) := do
  let parent : ClauseTree Component ← tree.subtreeAt path
  let items : List (String × ClauseTree Component) ← numberedChildren? parent
    (fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) =>
      label.cat.note.bind (·.sourceAddress))
    (fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) => match label with
      | .terminal cat word => if cat.linguistic == some (.lex .PUNCT) then some word.text else none
      | _ => none)
  return items.zipIdx.map (fun ((label, node), index) =>
    (⟨path.toList ++ [index]⟩, label, node))

/-- Preserve the actual item order and phrase boundaries for a typed collection.
Readers identify words in the selected tree before this projection; punctuation
and scopes come from that same tree. -/
private def ClauseTree.numberedSelectionWithOrigin (tree : ClauseTree Component)
    (members : List (Anchor × Value)) :
    Option (GornAddress × List (String × RoseTree (SelectedNode Value))) := do
  let Reader := List (Anchor × Value) → RoseTree (SelectedNode Value) × List (Anchor × Value)
  let project := tree.fold (β := Reader) fun label children remaining =>
      let (payload, remaining) := match label, remaining with
        | .terminal cat word, _ =>
          let token : SelectedNode Value :=
            { spelling := word.text
              isPunctuation := cat.linguistic == some (.lex .PUNCT)
              isCoordinator := cat.linguistic == some (.lex .CCONJ) }
          match remaining with
          | (anchor, value) :: rest =>
            if cat.anchor.any (fun actual => Anchor.slot actual == Anchor.slot anchor) then
              ({ token with binding := some value }, rest)
            else (token, remaining)
          | [] => (token, [])
        | .phrase category kind, _ =>
          ({ isModifier := kind == .adjunction
             adjunctDistribution := (category.note.map (·.adjunctDistribution)).getD .unresolved
             sourceAddress := category.note.bind (·.sourceAddress) }, remaining)
        | _, _ => ({}, remaining)
      let (projected, rest) := children.foldl (fun (seen, pending) (visit : Reader) =>
        let (child, pending) := visit pending
        (child :: seen, pending)) ([], remaining)
      (RoseTree.node payload projected.reverse, rest)
  let (selected, []) := project members | none
  let candidate := selected.positionedSubtrees.filterMap fun (origin, parent) => do
    let items ← numberedChildren? parent (·.sourceAddress)
      (fun node => if node.isPunctuation then some node.spelling else none)
    guard (items.all (fun (_, node) => node.subtrees.any (·.value.binding.isSome)))
    guard ((parent.subtrees.filter (·.value.binding.isSome)).length == members.length)
    return (origin, items)
  let [result] := candidate | none
  return result

/-- The typed projection and all source-aware consumers share one validated
numbered group selection. -/
def ClauseTree.numberedSelection (tree : ClauseTree Component)
    (members : List (Anchor × Value)) :
    Option (List (String × RoseTree (SelectedNode Value))) :=
  (tree.numberedSelectionWithOrigin members).map Prod.snd

def ClauseTree.numberedSource (tree : ClauseTree ReviewTypeBinding)
    (members : List (Anchor × Value)) : Option (NumberedSource Value) := do
  let (origin, items) ← tree.numberedSelectionWithOrigin members
  return ⟨some origin, items⟩

/-- Render a boundary note only on a direct, final punctuation leaf of
    the selected sentence. Neither the spelling nor punctuation inside a
    subordinate phrase determines where a sentence ends. -/
def ClauseTree.components (node : ClauseTree Component) : List (SourceComponent Component) :=
  let words := PhraseStructure.Tree.yield node
  if node.value.cat.linguistic != some .S then words else
  match node.children.getLast? with
  | some (.node (.terminal cat _) []) =>
    if cat.linguistic != some (.lex .PUNCT) || cat.dependency.isSome then words else
    words.modify (words.length - 1) fun word =>
      if !word.explanation.isEmpty || !word.scopeFacets.isEmpty then word else
      { word with explanation := "标点位于本句末尾。"
                  scopeFacets := [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩] }
  | _ => words

def ClauseTree.references (source : CnLaw.LawSource.SourceText) (node : ClauseTree Component) :
    List ArticleFieldUse :=
  node.fold fun label children => label.cat.references source ++ children.flatten

private def ClauseTree.standaloneSeparator (node : ClauseTree Component) : Bool :=
  node.value.terminal?.isSome && match node.value.cat.linguistic with
  | some (.lex .CCONJ) | some (.lex .SCONJ) | some (.lex .PUNCT) => true
  | _ => false

/-- A shared-head modifier exposes its directly coordinated members, never
arbitrary descendants. A final particle closes the modifier, not a term part. -/
private def ClauseTree.sharedHeadModifierMembers (node : ClauseTree Component) :
    List (Nat × ClauseTree Component) := Id.run do
  if !(match node.value with | .phrase _ .adjunction => true | _ => false) then
    return []
  let mut members : List (Nat × ClauseTree Component) := []
  let mut position : Nat := 0
  for rawChild in node.children do
    let child : ClauseTree Component := rawChild
    let cat := child.value.cat
    let isParticle := child.value.terminal?.isSome && cat.linguistic == some (.lex .PART)
    if !child.standaloneSeparator && !isParticle then
      members := members ++ [(position, child)]
    position := position + child.components.length
  match members with
  | (_, head) :: next :: rest =>
    if head.value.cat.dependency.isNone &&
        (next :: rest).all (fun (_, child) => child.value.cat.dependency == some .conj) then
      return members
    else return []
  | _ => return []

/-- A segmented export reuses ordinary constituents. A bare conjunction or
punctuation mark separates parts, but is not one of the term's constituents.
A whole constituent may still include internal punctuation or conjunctions. -/
private def termParts (first : Nat) (children : List (ClauseTree Component))
    (selectors : List String) : Except String (List Terminology.SourceSegment) := do
  if selectors.length < 2 then throw "need at least two parts"
  let mut offset := first
  let mut segments : List (Terminology.SourceSegment × Bool) := []
  for child in children do
    let tokens := child.components
    segments := (⟨offset, tokens.length, String.join (tokens.map (·.text))⟩,
      child.standaloneSeparator) :: segments
    for (start, member) in child.sharedHeadModifierMembers do
      let components := member.components
      segments := (⟨offset + start, components.length, String.join (components.map (·.text))⟩,
        false) :: segments
    offset := offset + tokens.length
  let parts ← selectors.mapM fun text => do
    let [(segment, separator)] := segments.filter (fun (segment, _) =>
      segment.text == text && !text.isEmpty && segment.tokenCount > 0)
      | throw s!"part `{text}` must identify one direct constituent or explicit shared-head member"
    if separator then throw s!"part `{text}` is a standalone separator"
    pure segment
  if !(decide (parts.Pairwise (fun a b => a.firstToken + a.tokenCount ≤ b.firstToken))) then
    throw "parts must be distinct and in source order"
  pure parts

def ClauseTree.termPartProblems (node : ClauseTree Component) : List String :=
  node.subtrees.flatMap fun part =>
    part.value.cat.termParts.filterMap fun (term, selectors) =>
      match termParts 0 part.children selectors with
      | .ok _ => none
      | .error problem => some s!"{term.declaration}: {problem}"

def validateTermParts (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.termPartProblems
  unless problems.isEmpty do
    throwError "{String.intercalate "; " problems}"

private def segmentedEntries (source : CnLaw.LawSource.SourceText) (first : Nat)
    (children : List (ClauseTree Component))
    (exports : List (Terminology.TermId × List String)) : List Terminology.Entry :=
  exports.filterMap fun (term, selectors) => do
    let parts ← (termParts first children selectors).toOption
    let start ← parts.head?
    return { term := term
             spelling := String.join (parts.map (·.text))
             source := source
             firstToken := start.firstToken
             tokenCount := 0
             declaresTerm := true
             models := []
             sourceSegments := parts }

mutual
  /-- AI: Retain nested term order while taking positions and text from the actual tree. -/
  def ClauseTree.termEntries (source : CnLaw.LawSource.SourceText) (first : Nat) :
      ClauseTree Component → Nat × List Terminology.Entry
    | node@(RoseTree.node label children) =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.termEntriesList source first children
      let spelling := String.join (node.components.map SourceComponent.text)
      let termFirst := (label.cat.note.bind (·.termStartsAt)).map (fun name =>
        inner.filterMap fun entry =>
          if !entry.sourceSegments.isEmpty then none else
          match entry.term.declaration with
          | .str _ suffix => if Lean.Name.mkSimple suffix == name then some entry.firstToken else none
          | _ => none)
      let termSpan := match termFirst with
        | none => some (first, spelling)
        | some [start] => some (start, String.join
            ((node.components.drop (start - first)).map SourceComponent.text))
        | _ => none
      let entries := termSpan.toList.flatMap fun (start, text) =>
        label.cat.terms.map fun (term, declares, models) =>
          ⟨term, text, source, start, last - start, declares, models, [],
            label.cat.ownedOrganization.map Prod.snd, label.cat.lexicalTerm,
            label.cat.interpretationSources, label.cat.ownedOrganization.map Prod.fst, none, [], none, none, false⟩
      let lexical := if !entries.isEmpty then [] else label.cat.lexicalTerm.toList.map fun entry =>
        ⟨⟨entry.declaration⟩, spelling, source, first, last - first, true, [], [], none, some entry, [], none, none, [], none, none, false⟩
      let derived := if label.terminal?.isSome then [] else
        segmentedEntries source first children label.cat.termParts
      (last, lexical ++ entries ++ derived ++ inner)
  def ClauseTree.termEntriesList (source : CnLaw.LawSource.SourceText) (first : Nat) :
      List (ClauseTree Component) → Nat × List Terminology.Entry
    | [] => (first, [])
    | node :: rest =>
      let (next, entries) := node.termEntries source first
      let (last, tail) := ClauseTree.termEntriesList source next rest
      (last, entries ++ tail)
end

/-- AI: Edition-specific presentation is placed at the node that supplies it.
A policy can change its bindings and review prose, never the source text. -/
abbrev EditionReviewPolicy (Component : Type u) :=
  CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component)

private structure IndexedEditionReview (Component : Type u) where
  first : Nat
  last : Nat
  present : EditionReviewPolicy Component
  retained : CnLaw.LawSource.SourceText → List ArticleSubreading

mutual
  private def ClauseTree.indexedEditionReviews {Component : Type u} (first : Nat) :
      ClauseTree Component → Nat × List (IndexedEditionReview Component)
    | RoseTree.node label children =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.indexedEditionReviewsList first children
      (last, inner ++ label.cat.reviews.map fun (policy, retained) =>
        ⟨first, last, policy, retained⟩)
  private def ClauseTree.indexedEditionReviewsList {Component : Type u} (first : Nat) :
      List (ClauseTree Component) → Nat × List (IndexedEditionReview Component)
    | [] => (first, [])
    | node :: rest =>
      let (next, head) := node.indexedEditionReviews first
      let (last, tail) := ClauseTree.indexedEditionReviewsList next rest
      (last, head ++ tail)
end

/-- AI: The same word-level edition policy supplies its separately auditable readings.
The ordered source layout provides the coordinate, not the displayed text. -/
def ClauseTree.editionSubreadings (tree : ClauseTree Component)
    (source : CnLaw.LawSource.SourceText) : List (Nat × ArticleSubreading) :=
  (tree.indexedEditionReviews 0).2.flatMap fun range =>
    if range.first + 1 = range.last then (range.retained source).map (range.first, ·) else []

def ClauseTree.adaptReview {Component : Type u} (tree : ClauseTree Component) (components : List (SourceComponent Component))
    (source : CnLaw.LawSource.SourceText) : List (SourceComponent Component) :=
  let policies := (tree.indexedEditionReviews 0).2
  if policies.isEmpty then components else
    components.zipIdx.filterMap fun (component, index) => do
      let selected ← policies.foldl
        (fun current policy =>
          if policy.first ≤ index && index < policy.last then current.bind (policy.present source) else current)
        (some component)
      return { selected with text := component.text }

/-- AI: Only source-backed candidates may be reattached to a retained version.
The typed pair is attached here, not copied into the word's review value. -/
def ClauseTree.retainedCandidates {Component : Type u} {Case : Type}
    (node : ClauseTree Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  let choices := fun source =>
    if context source then
      candidateAtRetainedSource? inForce source first |>.bind fun a =>
        (candidateAtRetainedSource? inForce source second).map fun b => (a, b)
    else none
  .editionReview node
    (fun source component =>
      if context source then
        match choices source with
        | some _ => some component
        | none => none
      else some (withoutContext component))
    (fun source => match choices source with
      | some (a, b) => [.ofCandidate a, .ofCandidate b]
      | none => [])

/-- AI: Bind a reference to the particular retained reading that uses it,
without making the author reconstruct the candidate or its citation object. -/
def ClauseTree.retainedCitingCandidates {Component : Type u} {Case Value : Type}
    (anchor : Anchor) (word : SourceComponent Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (resolve : CnLaw.LawSource.SourceText → Option (ClauseFieldUse Value))
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  ClauseTree.retainedCandidates
    (.citing anchor word (fun source =>
      match resolve source with
      | none => []
      | some reference =>
        let candidates := if context source then [first, second] else [first]
        candidates.filterMap fun candidate =>
          (candidateAtRetainedSource? inForce source candidate).map fun reading =>
            ArticleFieldUse.of anchor.slot reading reference))
    inForce first second context withoutContext

/-- The overt arguments of a two-argument predicate. These are syntactic
positions, not a claim that the subject is always the legal actor. -/
structure PredicateArguments (Subject Predicate Object : Type) where
  subject : Subject
  predicate : Predicate
  object : Object
  deriving BEq, Repr

/-- A predicate phrase can own its action and object while its subject
remains an immediate sibling. This is the same grammatical frame as the
flat three-constituent clause, not a new legal relation. -/
def PredicateArguments.ofPredicate (subject : Subject) (predicate : Predicate × Object) :
    PredicateArguments Subject Predicate Object :=
  ⟨subject, predicate.1, predicate.2⟩

/-- Only operand types with a canonical interpretation compose implicitly.
For example, two natural numbers alone do not select a comparison. -/
class PhraseComposition (Input Operator : Type) (Result : outParam Type) where
  apply : Input → Operator → Result

instance : PhraseComposition (Nat × Nat) VotingThreshold.ThresholdKind VotingThreshold.RatioThreshold :=
  ⟨VotingThreshold.RatioThreshold.ofRatio⟩

end CnLaw.Syntax
