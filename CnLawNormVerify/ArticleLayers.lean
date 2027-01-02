import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Syntax.Compiler.Closed
import CnLaw.Kernel.Syntax.Source.EditionRegistry
open Lean Elab Command CnLaw.Syntax
private def leaves := [
  `CnLaw.Syntax.articleCollectedTerm,
  `CnLaw.Syntax.articleWrittenLeaf, `CnLaw.Syntax.articleWrittenReviewedLeaf,
  `CnLaw.Syntax.articleNamedLeaf, `CnLaw.Syntax.articleWrittenFieldsLeaf, `CnLaw.Syntax.articleWrittenLinkedLeaf,
  `CnLaw.Syntax.articleParentRelationLeaf,
  `CnLaw.Syntax.articleAncestorRelationLeaf]
private def isSentence (kind : SyntaxNodeKind) : Bool :=
  [`CnLaw.Syntax.articleSourceAddressInForce, `CnLaw.Syntax.articleSourceAddressAtRoot,
    `CnLaw.Syntax.articleInheritedSourceAddress, `CnLaw.Syntax.articleInheritedSourceModel,
    `CnLaw.Syntax.articleDeclaredSourceModel, `CnLaw.Syntax.articleSourceAtRoot].contains kind

-- Render the unmarked / through branch in the parent preview. A window
-- on the layer itself does not hide its own text. Real edition matching
-- remains the responsibility of the external source check.
private def laterBranch (s : Syntax) : Bool :=
  if s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then
    s[4].isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom
  else if s.isOfKind `CnLaw.Syntax.articleIndentedPhrase ||
      s.isOfKind `CnLaw.Syntax.articleCollectedTerm then
    s[3].getArgs.any (·.isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom)
  else false

private partial def quotation (s : Syntax) : String :=
  if leaves.contains s.getKind || s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then s[2].isStrLit?.getD ""
  else if let `(ClauseTree.writtenToken $_:term $word:str) := (⟨s⟩ : TSyntax `term) then
    word.getString

  else String.join (s.getArgs.toList.map fun child => if laterBranch child then "" else quotation child)
private partial def layers (f : FileMap) (s : Syntax) : List Json :=
  let nested := s.getArgs.toList.flatMap (layers f)
  let kind := s.getKind
  let sentence := isSentence kind
  if sentence || kind == `CnLaw.Syntax.articleIndentedPhrase then
    let role := if sentence then "句子" else
      match s[1].getId.toString with
      | "S" => "从句"
      | "ADP" => "介词短语"
      | "NOUN" => "名词短语"
      | "VERB" => "动词短语"
      | "PROPN" => "专名短语"
      | "ADJ" => "形容词短语"
      | other => other
    let role := if (s[2].getArgs.any fun t => t.getArgs.any fun x => x.getId == `adjunction) then
      role ++ "·修饰" else role
    let pos := f.toPosition (s.getPos?.getD ⟨0⟩)
    Json.mkObj [("line",toJson pos.line),("role",toJson role),("quotation",toJson (quotation s))] :: nested
  else nested
private partial def requestsInheritance (rhs : TSyntax `term) : Bool :=
  match rhs with
  | `(($inner:term)) => requestsInheritance inner
  | `(.fromSyntax) => true
  | _ => false

private def inheritedField (field : TSyntax `Lean.Parser.Term.structInstField) : Bool :=
  match field with
  | `(Lean.Parser.Term.structInstField| $name:ident := $rhs:term) =>
    name.getId.eraseMacroScopes == `value && requestsInheritance rhs
  | _ => false

-- The advisory runs on raw syntax. Parentheses must not hide an explicit request
-- for inheritance, and a different field or a bound value is not such a request.
private def checkInheritedFields : CommandElabM Unit := do
  let direct ← `(Lean.Parser.Term.structInstField| value := .fromSyntax)
  let wrapped ← `(Lean.Parser.Term.structInstField| value := ((.fromSyntax)))
  let other ← `(Lean.Parser.Term.structInstField| other := .fromSyntax)
  let bound ← `(Lean.Parser.Term.structInstField| value := .term x)
  unless inheritedField direct && inheritedField wrapped &&
      !inheritedField other && !inheritedField bound do
    throwError "unexpected classification of a source field"

private def checkConditionCoordinatorCoverage : CommandElabM Unit := do
  let env ← getEnv
  let cases : List (String × Bool) := [
    ("| NOUN .any\n  | NOUN \"one\"\n  | CCONJ \"or\" .any\n  | NOUN \"several\" .conj",true),
    ("| S .all as conditions\n  | S condition left\n    | VERB \"first\"\n  | CCONJ \"and\" .all\n  | S .conj condition right\n    | VERB \"second\"",true),
    ("| NOUN .all\n  | NOUN \"one\"\n  | CCONJ \"or\" .any\n  | NOUN \"several\" .conj",false),
    ("| NOUN .any\n  | CCONJ \"or\" .any\n  | NOUN \"one\"",false),
    ("| NOUN .any\n  | NOUN \"one\"\n  | CCONJ \"or\" .any",false),
    ("| NOUN .any\n  | NOUN \"one\"\n  | CCONJ \"or\" .any\n  | NOUN \"two\" .conj\n  | CCONJ \"and\" .all\n  | NOUN \"three\" .conj",false)]
  for (source,expected) in cases do
    let .ok raw := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed condition-coordinator control"
    unless raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase do
      throwError "condition-coordinator control must have a direct parent"
    let children := raw[6].getArgs
    let some marker := children.find? (fun c => c[1].getId == `CCONJ) |
      throwError "condition-coordinator control lacks a marker"
    unless directConditionCoordinator raw marker == expected do
      throwError "unexpected condition-coordinator source marker coverage"

/-- A named leaf with an explicit term link has a source declaration;
prose, an inheritance request or a different annotation is not that link.
The compiler and selected registry still verify the actual reference. -/
private def explicitAnnotationFields (note : TSyntax `term) :
    Option (Array (TSyntax `Lean.Parser.Term.structInstField)) := do
  let `({ $fields:structInstField,* }) := note | none
  let names := fields.getElems.toList.filterMap fun field =>
    match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := $_:term) => some name.getId
    | _ => none
  guard (names.length == fields.getElems.size && names.eraseDups.length == names.length)
  return fields.getElems

private def explicitNamedFields (s : Syntax) :
    Option (Array (TSyntax `Lean.Parser.Term.structInstField)) := do
  let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $[$_:articleNodeWindow]? as $_:ident , $note:term) :=
    (⟨s⟩ : TSyntax `articleIndentedLine) | none
  explicitAnnotationFields note

private def annotationValue (fields : Array (TSyntax `Lean.Parser.Term.structInstField))
    (key : Name) : Option (TSyntax `term) :=
  fields.toList.findSome? fun field => match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := $v:term) =>
      if name.getId == key then some v else none
    | _ => none

private def explicitNamedReferents (s : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str $[. $role:ident]? $[$_:articleNodeWindow]? as $name:ident , $note:term) :=
    (⟨s⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `PRON && !name.getId.isAnonymous &&
      role.all (fun r => [`nsubj,`obj,`iobj,`nmod,`obl].contains r.getId) do return false
  let some fields := explicitAnnotationFields note | return false
  unless fields.all (fun field => match field.raw with
    | `(Lean.Parser.Term.structInstField| $key:ident := $_:term) =>
      [`description,`explanation,`referentReadings].contains key.getId
    | _ => false) do return false
  let some value := annotationValue fields `referentReadings | return false
  let .ok readings := CnLaw.Syntax.Static.Closed.items CnLaw.Syntax.Static.Closed.referentReading value | return false
  return !readings.isEmpty && decide (readings.map (·.key)).Nodup &&
    (readings.filter (·.key.isNone)).length == 1 &&
    readings.all (fun row => !row.targets.isEmpty && decide row.targets.Nodup &&
      !row.reason.trimAscii.isEmpty)

-- A determiner can mark the source of an explicitly confirmed forward
-- apposition. Its host, adpositional complement and actual later supplement
-- must be present in one direct governing phrase; prose alone is not coverage.
private structure LocalPhrase where
  tag : Name
  roles : List Name
  structuralNames : List Name
  children : Array (TSyntax `articleIndentedLine)
  note : Option (TSyntax `term)

private def localPhrase (s : Syntax) : Option LocalPhrase := do
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $exports:articlePhraseExport* $children:articleIndentedLine* $[, $note:term]?) :=
    (⟨s⟩ : TSyntax `articleIndentedLine) | none
  let names := (exports.filterMap structuralExportIdent?).toList.map (·.getId)
  return ⟨tag.getId,roles.toList.map (·.getId),names,children,note⟩

private def sameOccurrence (a b : Syntax) : Bool :=
  a.getPos?.isSome && a.getPos? == b.getPos? && a.getTailPos? == b.getTailPos?

private structure StructuralAnnotation where
  names : List Name := []
  claim : Option CnLaw.Syntax.ConfirmedApposition := none

private def structuralAnnotation (note : Option (TSyntax `term)) : Option StructuralAnnotation := do
  let some note := note | return {}
  let fields ← explicitAnnotationFields note
  let ref ← match annotationValue fields `syntaxRef with
    | none => some none
    | some value => (CnLaw.Syntax.Static.Closed.optName value).toOption
  let claim ← match annotationValue fields `confirmedApposition with
    | none => some none
    | some value => (CnLaw.Syntax.Static.Closed.apposition value).toOption.map some
  return { names := ref.toList, claim }

-- Read the actual terminal annotation of a lexical model or citation.
-- Model declaration names themselves never become structural aliases.
private partial def structuralPayload (body : TSyntax `term) : Option StructuralAnnotation :=
  match body with
  | `(model $_:ident $[: $_:term]? := $_:term $[=> $rest:term]?)
  | `(use_term $_:ident as $_:ident $[=> $rest:term]?)
  | `(use_term $_:ident $[=> $rest:term]?) =>
    match rest with
    | some note => structuralPayload note
    | none => some {}
  | _ => structuralAnnotation (some body)

private def qualifyStructuralNames (owner : Option Name) (names : List Name) : List Name :=
  names ++ (owner.toList.flatMap fun current => names.map (current ++ ·))

private def sourceAnnotation (owner : Option Name) (s : Syntax) : Option StructuralAnnotation := do
  if let some phrase := localPhrase s then
    let note ← structuralAnnotation phrase.note
    return {note with names := (qualifyStructuralNames owner phrase.structuralNames ++ note.names).eraseDups}
  match (⟨s⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $[$_:articleNodeWindow]? as $name:ident $[, $note:term]?) =>
    let note ← structuralAnnotation note
    return {note with names := (qualifyStructuralNames owner [name.getId] ++ note.names).eraseDups}
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $_:articleNodeWindow $[=> $body:term]?) =>
    match body with
    | some body => structuralPayload body
    | none => some {}
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $[export_term $_:ident]? => $body:term) =>
    structuralPayload body
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? , $note:term) =>
    structuralAnnotation (some note)
  | `(articleIndentedLine| | $_:ident $_:str [] $[$_:articleNodeWindow]? $[, $note:term]?)
  | `(articleIndentedLine| | $_:ident $_:str $[$_:articleNodeWindow]? use_term $_:ident $[, $note:term]?) =>
    structuralAnnotation note
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]?) => some {}
  | _ => none

private partial def sourceOccurrences (s : Syntax) : List Syntax :=
  if isSentence s.getKind then
    (s.getArgs.back?.map (·.getArgs.toList)).getD [] |>.flatMap sourceOccurrences
  else
    match localPhrase s with
    | none => [s]
    | some p => s :: p.children.toList.flatMap (fun c => sourceOccurrences c.raw)

private def explicitAppositionDeterminer (governor adposition host marker : Syntax)
    (sentence : Syntax := .missing) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident) :=
    (⟨marker⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `DET && role.getId == `det do return false
  let some h := localPhrase host | return false
  let some a := localPhrase adposition | return false
  let some g := localPhrase governor | return false
  unless h.tag == `NOUN && h.roles == [`obl] &&
    a.tag == `ADP && a.roles == [`adjunction,`obl] &&
    [`S,`VERB].contains g.tag && !containsVersionedNode governor do return false
  let #[det,head] := h.children | return false
  unless sameOccurrence det.raw marker && head.raw[1].getId == `NOUN &&
    head.raw[2].isStrLit?.isSome && head.raw[3].getArgs.isEmpty do return false
  let owner := if isSentence sentence.getKind && sentence[2].isIdent then
    some sentence[2].getId else none
  let scope := if isSentence sentence.getKind then sentence else governor
  let some hostAnnotation := sourceAnnotation owner host | return false
  let some claim := hostAnnotation.claim | return false
  unless !hostAnnotation.names.isEmpty && claim.reading == .specifies &&
    !hostAnnotation.names.contains claim.supplement do return false
  let #[prep,complement] := a.children | return false
  unless prep.raw[1].getId == `ADP && prep.raw[2].isStrLit?.isSome &&
    sameOccurrence complement.raw host do return false
  let some ai := g.children.findIdx? (fun c => sameOccurrence c.raw adposition) | return false
  let endpoints := g.children.zipIdx.filter fun (c,_) =>
    (sourceAnnotation owner c.raw).any (fun note => note.names.contains claim.supplement)
  let #[(supplement,si)] := endpoints | return false
  let some target := localPhrase supplement.raw | return false
  let some targetAnnotation := sourceAnnotation owner supplement.raw | return false
  let some occurrences := (sourceOccurrences scope).mapM (sourceAnnotation owner) | return false
  unless hostAnnotation.names.all (fun anchor =>
      (occurrences.filter (fun note => note.names.contains anchor)).length == 1) &&
    (occurrences.filter (fun note => note.names.contains claim.supplement)).length == 1 &&
    (occurrences.filter (fun note => note.claim.any (·.supplement == claim.supplement))).length == 1 do
      return false
  return ai < si && target.tag == `NOUN && target.roles == [`appos] &&
    targetAnnotation.claim.isNone

private def explicitNamedTermReference (s : Syntax) : Bool := Id.run do
  let some fields := explicitNamedFields s | return false
  return fields.all (fun field => match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := $_:term) =>
      [`description,`explanation,`value].contains name.getId
    | _ => false) && fields.any fun field =>
    match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := .term $target:ident) =>
      name.getId == `value && !target.getId.isAnonymous
    | _ => false

/-- An explicit named expiry is source-reference coverage, not an inferred
deadline or an observed fact. Only the two genuinely supported lexical
roles and closed source names qualify; selected-source audit checks the
actual earlier target. -/
private def explicitNamedDeadline (s : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident as $name:ident , $note:term) :=
    (⟨s⟩ : TSyntax `articleIndentedLine) | return false
  unless role.getId == `advmod && !name.getId.isAnonymous do return false
  let some fields := explicitAnnotationFields note | return false
  unless fields.all (fun field => match field.raw with
    | `(Lean.Parser.Term.structInstField| $key:ident := $_:term) =>
      [`description,`explanation,`deadlineSource].contains key.getId
    | _ => false) do return false
  let some value := annotationValue fields `deadlineSource | return false
  match value with
  | `(.specifiedBy $target:term) =>
    return tag.getId == `ADV && (CnLaw.Syntax.Static.Closed.nameLit target).toOption.any (!·.isAnonymous)
  | `(.expiredFrom $target:term) =>
    return [`ADV,`VERB].contains tag.getId && (CnLaw.Syntax.Static.Closed.nameLit target).toOption.any (!·.isAnonymous)
  | _ => return false

private def explicitNamedCollective (owner s : Syntax) : Bool := Id.run do
  unless directCollectiveModifier owner s do return false
  let some fields := explicitNamedFields s | return false
  return fields.all (fun field => match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := $_:term) =>
      [`description,`explanation,`adjunctDistribution].contains name.getId
    | _ => false) && fields.any fun field =>
    match field.raw with
    | `(Lean.Parser.Term.structInstField| $name:ident := .collective) =>
      name.getId == `adjunctDistribution
    | _ => false

private def checkDeclaredReferenceCoverage : CommandElabM Unit := do
  let env ← getEnv
  let deadlines : List (String × Bool) := [
    ("| VERB \"expires\" .advmod as expiry, { deadlineSource := .expiredFrom `period }",true),
    ("| ADV \"overdue\" .advmod as expiry, { deadlineSource := .expiredFrom `period }",true),
    ("| ADV \"within\" .advmod as marker, { deadlineSource := .specifiedBy `order }",true),
    ("| VERB \"within\" .advmod as marker, { deadlineSource := .specifiedBy `order }",false),
    ("| VERB \"expires\" .obj as expiry, { deadlineSource := .expiredFrom `period }",false),
    ("| NOUN \"expires\" .advmod as expiry, { deadlineSource := .expiredFrom `period }",false),
    ("| VERB \"expires\" .advmod as expiry, { explanation := \"only prose\" }",false)]
  for (source,expected) in deadlines do
    let .ok raw := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed deadline reference control"
    unless explicitNamedDeadline raw == expected do throwError "unexpected deadline reference coverage"
  let referents : List (String × Bool) := [
    ("| PRON \"they\" as who, { referentReadings := [⟨none, [`a], \"default\"⟩, ⟨some `many, [`a,`b], \"wide\"⟩] }",true),
    ("| NOUN \"they\" as who, { referentReadings := [⟨none, [`a], \"default\"⟩] }",false),
    ("| PRON \"they\" as who, { referentReadings := [⟨none, [], \"default\"⟩] }",false),
    ("| PRON \"they\" as who, { referentReadings := [⟨none, [`a,`a], \"default\"⟩] }",false),
    ("| PRON \"they\" as who, { referentReadings := [⟨none, [`a], \"default\"⟩, ⟨none, [`b], \"other\"⟩] }",false),
    ("| PRON \"they\" as who, { referentReadings := [⟨some `many, [`a], \"wide\"⟩] }",false),
    ("| PRON \"they\" as who, { referentReadings := [⟨none, [`a], \"\"⟩] }",false),
    ("| PRON \"they\" as who, { explanation := \"only prose\" }",false)]
  for (source,expected) in referents do
    let .ok leaf := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed referent coverage control"
    unless explicitNamedReferents leaf == expected do
      throwError "unexpected declared referent coverage"
  let core := "| VERB\n  | ADP .adjunction .obl\n    | ADP \"by\"\n    | NOUN .obl\n      , { syntaxRef := some `host, confirmedApposition := some { supplement := `members, reading := .specifies } }\n      | DET \"following\" .det\n      | NOUN \"staff\" => model staff : ObjectId := ⟨\"staff\"⟩\n  | VERB \"compose\"\n  | PUNCT \":\"\n  | NOUN .appos\n    , { syntaxRef := some `members }\n    | NOUN \"director\""
  let native := (core.replace
    "| NOUN .obl\n      , { syntaxRef := some `host,"
    "| NOUN .obl as host as hostAlias\n      , { syntaxRef := some `legacyHost,").replace
    "| NOUN .appos\n    , { syntaxRef := some `members }"
    "| NOUN .appos as members as membersAlias\n    , { syntaxRef := some `legacyMembers }"
  let cases : List (String × Bool) := [(core,true),
    (native,true),
    (native.replace "supplement := `members" "supplement := `legacyMembers",true),
    (native.replace "supplement := `members" "supplement := `fixture.members",true),
    (native ++ "\n| NOUN \"outside\" as hostAlias",false),
    (native ++ "\n| NOUN \"outside\" as members",false),
    (core ++ "\n| NOUN \"outside\" => model host : ObjectId := ⟨\"other\"⟩",true),
    (native.replace "syntaxRef := some `legacyHost" "syntaxRef := some `host",true),
    (native.replace "| NOUN \"director\"" "| NOUN \"director\" as hostAlias",false),
    (native.replace "| NOUN \"director\"" "| NOUN \"director\" as members",false),
    (native.replace "| NOUN \"director\"" "| NOUN \"director\" , { syntaxRef := some `legacyHost }",false),
    (native.replace "| NOUN .appos as members as membersAlias\n    , { syntaxRef := some `legacyMembers }"
      "| NOUN .appos model members",false),
    (core.replace "supplement := `members" "supplement := `missing",false),
    (core.replace "reading := .specifies" "reading := .identifies",false),
    (core.replace "NOUN .appos" "NOUN .nmod",false),
    (core.replace "DET \"following\" .det" "DET \"following\" .obj",false),
    (core ++ "\n  | NOUN .appos\n    , { syntaxRef := some `members }\n    | NOUN \"other\"",false)]
  for (source,expected) in cases do
    let wrapped := "| S fixture source 1 \"1\"\n" ++
      String.intercalate "\n" ((source.splitOn "\n").map ("  " ++ ·))
    let .ok raw := Parser.runParserCategory env `articleSentenceSpec wrapped |
      throwError "malformed forward apposition control"
    let sentence := normalizeArticleReviewOrder raw
    let some root := sentence.getArgs.back?.bind (fun children => children.getArgs[0]?) |
      throwError "missing governing source"
    let some g := localPhrase root | throwError "missing governing phrase"
    let some a := g.children[0]? | throwError "missing adposition"
    let some ap := localPhrase a.raw | throwError "missing adpositional geometry"
    let some h := ap.children[1]? | throwError "missing host"
    let some hp := localPhrase h.raw | throwError "missing host geometry"
    let some det := hp.children[0]? | throwError "missing determiner"
    unless explicitAppositionDeterminer root a.raw h.raw det.raw sentence == expected do
      throwError "unexpected forward apposition coverage"

private def checkExplicitSourceSpellingCoverage : CommandElabM Unit := do
  let env ← getEnv
  let cases : List (String × Bool) := [
    ("| NOUN .nsubj through .old use_term prior.term\n  | NOUN \"subject\"",true),
    ("| NOUN use_term prior.term\n  | NOUN \"subject\"\n  | NOUN \"another\"",false),
    ("| NOUN use_term prior.term\n  | PROPN \"subject\"",false),
    ("| NOUN\n  | NOUN \"subject\"",false)]
  for (source,expected) in cases do
    let .ok owner := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed citation-spelling control"
    unless owner.isOfKind `CnLaw.Syntax.articleIndentedPhrase do
      throwError "citation-spelling control lacks its parent"
    let some child := owner[6].getArgs[0]? | throwError "citation-spelling control lacks its child"
    unless directCitationSpelling owner child == expected do
      throwError "unexpected citation-spelling coverage"
  let named : List (String × Bool) := [
    ("| PRON \"it\" as antecedent, { value := .term prior.term, explanation := \"actual\" }",true),
    ("| VERB \"suffer\" as event, { explanation := \"actual\", value := .term prior.event }",true),
    ("| PRON \"it\" as antecedent, { explanation := \"only prose\" }",false),
    ("| PRON \"it\" as antecedent, { value := .fromSyntax }",false),
    ("| PRON \"it\" as antecedent, { value := .term prior.term, value := .term prior.other }",false)]
  for (source,expected) in named do
    let .ok leaf := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed named-reference control"
    unless explicitNamedTermReference leaf == expected do
      throwError "unexpected named-term coverage"


private def checkExplicitGeometryCoverage : CommandElabM Unit := do
  let env ← getEnv
  let discourse : List (String × Bool × Bool) := [
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | ADJ \"clear\"\n  | PART \"indeed\" .discourse",true,false),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | VERB\n    | VERB \"acts\"\n    | PART \"indeed\" .discourse",true,true),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | S\n    | NOUN \"B\" .nsubj\n    | VERB \"acts\"\n    | VERB \"results\"\n    | PART \"indeed\" .discourse",true,true),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | PART \"indeed\" .discourse\n  | ADJ \"clear\"",false,false),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | ADJ \"clear\"\n  | PART \"indeed\" .case",false,false),
    ("| S\n  | NOUN \"A\" .nsubj\n  | VERB\n    | VERB \"acts\"\n    | PART \"indeed\" .discourse",false,true),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | VERB\n    | PART \"indeed\" .discourse\n    | VERB \"acts\"",false,true),
    ("| S\n  | NOUN \"A\" .nsubj\n  | AUX \"is\" .cop\n  | VERB\n    | VERB \"acts\"\n    | VERB \"competes\"\n    | PART \"indeed\" .discourse",false,true)]
  for (source,expected,nested) in discourse do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed copular discourse control"
    unless root.isOfKind `CnLaw.Syntax.articleIndentedPhrase do
      throwError "copular discourse control lacks clause"
    let owner ← if nested then do
      let some part := root[6].getArgs.find? (·.isOfKind `CnLaw.Syntax.articleIndentedPhrase) |
        throwError "copular discourse control lacks complement"
      pure part
    else pure root
    let some marker := owner[6].getArgs.find? (fun c => c[1].getId == `PART) |
      throwError "copular discourse control lacks actual particle"
    unless directCopularDiscourse (if nested then root else .missing) owner marker == expected do
      throwError "unexpected copular discourse coverage"
  let collective : List (String × Bool) := [
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .advmod as marker, { adjunctDistribution := .collective }\n  | VERB \"develop\"",true),
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .advmod as marker, { explanation := \"prose\" }\n  | VERB \"develop\"",false),
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .advmod as marker, { adjunctDistribution := .distributive }\n  | VERB \"develop\"",false),
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .obj as marker, { adjunctDistribution := .collective }\n  | VERB \"develop\"",false),
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .advmod as marker, { adjunctDistribution := .collective }\n  | VERB \"develop\"\n  | VERB \"compete\"",false),
    ("| S\n  | NOUN \"groups\" .nsubj\n  | ADV \"jointly\" .advmod as marker, { adjunctDistribution := .collective, adjunctDistribution := .distributive }\n  | VERB \"develop\"",false)]
  for (source,expected) in collective do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed collective control"
    let some marker := root[6].getArgs.find? (fun c => c[1].getId == `ADV) |
      throwError "collective control lacks actual adverb"
    unless explicitNamedCollective root marker == expected do
      throwError "unexpected collective modifier coverage"


private def checkCaseGeometryCoverage : CommandElabM Unit := do
  let env ← getEnv
  let cases : List (String × Bool) := [
    ("| NOUN\n  | ADP .adjunction .nmod\n    | ADP \"toward\"\n    | NOUN \"target\" .obl\n  | PART \"suffix\" .case\n  | NOUN \"transition\"",true),
    ("| NOUN\n  | ADP .adjunction .nmod\n    | ADP \"toward\"\n    | NOUN \"target\" .obj\n  | PART \"suffix\" .case\n  | NOUN \"transition\"",false),
    ("| NOUN\n  | ADP .adjunction .nmod\n    | ADP \"toward\"\n    | ADP \"from\"\n    | NOUN \"target\" .obl\n  | PART \"suffix\" .case\n  | NOUN \"transition\"",false),
    ("| S .xcomp\n  | ADJ \"precise\" .advmod\n  | ADJ \"effective\" .advmod\n  | PART \"suffix\" .case\n  | VERB \"execute\"\n  | NOUN \"law\" .obj",true),
    ("| S .xcomp\n  | ADJ \"precise\" .amod\n  | PART \"suffix\" .case\n  | VERB \"execute\"",false),
    ("| S .xcomp\n  | ADJ \"precise\" .advmod\n  | PART \"suffix\" .case\n  | VERB \"execute\"\n  | VERB \"compete\"",false),
    ("| S .xcomp\n  | VERB \"execute\"\n  | ADJ \"precise\" .advmod\n  | PART \"suffix\" .case",false)]
  for (source,expected) in cases do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed case geometry control"
    let some marker := root[6].getArgs.find? (fun c => c[1].getId == `PART) |
      throwError "case geometry control lacks actual suffix"
    unless directCaseMarker root marker == expected do
      throwError "unexpected case geometry coverage"
  let grouped := "| NOUN .adjunction .nmod\n  | NOUN .adjunction .nmod\n    | PROPN \"owner\"\n  | NOUN\n    | NOUN \"first\"\n    | PUNCT \",\"\n    | NOUN \"second\" .conj\n  | PART \"of\" .case"
  for (source,expected) in [(grouped,true),
      (grouped.replace "NOUN .adjunction .nmod\n  | NOUN" "NOUN .adjunction .obl\n  | NOUN",false),
      (grouped.replace "NOUN \"second\" .conj" "NOUN \"second\"",false),
      (grouped.replace "NOUN \"second\" .conj" "VERB \"second\" .conj",false),
      (grouped ++ "\n  | NOUN \"competing\"",false),
      (grouped ++ "\n  | PART \"another\" .case",false),
      (grouped.replace "| PART \"of\" .case" "| PART \"of\" .obj",false),
      (grouped.replace "| NOUN\n    | NOUN \"first\"" "| NOUN .obj\n    | NOUN \"first\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed projected nominal case control"
    let some marker := root[6].getArgs.find? (fun c => c[1].getId == `PART) |
      throwError "missing actual projected nominal suffix"
    unless directCaseMarker root marker == expected &&
        !directCaseMarker (root[6].getArgs[0]!) marker do
      throwError "unexpected projected nominal case coverage"

private def checkGroupedConditionSuffixCoverage : CommandElabM Unit := do
  let env ← getEnv
  let grouped := "| S .conditional .all\n  | S .advcl .all\n    | VERB .all\n      | VERB condition act\n        | VERB \"act\"\n    | PART \"suffix\" .mark"
  for (source,expected) in [(grouped,true),
      (grouped.replace "S .conditional .all" "S .all",false),
      (grouped.replace "S .advcl .all" "S .acl .all",false),
      (grouped.replace "condition act" "",false),
      (grouped.replace ".mark" ".obj",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed grouped condition suffix control"
    let some owner := root[6].getArgs[0]? | throwError "missing actual grouped scope"
    let some suffix := owner[6].getArgs.back? | throwError "missing actual suffix"
    unless directGroupedConditionalSuffix root owner suffix == expected do
      throwError "unexpected grouped condition suffix coverage"
  let circum := "| ADP .adjunction .obl\n  | ADP \"in\"\n  | NOUN .obl\n    | NOUN \"area\"\n    | ADP \"inside\" .case"
  for (source,expected) in [(circum,true),
      (circum.replace "ADP .adjunction .obl" "ADP .adjunction .obj",false),
      (circum.replace "NOUN .obl" "NOUN .obj",false),
      (circum.replace "ADP \"inside\" .case" "ADP \"inside\" .obl",false),
      (circum.replace "NOUN \"area\"" "NOUN \"area\"\n    | NOUN \"competing\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed circumposition suffix control"
    let some owner := root[6].getArgs[1]? | throwError "missing actual nominal"
    let some suffix := owner[6].getArgs.back? | throwError "missing actual suffix"
    unless directCircumpositionSuffix root owner suffix == expected do
      throwError "unexpected circumposition suffix coverage"
  let numeric := "| NOUN .obj\n  | NUM .nummod\n    | NUM \"five\"\n  | PART \"of\" .case\n  | NOUN \"fee\""
  for (source,expected) in [(numeric,true),
      (numeric.replace ".nummod" ".obj",false),
      (numeric ++ "\n  | NOUN \"competing\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed quantity suffix control"
    let some suffix := root[6].getArgs[1]? | throwError "missing actual quantity suffix"
    unless directCaseMarker root suffix == expected do
      throwError "unexpected quantity suffix coverage"

private def checkScopedDelimiterCoverage : CommandElabM Unit := do
  let env ← getEnv
  let cases : List (String × Bool × Bool) := [
    ("| S .adjunction .advcl\n  | SCONJ \"from\" .mark\n  | VERB \"happens\"\n  | PART \"after\" .mark => model timing : Tense.Connective.Relation := .after",true,false),
    ("| S .adjunction .advcl\n  | SCONJ \"from\" .mark\n  | VERB \"happens\"\n  | PART \"after\" .mark",false,false),
    ("| S .adjunction .advcl\n  | SCONJ \"from\" .mark\n  | VERB \"happens\"\n  | VERB \"competes\"\n  | PART \"after\" .mark => model timing : Tense.Connective.Relation := .after",false,false),
    ("| S .adjunction .acl\n  | SCONJ \"from\" .mark\n  | VERB \"happens\"\n  | PART \"after\" .mark => model timing : Tense.Connective.Relation := .after",false,false),
    ("| S .exception\n  | ADP \"except\" .mark\n  | NOUN condition evidence\n    | NOUN \"case\"\n  | ADP \"outside\" .case",true,true),
    ("| S .exception\n  | ADP \"except\" .mark\n  | NOUN\n    | NOUN \"case\"\n  | ADP \"outside\" .case",false,false),
    ("| S\n  | ADP \"except\" .mark\n  | NOUN condition evidence\n    | NOUN \"case\"\n  | ADP \"outside\" .case",false,false),
    ("| S .exception\n  | ADP \"except\" .mark\n  | NOUN condition evidence\n    | NOUN \"case\"\n  | ADP \"outside\" .obj",false,false)]
  for (source,first,last) in cases do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed scoped delimiter control"
    unless root.isOfKind `CnLaw.Syntax.articleIndentedPhrase do
      throwError "scoped delimiter lacks direct parent"
    let children := root[6].getArgs
    unless (children[0]?.any (fun c => directScopedDelimiter root c)) == first &&
      (children.back?.any (fun c => directScopedDelimiter root c)) == last do
      throwError "unexpected scoped delimiter coverage"



/-- A literal whole nominal already has a semantic source. Its unique
unmarked lexical head need not duplicate the model, provided its other
children are explicit nominal modifiers or the actual grammatical suffix.
This checks the declaration using the shared closed-data decoder, not an
identity inferred from the head's spelling. -/
private def directBoundNominalHead (owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
      $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  let `(articleIndentedLine| | $headTag:ident $_:str) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `NOUN && headTag.getId == `NOUN &&
      !containsVersionedNode owner && children.size > 1 do return false
  let #[spec] := specs | return false
  let `(articlePhraseExport| model $name:ident : $ty:term := $value:term) := spec | return false
  let ctx : CnLaw.Syntax.Static.Closed.Context :=
    { types := fun n => if [`ObjectId,`CnLaw.Objects.ObjectId,`_root_.CnLaw.Objects.ObjectId].contains n
        then [`CnLaw.Objects.ObjectId] else []
      symbols := fun _ _ => [] }
  let .ok (.atom binding) := CnLaw.Syntax.Static.Closed.field ctx name.getId (some ty.raw) (some value.raw)
    | return false
  unless binding.identity.isSome && binding.referent.isNone && binding.meaning.isNone do return false
  let some last := children.back? | return false
  unless sameOccurrence child last.raw do return false
  -- Do not infer a head through a competing, unmarked or coordinated child.
  let qualifiers := children.extract 0 (children.size-1)
  return qualifiers.all (fun part =>
    if part.raw[1].getId == `PART then directCaseMarker owner part.raw
    else match part with
      | `(articleIndentedLine| | $kind:ident $_:str . $role:ident $[export_term $_:ident]? => $body:term) =>
        -- A genuine lexical modifier can be a direct child too. Require
        -- the correct dependency and an explicit typed identity/reference;
        -- a bare token, prose, or a competing head is not coverage.
        let typedRole := ([`NOUN,`PROPN].contains kind.getId && role.getId == `nmod) ||
          (kind.getId == `ADJ && role.getId == `amod)
        typedRole && (match body with
          | `(model $n:ident : $t:term := $v:term $[=> $_:term]?) =>
            match CnLaw.Syntax.Static.Closed.field ctx n.getId (some t.raw) v.raw with
            | .ok (.atom value) => value.identity.isSome && value.referent.isNone && value.meaning.isNone
            | _ => false
          | `(use_term $target:ident as $_:ident $[=> $_:term]?)
          | `(use_term $target:ident $[=> $_:term]?) => !target.getId.isAnonymous
          | _ => false)
      | `(articleIndentedLine| | $kind:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
          $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
        ([`ADP,`NOUN,`ADJ,`S,`VERB].contains kind.getId &&
          roles.any (fun r => [`nmod,`amod,`acl].contains r.getId))
      | _ => false)

/-- These are coverage controls only; the checked selected source remains
the authority for whole identity and the actual attached clause. -/
private def checkNominalGeometryCoverage : CommandElabM Unit := do
  let env ← getEnv
  let whole := "| NOUN .obj model transition : ObjectId := ⟨\"transition\"⟩\n  | ADP .adjunction .nmod\n    | ADP \"from\"\n    | NOUN \"A\" .obl\n  | PART \"of\" .case\n  | NOUN \"transition\""
  for (source,expected) in [(whole,true),
      (whole.replace " : ObjectId := ⟨\"transition\"⟩" "",false),
      (whole.replace "ADP .adjunction .nmod" "ADP .adjunction .obj",false),
      (whole ++ "\n  | NOUN \"competing\"",false),
      (whole.replace "NOUN \"transition\"" "NOUN \"transition\" .conj",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed whole-nominal control"
    let some head := root[6].getArgs.back? | throwError "missing head"
    unless directBoundNominalHead root head == expected do throwError "unexpected complete nominal coverage"
  let lexical := "| NOUN .nsubj model activity : ObjectId := ⟨\"agriculturalProduction\"⟩\n  | NOUN \"agriculture\" .nmod => model domain : ObjectId := ⟨\"agriculture\"⟩\n  | NOUN \"production\""
  for (source,expected) in [(lexical,true),
      (lexical.replace "model domain : ObjectId := ⟨\"agriculture\"⟩" "use_term prior.agriculture as domain",true),
      (lexical.replace "model domain : ObjectId := ⟨\"agriculture\"⟩" "{ explanation := \"prose\" }",false),
      (lexical.replace " .nmod => model domain : ObjectId := ⟨\"agriculture\"⟩" " .nmod",false),
      (lexical.replace ".nmod => model" ".obj => model",false),
      (lexical.replace ".nmod => model" ".conj => model",false),
      (lexical.replace "NOUN .nsubj model activity : ObjectId := ⟨\"agriculturalProduction\"⟩" "NOUN .nsubj",false),
      (lexical.replace "\n  | NOUN \"production\"" "\n  | NOUN \"competing\"\n  | NOUN \"production\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed lexical modifier whole-nominal control"
    let some head := root[6].getArgs.back? | throwError "missing head"
    unless directBoundNominalHead root head == expected do
      throwError "unexpected lexical modifier whole-nominal coverage"
  let clausal := "| NOUN\n  | NOUN .adjunction .nmod\n    | S\n      | NOUN \"A\" .nsubj\n      | VERB \"acts\"\n    | ADP \"under\" .case\n    | PART \"of\" .case\n  | NOUN \"place\""
  for (source,expected) in [(clausal,true),
      (clausal.replace "ADP \"under\" .case" "ADP \"under\" .case => model scene : CnLaw.PredicativeNominalContent := .underEventContext",true),
      (clausal.replace "NOUN .adjunction .nmod" "NOUN .adjunction .obj",false),
      (clausal.replace "NOUN \"A\" .nsubj" "NOUN \"A\" .obj",false),
      (clausal.replace "ADP \"under\" .case" "ADP \"under\" .obl",false),
      (clausal ++ "\n  | NOUN \"competing\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed clausal nominal control"
    let some owner := root[6].getArgs[0]? | throwError "missing clause attachment"
    let some marker := owner[6].getArgs.back? | throwError "missing suffix"
    unless directClausalNominalSuffix root owner marker == expected do
      throwError "unexpected clausal suffix coverage"
    let some relation := owner[6].getArgs[1]? | throwError "missing independent relation"
    unless !directClausalNominalSuffix root owner relation do
      throwError "an independent adposition must not inherit suffix coverage"

private def checkRetainedNominalCoverage : CommandElabM Unit := do
  let env ← getEnv
  let source := "| NOUN .nsubj as scope\n  | NOUN through .old as first\n    | NOUN \"A\"\n  | CCONJ \"and\" through .old as link1\n  | NOUN retained_from .middle through .middle as second\n    | NOUN \"B\"\n  | CCONJ \"and\" retained_from .middle through .middle as link2\n  | NOUN category NOUN .conj through .middle\n    | NOUN \"C\""
  let cases : List (String × Bool) := [(source,true),
    (source.replace "CCONJ \"and\" through .old" "CCONJ \"and\" through .wrong",false),
    (source.replace "category NOUN .conj" "category NOUN .nmod",false),
    (source.replace "CCONJ \"and\" retained_from" "ADV \"and\" retained_from",false),
    (source ++ "\n  | NOUN \"extra\"",false)]
  for (text,expected) in cases do
    let .ok raw := Parser.runParserCategory env `articleIndentedLine text |
      throwError "malformed retained nominal coordination control"
    let some marker := raw[6].getArgs[1]? | throwError "missing retained connector"
    unless directRetainedNominalCoordinator raw marker == expected do
      throwError "unexpected retained nominal coordination coverage"

/-- Keep the actual parser controls at the same production compile gate.
The inventory recognizes this one exact command, not arbitrary run_cmd.
Each independent positive/negative control still runs in its original order. -/
private def checkArticleLayerParserControls : CommandElabM Unit := do
  checkInheritedFields
  checkConditionCoordinatorCoverage
  checkDeclaredReferenceCoverage
  checkExplicitSourceSpellingCoverage
  checkExplicitGeometryCoverage
  checkCaseGeometryCoverage
  checkGroupedConditionSuffixCoverage
  checkScopedDelimiterCoverage
  checkNominalGeometryCoverage
  checkRetainedNominalCoverage

run_cmd checkArticleLayerParserControls

-- The same canonical registry ordinal map is used for source geometry.
private abbrev GeometryScope := CnLaw.Edition.SourceAliases × CnLaw.Syntax.Static.Interval

private def articleGeometryScope (aliases : CnLaw.Edition.SourceAliases) (command : Syntax) :
    Option GeometryScope := do
  let `(formalized_article $_:ident retained_from $first:term $[through $last:term]?
       $[source $_:articleRootSource]? where $_:articleSentenceSpec*) := command | none
  return (aliases, ← (SourceWindow.bounds aliases.size aliases.spellings.find? (some first) last).toOption)

-- Read only the node's own window or grammar variant, not the windows of
-- its independently selected descendants. The original decoder decides
-- the interval. Unknown category overrides retain conservative rejection.
private def geometryActive (domain : CnLaw.Edition.SourceAliases)
    (ordinal : Nat) (node : Syntax) : Option Bool := do
  let direct := node.getArgs.flatMap fun child =>
    if child.getKind == nullKind then child.getArgs else #[child]
  guard (!direct.any (·.isOfKind `CnLaw.Syntax.articleRetainedPhraseCategory))
  let windows := direct.filter fun w =>
    w.isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom ||
      w.isOfKind `CnLaw.Syntax.articleNodeWindowThrough
  match windows.toList with
  | [] => some true
  | [window] => return (← (SourceWindow.nodeWindow domain.size domain.spellings.find? ⟨window⟩).toOption).contains ordinal
  | _ => none

-- All actual selected editions of this sentence must retain the same
-- legitimate marker relationship. A stable parent is required here;
-- a windowed ancestor may not donate an outside source role.
private def retainedGeometryCoverage (scope : Option GeometryScope)
    (outer owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless (tag.getId == `AUX && role.getId == `cop) ||
      (tag.getId == `PART && role.getId == `discourse) ||
      (tag.getId == `ADP && role.getId == `case) do return false
  let some (domain, window) := scope | return false
  unless window.first ≤ window.last && window.last < domain.size do return false
  return (List.range (window.last - window.first + 1)).all fun offset =>
    let active := geometryActive domain (window.first + offset)
    active owner == some true && active child == some true &&
      (directCopulaMarker owner child (some active) ||
       (active outer == some true && directCopularDiscourse outer owner child (some active)) ||
       directCaseMarker owner child (some active))

private def checkRetainedGeometryCoverage : CommandElabM Unit := do
  let env ← getEnv
  let .ok registry := Parser.runParserCategory env `command
    "edition_family for registered \"geometry-control\" titled \"Geometry control\" where\n  enacted (\"2000-01-01\", 20000101)\n  amended (\"2001-01-01\", 20010101) (\"2002-01-01\", 20020101)" |
    throwError "malformed retained geometry registry control"
  let some aliases ← liftMacroM (CnLaw.Edition.sourceAliasesOfSyntax registry) |
    throwError "retained geometry control requires an actual registry domain"
  let scope : Option GeometryScope := some (aliases, ⟨0, 2⟩)
  let copular := "| S\n  | NOUN \"subject before\" .nsubj through .enacted2000\n  | NOUN \"subject after\" .nsubj retained_from .amended2001\n  | AUX \"copula\" .cop\n  | ADJ \"quality\"\n  | PART \"discourse\" .discourse"
  for (source, expected) in [(copular, true),
      (copular.replace "retained_from .amended2001" "retained_from .enacted2000", false),
      (copular.replace ".nsubj retained_from" ".obj retained_from", false),
      (copular.replace ".amended2001" ".unknownEdition", false),
      (copular.replace "| ADJ \"quality\"" "| ADJ \"quality\"\n  | ADJ \"competing\"", false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed retained copular control"
    for pos in [`AUX, `PART] do
      let some marker := root[6].getArgs.find? (fun c => c[1].getId == pos) |
        throwError "missing retained copular control marker"
      unless retainedGeometryCoverage scope .missing root marker == expected &&
          !retainedGeometryCoverage none .missing root marker do
        throwError "unexpected retained copular geometry coverage"
  let nested := "| S\n  | NOUN \"subject\" .nsubj\n  | ADV \"focus\" .advmod through .enacted2000\n  | AUX \"copula\" .cop\n  | S\n    | VERB \"act\"\n    | NOUN \"old object\" .obj through .amended2001\n    | NOUN \"new object\" .obj retained_from .amended2002\n    | PART \"discourse\" .discourse"
  for (source, expected) in [(nested,true),
      (nested.replace "PART \"discourse\" .discourse" "PART \"discourse\" .obj",false),
      (nested.replace "VERB \"act\"" "NOUN \"not a predicate\"",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed retained embedded copular control"
    let some owner := root[6].getArgs.back? | throwError "missing retained complement"
    let some marker := owner[6].getArgs.back? | throwError "missing retained complement marker"
    unless retainedGeometryCoverage scope root owner marker == expected do
      throwError "unexpected retained embedded copular coverage"
  let circum := "| ADP .adjunction .obl\n  | ADP \"in\"\n  | NOUN \"area one\" .obl through .amended2001\n  | NOUN \"area two\" .obl retained_from .amended2002\n  | ADP \"inside\" .case"
  for (source, expected) in [(circum,true),
      (circum.replace "through .amended2001" "through .amended2002",false),
      (circum.replace "retained_from .amended2002" "retained_from .unknownEdition",false),
      (circum.replace ".case" ".obj",false)] do
    let .ok root := Parser.runParserCategory env `articleIndentedLine source |
      throwError "malformed retained case geometry control"
    let some marker := root[6].getArgs.back? | throwError "missing retained case marker"
    unless retainedGeometryCoverage scope .missing root marker == expected do
      throwError "unexpected retained case geometry coverage"

run_cmd checkRetainedGeometryCoverage

-- An authored spelling and POS alone is not a semantic binding.
-- This is a finding list, not a proof of coverage or of rule consumption.
private partial def bareLeaves (f : FileMap) (s : Syntax)
    (owner : Option (Nat × String) := none) (windows : List (String × Option String) := [])
    (parent : Syntax := .missing) (grandparent : Syntax := .missing)
    (greatGrandparent : Syntax := .missing) (sentence : Syntax := .missing)
    (geometry : Option GeometryScope := none) : List Json :=
  let geometry := if isSentence s.getKind then geometry.bind fun (domain, window) => do
      let (selected, _) ← (SourceWindow.itemScope domain.size domain.spellings.find? window s).toOption
      return (domain, window.intersect selected)
    else geometry
  let sentence := if isSentence s.getKind then s else sentence
  let owner := if s.getKind == `CnLaw.Syntax.articleIndentedPhrase || isSentence s.getKind then
    some ((f.toPosition (s.getPos?.getD ⟨0⟩)).line, quotation s)
    else owner
  let finding := fun (tag quote reason : String) =>
    let pos := f.toPosition (s.getPos?.getD ⟨0⟩)
    if quote.isEmpty then [] else
      [Json.mkObj [("line", toJson pos.line), ("role", toJson tag), ("quotation", toJson quote),
        ("reason", toJson reason), ("ownerLine", toJson (owner.map Prod.fst)), ("ownerText", toJson (owner.map Prod.snd)),
        ("versionWindows", toJson (windows.reverse.map fun (first, last) =>
          Json.mkObj [("from", toJson first), ("through", toJson last)]))]]
  if s.isOfKind `CnLaw.Syntax.articleWrittenLeaf then
    -- An unresolved collection must never fall back to grammar-only coverage.
    let collected := s[1].getId == `CCONJ && parent.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      parent[4].getArgs.any (fun spec => spec[0].getAtomVal == "as")
    let covered := if directCitationSpelling parent s || directConditionCoordinator parent s ||
      explicitAppositionDeterminer greatGrandparent grandparent parent s sentence ||
      directBoundNominalHead parent s || directClausalNominalSuffix grandparent parent s then true
      else if collected then (collectionLink? ⟨parent⟩ ⟨s⟩).isSome
      else (s[3].getArgs.isEmpty &&
        (if s[1].getId == `CCONJ then directCoordinationMarker parent s
         else directGrammarMarker parent s[1].getId)) || directScopedDelimiter parent s || directCaseMarker parent s || directCircumpositionSuffix grandparent parent s || directGroupedConditionalSuffix grandparent parent s || directRelativeMarker grandparent parent s || directConditionalSuffix grandparent parent s || directCopulaMarker parent s || directCopularDiscourse grandparent parent s ||
      retainedGeometryCoverage geometry grandparent parent s
    if covered then [] else
    finding s[1].getId.toString (s[2].isStrLit?.getD "") "spelling-only"
  else if s.isOfKind `CnLaw.Syntax.articleNamedLeaf then
    if explicitNamedTermReference s || explicitNamedCollective parent s || explicitNamedReferents s || explicitNamedDeadline s ||
      directRetainedNominalCoordinator parent s then [] else
      finding s[1].getId.toString (s[2].isStrLit?.getD "") "spelling-only"
  else if s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then
    match (⟨s⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $tag:ident $word:str $[. $_:ident]? $_:articleNodeWindow $[=> $body:term]?) =>
      if body.isNone then finding tag.getId.toString word.getString "windowed-spelling-only" else []
    | _ => []
  else if s.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf then
    match (⟨s⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $tag:ident $word:str $[. $_:ident]? , { $fields:structInstField,* }) =>
      if fields.getElems.any inheritedField then
        finding tag.getId.toString word.getString "unverified-inheritance"
      else []
    | _ => []
  else
    -- Only transparent parser containers may separate the two lines.
    let direct := if s.isOfKind nullKind then parent else s
    let outer := if s.isOfKind nullKind then grandparent else parent
    let third := if s.isOfKind nullKind then greatGrandparent else grandparent
    s.getArgs.toList.flatMap (fun child => bareLeaves f child owner windows direct outer third sentence geometry)

/-- The body of a scoped command remains subject to the same layer audit. -/
private partial def scopedCommandBody (command : Syntax) : Syntax :=
  if command.isOfKind `Lean.Parser.Command.in then scopedCommandBody command[2]
  else command

private def styleFinding (f : FileMap) (kind : String) (s : Syntax) : Json :=
  let position := f.toPosition (s.getPos?.getD ⟨0⟩)
  Json.mkObj [("line", toJson position.line), ("kind", toJson kind),
    ("text", toJson (s.reprint.getD "").trimAscii.toString)]

/-- Match authored attribute syntax, before any article macro generates declarations. -/
private partial def handwrittenModelAttributes (f : FileMap) (s : Syntax) : List Json :=
  let name :=
    if s.isOfKind `Lean.Parser.Term.attrInstance then
      let attr := s[1]
      if attr.isOfKind `CnLaw.LegalModel.legal_auxiliary then `legal_auxiliary
      else if attr.isOfKind `Lean.Parser.Attr.simple then attr[0].getId
      else .anonymous
    else if s.isOfKind `Lean.Parser.Command.eraseAttr then s[1].getId
    else .anonymous
  if [`legal_model, `legal_auxiliary].contains name then
    [styleFinding f s!"handwritten {name} attribute in formalized article file" s]
  else
    s.getArgs.toList.flatMap (handwrittenModelAttributes f)

/-- Only authored syntax is inspected. Locals named applies and consumer
projections are legitimate, as are query implementations outside articles. -/
private partial def authoredRulePlans (f : FileMap) (s : Syntax) : List Json :=
  if s.isIdent && [`CompiledCondition, `CnLaw.Syntax.CompiledCondition, `_root_.CnLaw.Syntax.CompiledCondition].any
      (fun n => n.isPrefixOf s.getId) then
    [styleFinding f "handwritten compiled condition in article" s]
  else
    match (⟨s⟩ : TSyntax `Lean.Parser.Term.structInstField) with
    | `(Lean.Parser.Term.structInstField| $name:ident := $_:term) =>
      if [`applies, `blocked].contains name.getId then
        [styleFinding f "handwritten rule applicability or exception field" s]
      else s.getArgs.toList.flatMap (authoredRulePlans f)
    | _ => s.getArgs.toList.flatMap (authoredRulePlans f)

/-- A direct literal already supplies the token. Grammar-only retained markers
can inherit their real relation without a handwritten token constructor. -/
private partial def literalWordWrappers (f : FileMap) (s : Syntax) : List Json :=
  match (⟨s⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_rel:ident]? => $body:term) =>
    if directReview body then
      [styleFinding f "redundant ClauseTree.word wrapper; write a comma annotation on the word node" s]
    else []
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_rel:ident]? $_window:articleNodeWindow
      => $body:term) =>
    if directReview body (grammarOnly := true) then
      [styleFinding f "redundant ClauseTree.word wrapper; keep the edition range and inherit the relation with []" s]
    else []
  | _ => s.getArgs.toList.flatMap (literalWordWrappers f)
where
  directReview (body : TSyntax `term) (grammarOnly : Bool := false) : Bool :=
    match body with
    | `(($value:term)) => directReview value grammarOnly
    | `($constructor:ident { $fields:structInstField,* }) =>
      ([`ClauseTree.word, `CnLaw.Syntax.ClauseTree.word, `_root_.CnLaw.Syntax.ClauseTree.word]
        |>.contains constructor.getId) &&
      (!grammarOnly || fields.getElems.any fun field =>
        match field with
        | `(Lean.Parser.Term.structInstField| value := .fromSyntax) => true
        | _ => false)
    | _ => false

private partial def suppressedDeprecations (f : FileMap) (s : Syntax) : List Json :=
  if [`Lean.Parser.Command.set_option, `Lean.Parser.Term.set_option,
      `Lean.Parser.Tactic.set_option].contains s.getKind &&
      [`linter.deprecated, `linter.deprecated.syntax, `linter.deprecated.module].contains s[1].getId &&
      (s[3] matches .atom _ "false") then
    [styleFinding f "disabled deprecation diagnostic" s]
  else
    s.getArgs.toList.flatMap (suppressedDeprecations f)

private partial def usesLet (s : Syntax) : Bool :=
  [`Lean.Parser.Term.let, `Lean.Parser.Term.doLet, `Lean.Parser.Term.doLetArrow, `Lean.Parser.Term.doLetElse,
   `Lean.Parser.Term.doLetExpr, `Lean.Parser.Term.doLetRec, `Lean.Parser.Term.doLetMetaExpr].contains
    s.getKind || s.getArgs.any usesLet

private partial def manualSentenceValues (f : FileMap) (s : Syntax) : List Json :=
  if s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel then
    scan s[6]
  else if s.isOfKind `CnLaw.Syntax.articleInheritedSourceModel then
    scan s[5]
  else s.getArgs.toList.flatMap (manualSentenceValues f)
where
  scan (s : Syntax) : List Json :=
    match (⟨s⟩ : TSyntax `Lean.Parser.Term.structInstField) with
    | `(Lean.Parser.Term.structInstField| $name:ident := $rhs:term) =>
      if name.getId == `value && usesLet rhs.raw then
        [styleFinding f "hand-built sentence value" s]
      else []
    | _ => s.getArgs.toList.flatMap scan

-- Ignore source offsets and comments while preserving tokens and identifier identity.
private partial def modelSyntaxKey : Syntax → Json
  | .missing => .null
  | .atom _ token => toJson token
  | .ident _ _ id _ => toJson id.toString
  | .node _ kind args => .arr #[toJson kind.toString, .arr (args.map modelSyntaxKey)]

private structure ModelBodyFeatures where
  localBindings : Bool := false
  caseAnalysis : Bool := false
  lambda : Bool := false
  collection : Bool := false
  record : Bool := false
  application : Bool := false
  references : NameSet := {}
  deriving Inhabited

private def ModelBodyFeatures.merge (a b : ModelBodyFeatures) : ModelBodyFeatures :=
  { localBindings := a.localBindings || b.localBindings
    caseAnalysis := a.caseAnalysis || b.caseAnalysis
    lambda := a.lambda || b.lambda
    collection := a.collection || b.collection
    record := a.record || b.record
    application := a.application || b.application
    references := b.references.toList.foldl (fun acc n => acc.insert n) a.references }

private partial def modelBodyFeatures (s : Syntax) (locals : NameMap Name) : ModelBodyFeatures :=
  if s.isOfKind `Lean.Parser.Term.byTactic then {}
  else
    let isLet := [`Lean.Parser.Term.let, `Lean.Parser.Term.doLet, `Lean.Parser.Term.doLetArrow,
      `Lean.Parser.Term.doLetElse, `Lean.Parser.Term.doLetExpr, `Lean.Parser.Term.doLetRec,
      `Lean.Parser.Term.doLetMetaExpr, `Lean.Parser.Term.let_fun].contains s.getKind
    let branches := [`Lean.Parser.Term.match, `termIfThenElse, `termDepIfThenElse,
      `termIfLet, `boolIfThenElse].contains s.getKind
    let collection := s.isOfKind `Lean.Parser.Term.tuple ||
      (match (⟨s⟩ : TSyntax `term) with
       | `([$items:term,*]) => !items.getElems.isEmpty
       | _ => false)
    -- A single-field literal (e.g. an ObjectId) is not structural wiring.
    let record := s.isOfKind `Lean.Parser.Term.structInst ||
      (match (⟨s⟩ : TSyntax `term) with
       | `(⟨$items:term,*⟩) => items.getElems.size > 1
       | _ => false)
    let initial : ModelBodyFeatures :=
      { localBindings := isLet, caseAnalysis := branches
        lambda := s.isOfKind `Lean.Parser.Term.fun
        collection, record, application := s.isOfKind `Lean.Parser.Term.app
        references := if s.isIdent then
          match locals.find? s.getId with
          | some name => ({} : NameSet).insert name
          | none => {}
        else {} }
    s.getArgs.foldl (fun features child => features.merge (modelBodyFeatures child locals)) initial

private def authoredModel? (node : Syntax) : Option (Name × Syntax × Syntax) :=
  if node.isOfKind `CnLaw.Syntax.articleNodeModel then
    some (node[2].getId, node[3], node[5])
  else if node.isOfKind `CnLaw.Syntax.articleSourceAddressInForce && !node[7].getArgs.isEmpty then
    -- Keep the declaration in the inventory even if the compiler, not
    -- the author, supplies its expression.
    some (node[7][1].getId, node[7][2], node[7][3].getArgs.back?.getD .missing)
  else if let `(articlePhraseExport| model $name:ident $[: $ty:term]? := $value:term) :=
      (⟨node⟩ : TSyntax `articlePhraseExport) then
    some (name.getId, (ty.map (·.raw)).getD .missing, value.raw)
  else if let `(articlePhraseExport| model $name:ident) :=
      (⟨node⟩ : TSyntax `articlePhraseExport) then
    some (name.getId, .missing, .missing)
  else none

private def sourceValues (sentence : Syntax) : Array Syntax := Id.run do
  let source :=
    if sentence.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel then sentence[6]
    else if sentence.isOfKind `CnLaw.Syntax.articleInheritedSourceModel then sentence[5]
    else .missing
  let mut results := #[]
  for node in source.topDown do
    if let `(Lean.Parser.Term.structInstField| $name:ident := $_:term) :=
        (⟨node⟩ : TSyntax `Lean.Parser.Term.structInstField) then
      if name.getId == `value then results := results.push node
  return results

/-- The inventory uses the same closed-data decoder as author lowering.
For a style shape probe, an identifier in a reference argument is a symbolic
occurrence, never a certified legal source. Only the registry can establish
its existence, type, authority and selected edition. Existing alias selectors
and arbitrary applications are still reviewed as possible manual assembly. -/
private def nativeDataKind (env : Environment) (opened : List Name)
    (name : Name) (rawType value : Syntax) : Option String := do
  let ty := if rawType.getNumArgs == 2 && rawType[0].isAtom &&
      rawType[0].getAtomVal == ":" then rawType[1] else rawType
  let types := fun n =>
    let candidates := (n :: opened.map (· ++ n)).eraseDups
    candidates.filter fun full => (env.find? full).isSome
  let ctx : CnLaw.Syntax.Static.Closed.Context :=
    { types, symbols := fun _ _ => [.occurrence] }
  match CnLaw.Syntax.Static.Closed.field ctx name (if ty.isMissing then none else some ty)
      (some value) with
  | .ok (.atom _) => some "closedLiteral"
  | .ok (.enumeration ..) => some "closedLiteral"
  | .ok (.distribution _) => some "closedLiteral"
  | .ok (.link (.alias _ _ (.categoryDeclaration _))) => some "sourceBoundDeclaration"
  | _ => none

/-- Inventory every explicit source model before authoring macros erase its
source range. A candidate identifies computation or a possible manual
dependency assembly, not a proof that the legal meaning is derivable. -/
private def modelInventory (env : Environment) (opened : List Name) (f : FileMap) (command : Syntax) : Array Json := Id.run do
  let mut results := #[]
  for sentence in command.topDown do
    unless isSentence sentence.getKind do continue
    let owner := command[1].getId ++ sentence[2].getId
    let mut models := #[]
    for node in sentence.topDown do
      if let some (name, ty, value) := authoredModel? node then
        models := models.push (node, name, ty, value)
    let mut names := models.map (fun (_, name, _, _) => name)
    for node in sentence.topDown do
      if let `(articlePhraseExport| as $id:ident $[: $_:term]?) :=
          (⟨node⟩ : TSyntax `articlePhraseExport) then names := names.push id.getId
      if node.isOfKind `CnLaw.Syntax.articleUseModel then
        names := names.push node[4].getId
    let locals := names.foldl (fun (lookup : NameMap Name) name =>
      ((lookup.insert name name).insert (sentence[2].getId ++ name) name).insert (owner ++ name) name) {}
    let sourceModels := (sourceValues sentence).filterMap fun node =>
      match (⟨node⟩ : TSyntax `Lean.Parser.Term.structInstField) with
      | `(Lean.Parser.Term.structInstField| $_:ident := $value:term) =>
        some (node, `value, Syntax.missing, value.raw)
      | _ => none
    for (node, name, ty, value) in models ++ sourceModels do
      let mut arrows := 0
      for part in ty.topDown do
        if part.isOfKind `Lean.Parser.Term.arrow then arrows := arrows + 1
      let features := modelBodyFeatures value locals
      let refs := features.references.toList.map Name.toString
      let wiring := !refs.isEmpty &&
        (features.collection || features.record || features.application || features.lambda)
      let derivedConstructor := value.isMissing ||
        (match (⟨node⟩ : TSyntax `articlePhraseExport) with
        | `(articlePhraseExport| model $_:ident := $operation:term) => operation.raw.isIdent
        | _ => false)
      let manualCandidate := !derivedConstructor &&
        (features.localBindings || features.caseAnalysis || features.lambda ||
          features.collection || features.record || features.application || wiring || arrows >= 3)
      -- Only the established complexity policy and explicit conditional or
      -- composite local-model assembly enter the added/changed style gate.
      -- The wider inventory remains reviewable without declaring semantic
      -- choices invalid merely because they use Lean terms.
      let gate := !derivedConstructor && (features.localBindings || features.caseAnalysis ||
        arrows >= 3 || (wiring && (features.collection || features.lambda || refs.length > 1)))
      -- Only direct closed data can lose a review advisory. Never relax the
      -- existing strict gate or hide the original syntactic feature flags.
      let nativeData := if manualCandidate && !gate && !features.localBindings &&
          !features.caseAnalysis && !features.lambda && !features.collection then
        nativeDataKind env opened name ty value else none
      let candidate := manualCandidate && nativeData.isNone
      let line := (f.toPosition (node.getPos?.getD ⟨0⟩)).line
      results := results.push (Json.mkObj <| [
        ("line", toJson line), ("owner", toJson owner.toString), ("model", toJson name.toString),
        ("sentence", toJson sentence[2].getId.toString),
        ("localBindings", toJson features.localBindings), ("caseAnalysis", toJson features.caseAnalysis),
        ("functionArrows", toJson arrows), ("lambda", toJson features.lambda),
        ("collection", toJson features.collection), ("record", toJson features.record),
        ("application", toJson features.application), ("sourceReferences", toJson refs),
        ("derivedConstructor", toJson derivedConstructor), ("candidate", toJson candidate),
        ("gateCandidate", toJson gate),
        ("key", Json.arr #[toJson node.getKind.toString, modelSyntaxKey ty, modelSyntaxKey value])] ++
        (nativeData.map (fun kind => [("nativeData", toJson kind)])).getD [])
  return results

def CnLawNormVerify.parseArticleLayers (env : Environment) (path : String) (includeStyle : Bool)
    (aliases : Option CnLaw.Edition.SourceAliases := none) : IO Json := do
  let input ← IO.FS.readFile path
  let context := Parser.mkInputContext input path
  let (_, initial, messages) ← Parser.parseHeader context
  let mut state := initial
  let mut messages := messages
  -- Do not feed parser-recovery nodes into positional syntax walkers.
  -- Even a late file error invalidates an otherwise partial inventory.
  let mut commands : Array Syntax := #[]
  repeat
    let (command, next, log) := Parser.parseCommand context { env, options := {} } state messages
    messages := log
    if Parser.isTerminalCommand command then break
    state := next
    commands := commands.push command
  if messages.hasErrors then
    let diagnostics ← messages.toList.mapM fun msg => msg.toString
    return Json.mkObj [("parseError", toJson true), ("diagnostics", toJson diagnostics),
      ("articles", Json.arr #[]), ("style", Json.arr #[]), ("modelInventory", Json.arr #[]),
      ("syntaxUsage", Json.arr #[]), ("modelAdvisories", Json.arr #[])]
  let mut result := []
  let mut style := []
  let mut inventory : Array Json := #[]
  let mut syntaxUsage : Array Json := #[]
  let mut opened : List Name := []
  let mut namespaceOpens : List (List Name) := []
  for command in commands do
    if command.isOfKind `Lean.Parser.Command.namespace || command.isOfKind `Lean.Parser.Command.section then
      namespaceOpens := opened :: namespaceOpens
    else if command.isOfKind `Lean.Parser.Command.end then
      if let previous :: rest := namespaceOpens then
        opened := previous
        namespaceOpens := rest
    else if command.isOfKind `Lean.Parser.Command.open && command[1].isOfKind `Lean.Parser.Command.openSimple then
      opened := opened ++ (command[1][0].getArgs.toList.filterMap fun n => if n.isIdent then some n.getId else none)
    if includeStyle then
      -- Count actual parsed source forms, not keyword text in comments or
      -- strings, and not the compiler's synthesized syntax.
      for node in command.topDown do
        let kind := node.getKind
        if (`CnLaw.Syntax).isPrefixOf kind || (`CnLaw.Edition).isPrefixOf kind then
          if let some pos := node.getPos? then
            syntaxUsage := syntaxUsage.push (Json.mkObj [
              ("kind", toJson kind.toString),
              ("line", toJson (context.fileMap.toPosition pos).line)])
      style := (suppressedDeprecations context.fileMap command).reverse ++ style
      style := (handwrittenModelAttributes context.fileMap command).reverse ++ style
    let command := scopedCommandBody command
    if command.isOfKind `CnLaw.Syntax.formalizedArticleCmd then
      let source := command
      let command := normalizeArticleReviewOrder command
      let lines := layers context.fileMap command
      if includeStyle then
        inventory := inventory ++ modelInventory env opened context.fileMap command
        style := (authoredRulePlans context.fileMap command).reverse ++ style
        style := (manualSentenceValues context.fileMap command).reverse ++ style
        style := (literalWordWrappers context.fileMap command).reverse ++ style
      let start := (context.fileMap.toPosition (source.getPos?.getD ⟨0⟩)).line
      let stop := (context.fileMap.toPosition (source.getTailPos?.getD ⟨0⟩)).line
      result := Json.mkObj [("article", toJson command[1].getId.toString),
        ("start", toJson start), ("end", toJson stop),
        ("layers", toJson lines), ("bareLeaves", toJson (bareLeaves context.fileMap command
          (geometry := aliases.bind (articleGeometryScope · command))))] :: result
    else if includeStyle && command.isOfKind `Lean.Parser.Command.declaration then
      style := styleFinding context.fileMap "declaration outside formalized_article" command :: style
  if includeStyle then
    return Json.mkObj [("articles", toJson result.reverse), ("style", toJson style.reverse),
      ("parseError", toJson messages.hasErrors), ("modelInventory", toJson inventory),
      ("syntaxUsage", toJson syntaxUsage),
      ("modelAdvisories", toJson (inventory.filter fun row => (match row.getObjValAs? Bool "candidate" with | .ok true => true | _ => false)))]
  return toJson result.reverse

def CnLawNormVerify.articleLayerInputs : IO (List String × Bool) := do
  let some manifest ← IO.getEnv "CNLAW_ARTICLE_LAYER_INPUT" |
    throw <| IO.userError "set CNLAW_ARTICLE_LAYER_INPUT to a list of source files"
  let paths := (← IO.FS.readFile manifest).splitOn "\n" |>.filterMap fun line =>
    let path := if line.endsWith "\r" then (line.dropEnd 1).toString else line
    if path.isEmpty then none else some path
  return (paths, (← IO.getEnv "CNLAW_ARTICLE_STYLE") == some "1")

elab "#articleLayers" : command => do
  let env ← getEnv
  unless env.header.moduleNames.contains `CnLaw.Kernel.Syntax.Reference.Interpretations do
    throwError "legacy article audit requires the original interpretation parser environment"
  let (paths, includeStyle) ← CnLawNormVerify.articleLayerInputs
  let results ← paths.mapM fun path => do
    return (path, ← CnLawNormVerify.parseArticleLayers env path includeStyle)
  liftIO <| IO.println (Json.mkObj results).compress
