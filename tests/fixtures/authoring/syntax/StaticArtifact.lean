import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Compiler.StaticRoster

/-! Synthetic two-edition data; not a real statute or authority token. -/
namespace StaticArtifactFixture
open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact

-- Resource, duplicate-key, and unknown-field controls.
#guard withinDepth 2 "{\"n\":\"[\\\"}]\",\"x\":[]}".toUTF8
#guard !withinDepth 1 "[[]]".toUTF8
#guard !withinDepth 8 "[}".toUTF8

private def examplePacket : Packet := ⟨schemaVersion,"fixture",[],[]⟩
#guard (decode 1024 (encode examplePacket)).isOk
#guard (match decode 1024 (encode {examplePacket with schema := 6}) with
  | .error msg => msg == "unsupported schema"
  | .ok _ => false)
#guard !(decode 1024 (encode {examplePacket with schema := 1})).isOk
#guard !(decode 1024 (encode {examplePacket with schema := 2})).isOk
#guard (match decode 1024 (encode {examplePacket with schema := 3}) with
  | .error msg => msg == "unsupported schema"
  | .ok _ => false)
#guard (match decode 1024 (encode {examplePacket with schema := 4}) with
  | .error msg => msg == "unsupported schema"
  | .ok _ => false)
#guard (match decode 1024 (encode {examplePacket with schema := 5}) with
  | .error msg => msg == "unsupported schema"
  | .ok _ => false)
#guard !(decode 1 (encode examplePacket)).isOk
#guard !(decode 1024 ("{\"schema\":" ++ toString schemaVersion ++ ",\"schema\":" ++
  toString schemaVersion ++ ",\"instrument\":\"fixture\",\"editions\":[],\"articles\":[]}")).isOk
#guard !(decode 1024 ("{\"schema\":" ++ toString schemaVersion ++
  ",\"instrument\":\"fixture\",\"editions\":[],\"articles\":[],\"unknown\":1}")).isOk
#guard !(decode 1024 (encode examplePacket ++ "\n")).isOk


private def articleOrdinals := Edition.EditionOrdinals.from [false,true]
private structure Family where
  instrument : String
private structure PreparedInput where
  family : Family
private def articlePreparedWindows : PreparedInput := ⟨⟨"fixture"⟩⟩

formalized_article demo retained_from false where
  | S claim source 1 "1"
    | NOUN "甲" .nsubj => model registeredLaw : LawSource.LawIdentity := (.registered "fixture.referenced")
    | VERB
      | VERB "做" => model duty : NKind := .duty => { explanation := "合成义务" }
      | NOUN "乙" .obj => model pendingLaw : LawSource.LawIdentity := (.pending "fixture.referenced" "Hypothetical instrument")
    | PUNCT "。"

-- Keep the actual source binding and its stable identity distinct from
-- a referent classification, anonymous binding, or normative meaning.
-- The same static source constructors accept independent scripts; this
-- deliberately does not claim to tokenize or parse an unannotated language.
formalized_article identityFixture retained_from false where
  | S english source 2 "1"
    | NOUN "worker" => model owner : CnLaw.Objects.ObjectId := ⟨"fixture.worker"⟩
  | S chinese source 2 "2"
    | NOUN "劳动者" => model owner : CnLaw.Objects.ObjectId := ⟨"fixture.劳动者"⟩
  | S arabic source 2 "3"
    | NOUN "عامل" => model owner : CnLaw.Objects.ObjectId := ⟨"fixture.عامل"⟩
  | S japanese source 2 "4"
    | NOUN "労働者" => model owner : CnLaw.Objects.ObjectId := ⟨"fixture.労働者"⟩

-- Universal, type-parametric constructor equalities, independent of any
-- author source spelling, position, law, edition, or test sample length.
example : literalAttachment = ({} : Attachment) := rfl

example (cat : PhraseStructure.Cat) (dep : Option UD.DepRel) (adj : Bool)
    (distribution : AdjunctDistribution) :
    literalLabel cat dep adj distribution =
      { category := cat, dependency := dep, adjunction := adj, distribution := distribution } := rfl

example {G V : Type} (shape : Shape) (grammar : G)
    (names : List Name) (value : Option V) :
    literalRow shape grammar names value =
      (⟨shape,grammar,names,value,none,none,.premise,[]⟩ : Row G V) := rfl

example {G V : Type} (row : Row G V) :
    literalTimed row = (⟨row,none,[],false⟩ : TimedRow G V) := rfl

example {G V : Type} (shape : Shape) (grammar : G)
    (names : List Name) (value : Option V) :
    literalTimedRow shape grammar names value =
      (⟨⟨shape,grammar,names,value,none,none,.premise,[]⟩,none,[],false⟩ : TimedRow G V) := rfl

example {G V : Type} (shape : Shape) (grammar : G) :
    literalBareTimedRow (V := V) shape grammar =
      (⟨⟨shape,grammar,[],none,none,none,.premise,[]⟩,none,[],false⟩ : TimedRow G V) := rfl

example {α : Type} (a b c d : α) (tail : List α) :
    literalList4 a b c d tail = a :: b :: c :: d :: tail := rfl

example (declaration : Name) (id : CnLaw.Objects.ObjectId) :
    literalIdentityBinding declaration id =
      (⟨some declaration,some id,none,none⟩ : SourcePayloadBinding) := rfl

private def unregisteredIdentityBinding (declaration : Name)
    (identity : CnLaw.Objects.ObjectId) : SourcePayloadBinding :=
  literalIdentityBinding declaration identity

run_cmd do
  let env ← getEnv
  let some body := (env.find? ``identityFixture).bind (·.value?)
    | throwError "missing authored identity binding"
  unless Lower.StaticRoster.canonicalStaticArticleBody env body &&
      body.getUsedConstants.contains ``literalIdentityBinding do
    throwError "actual authored identity did not use the shared literal"
  let forged := body.replace fun node =>
    if node.isConstOf ``literalIdentityBinding then some (mkConst ``unregisteredIdentityBinding) else none
  if Lower.StaticRoster.canonicalStaticArticleBody env forged then
    throwError "unregistered identity binding constructor accepted"

-- All genuine field combinations retain the ordinary typed constructor if
-- any optional field differs. Compare each expression to the unchanged
-- derived constructor using Lean's actual definitional equality.
run_cmd do
  let id : CnLaw.Objects.ObjectId := ⟨"fixture.owner"⟩
  let only : SourcePayloadBinding := ⟨some `claim.owner, some id, none, none⟩
  let otherId := { only with identity := some ⟨"fixture.other"⟩ }
  let otherName := { only with declaration := some `claim.other }
  let presentEmpty := { only with identity := some (CnLaw.Objects.ObjectId.ofString "") }
  let presentAnonymous := { only with declaration := some .anonymous }
  let cases : List (SourcePayloadBinding × Bool) :=
    [(only,true),(otherId,true),(otherName,true),(presentEmpty,true),(presentAnonymous,true),
     ({only with declaration := none},false),
     ({only with identity := none},false),
     ({only with referent := some (.object id)},false),
     ({only with referent := some (.category ⟨"fixture.class"⟩ id)},false),
     ({only with referent := some .unidentified},false),
     ({only with meaning := some (.lawIdentity (.registered "fixture.referenced"))},false)]
  let verify : SourcePayloadBinding → Bool → Lean.Elab.Command.CommandElabM Unit :=
    fun value compact => do
      let actual := toExpr value
      unless actual.getUsedConstants.contains ``literalIdentityBinding == compact do
        throwError "shared identity constructor used for non-identity data"
      let ordinary := instToExprSourcePayloadBinding.toExpr value
      let equal ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isDefEq actual ordinary
      unless equal do throwError "identity binding projection changed a typed field"
  for (value,compact) in cases do
    verify value compact
  -- Exhaust every optional-field presence mask with independent values,
  -- including encoded names with numeric and string components and mixed
  -- scripts. No classification is guessed from any of these spellings.
  let declarations : List (Option Name) :=
    [none,some .anonymous,some (.str .anonymous "droit"),
      some (.num (.str .anonymous "权利") 7)]
  let identities : List (Option CnLaw.Objects.ObjectId) :=
    [none,some ⟨""⟩,some ⟨"droit.résident"⟩,some ⟨"حق.عامل"⟩,some ⟨"法.権利"⟩]
  let referents : List (Option CnLaw.Objects.ObjectRef) :=
    [none,some .unidentified,some (.object id),some (.category ⟨"fixture.category"⟩ id)]
  let meanings : List (Option SourceAtomicMeaning) :=
    [none,some (.lawIdentity (.registered "fixture.referenced")),
      some (.lawIdentity (.pending "fixture.pending" "unverified"))]
  for declaration in declarations do
    for identity in identities do
      for referent in referents do
        for meaning in meanings do
          verify ⟨declaration,identity,referent,meaning⟩
            (declaration.isSome && identity.isSome && referent.isNone && meaning.isNone)
  for (left,right) in [(only,otherId),(only,otherName),
      (presentEmpty,{presentEmpty with identity := none}),
      (presentAnonymous,{presentAnonymous with declaration := none})] do
    let equal ← Lean.Elab.Command.liftTermElabM do
      Lean.Meta.isDefEq (toExpr left) (toExpr right)
    if equal then throwError "distinct or absent identity field was collapsed"

-- The actual author projection uses only the shared typed literal
-- constructors. An equivalent but unregistered callable is not a literal.
private def unregisteredTimedRow {G V : Type} (shape : Shape) (grammar : G) : TimedRow G V :=
  literalBareTimedRow shape grammar

private def unregisteredList4 {α : Type} (a b c d : α) (tail : List α) : List α :=
  literalList4 a b c d tail

run_cmd do
  let env ← getEnv
  let some info := env.find? ``demo | throwError "missing authored declaration"
  let some body := info.value? | throwError "missing authored data"
  unless Lower.StaticRoster.canonicalStaticArticleBody env body do
    throwError "compact article is not canonical literal data"
  let refs := body.getUsedConstants
  unless refs.contains ``literalBareTimedRow && refs.contains ``literalTimedRow &&
      refs.contains ``literalLabel && refs.contains ``literalList4 do
    throwError "actual author did not use compact literal constructors"
  let forged := body.replace fun node =>
    if node.isConstOf ``literalBareTimedRow then some (mkConst ``unregisteredTimedRow) else none
  unless !Lower.StaticRoster.canonicalStaticArticleBody env forged do
    throwError "unregistered compact callable was accepted"
  let forgedList := body.replace fun node =>
    if node.isConstOf ``literalList4 then some (mkConst ``unregisteredList4) else none
  unless !Lower.StaticRoster.canonicalStaticArticleBody env forgedList do
    throwError "unregistered list callable was accepted"

-- Compare the compact reflection against an independently constructed
-- ordinary List.cons expression, including a distinct final tail, and use
-- Lean's definitional equality (not a separately interpreted packet).
private def plainRowsExpr {G V : Type} [ToExpr G] [ToExpr V]
    (rows : List (TimedRow G V)) : Expr :=
  let ty := toTypeExpr (TimedRow G V)
  rows.foldr (fun row rest => mkApp3 (mkConst ``List.cons [.zero]) ty (toExpr row) rest)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def verifyRowsExpr {G V : Type} [ToExpr G] [ToExpr V]
    (rows : List (TimedRow G V)) : Lean.Elab.Command.CommandElabM Unit := do
  let actual := toExpr rows
  unless actual.getUsedConstants.contains ``literalList4 == decide (4 ≤ rows.length) do
    throwError "wrong shared-list extent: {rows.length}"
  let equal ← Lean.Elab.Command.liftTermElabM do
    Lean.Meta.isDefEq actual (plainRowsExpr rows)
  unless equal do throwError "shared list changed row order or tail: {rows.length}"

run_cmd do
  let label : Label := { category := .lex .NOUN }
  for n in List.range 12 ++ [31,32,33,63,64,65] do
    let rows : List (TimedRow Label Bindings) :=
      (List.range n).map fun i => literalBareTimedRow (.token (toString i)) label
    verifyRowsExpr rows
    -- The very same List reflection works for arbitrary, non-legal element
    -- types, present vs absent payload and tracked mutable-edition fields.
    let words := #["", "worker", "résident", "劳动者", "عامل", "労働者", "근로자"]
    let generic : List (TimedRow Bool Nat) := (List.range n).map fun i =>
      { row :=
          { shape := .token (words[i % words.size]! ++ toString i)
            grammar := i % 2 == 0
            value := if i % 3 == 0 then none else some i }
        window := if i % 2 == 0 then none else some ⟨i,i+1⟩ }
    verifyRowsExpr generic

-- A nonempty payload option is not the bare-row form, even when the
-- carried list happens to be empty. Rich source fields stay fully typed.
run_cmd do
  let label : Label := { category := .lex .NOUN }
  let bare : TimedRow Label Bindings := literalBareTimedRow (.token "甲") label
  let someEmpty : TimedRow Label Bindings :=
    { bare with row := { bare.row with value := some [] } }
  let details : Attachment :=
    { syntaxRefs := [`anchor]
      controlledSubject := true
      scope := [("scope","actual")] }
  let richLabel : Label :=
    { label with
      dependency := some .obj
      adjunction := true
      references := [.parent 1]
      details := details }
  let richRow : Row Label Bindings :=
    { bare.row with
      grammar := richLabel
      names := [`item]
      value := some []
      input := some `premise
      group := some .all
      use := .exception
      exports := [`exported] }
  let rich : TimedRow Label Bindings :=
    { row := richRow
      window := some ⟨1,2⟩
      labels := [(⟨0,1⟩,richLabel)]
      requireLabel := true }
  let emptyRefs := (toExpr someEmpty).getUsedConstants
  unless emptyRefs.contains ``literalTimedRow && !(emptyRefs.contains ``literalBareTimedRow) do
    throwError "present empty payload was collapsed to absent payload"
  let richRefs := (toExpr rich).getUsedConstants
  unless richRefs.contains ``TimedRow.mk && richRefs.contains ``Row.mk &&
      richRefs.contains ``Label.mk && richRefs.contains ``Attachment.mk do
    throwError "nondefault source fields were compacted away"

private def reference (e : Bool) : Edition.Reference := ⟨"fixture",if e then "new" else "old"⟩
private def key := demo.key `claim
private def pin (e : Bool) : Site :=
  ⟨key,⟨"fixture","digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition (reference e) 1 "1" "甲做乙。"⟩

/-- Wire-only hypothetical data: round-trip all new closed constructors,
including an ending, exact context reference and ordered alternatives.
Encoding this packet is not a legal judgment or an authenticated roster. -/
private def roster : Readings :=
  { alternatives :=
      [{key := `ordinary, program := .classification ⟨`claim.category,⟨"fixture.class"⟩⟩},
       {key := `refined, program := .refinement ⟨`claim.category,⟨"fixture.class"⟩⟩
         ⟨`claim.qualifier,⟨"fixture.qualifier"⟩⟩},
       {key := `designation, program := .designation ⟨`claim.subject,⟨"fixture.subject"⟩⟩
         ⟨"fixture.property"⟩ [⟨`claim.category,⟨"fixture.class"⟩⟩]}]
    preferred := some `refined
    window := ⟨"fixture-ticks",
      ⟨.provision "fixture" (.ordinary 1) [1],.timed 20260101 9 .hour,
        some (.timed 20260101 15 .hour,.superseded)⟩⟩
    context := some
      { term := `claim.context, edition := reference false,
        window := TemporalValidity.RecordedWindow.fromDay ⟨.corpus "fixture",20260101,none⟩ } }

private def preciseClock : TemporalValidity.EditionClock (TemporalValidity.Day × Nat) :=
  { legalDay := Prod.fst
    boundaryAt? := fun basis point =>
      if basis == "fixture-ticks" then some (.timed point.1 point.2 .minute) else none }

private def dateOnlyClock : TemporalValidity.EditionClock TemporalValidity.Day :=
  { legalDay := id
    boundaryAt? := fun basis day =>
      if basis == "fixture-ticks" then some (.date day) else none }

-- An hour-precision legal boundary stays exact; an unnormalized date on
-- the transition day cannot establish either applicability outcome.
#guard roster.window.statusAt? preciseClock (20260101,8) == some .notYetInForce
#guard roster.window.statusAt? preciseClock (20260101,9) == some .inForce
#guard roster.window.statusAt? preciseClock (20260101,14) == some .inForce
#guard roster.window.statusAt? preciseClock (20260101,15) == some .superseded
#guard (roster.window.statusAt? dateOnlyClock 20260101).isNone
#guard (roster.window.statusAt? TemporalValidity.dateClock 20260101).isNone
#guard roster.context.any (fun c => c.window.value.begins.position.isNone &&
  c.window.statusAt? TemporalValidity.dateClock 20260101 == some .inForce)

private def withReadings (packet : Packet) (r : Readings) : Packet :=
  {packet with articles := packet.articles.map fun a =>
    {a with sentences := a.sentences.map fun s =>
      {s with rows := s.rows.map fun t =>
        if t.row.names.contains `claim.duty then
          {t with row := {t.row with grammar := {t.row.grammar with
            references := t.row.grammar.references ++ [.alternatives (.classification r)]}}}
        else t}}}

private def checks : Bool := Id.run do
  let .ok packet := Packet.fromArticles "fixture" articleOrdinals (some ∘ reference) [demo] |
    return false
  let .ok domain := PacketDomain.prepare "fixture" articleOrdinals (some ∘ reference) |
    return false
  let source := ArticleData.ofArticle demo
  let .ok direct := domain.pack [source] | return false
  unless agrees packet direct && direct.editions == articleOrdinals.editions.map reference &&
      !(domain.pack []).isOk && !(domain.pack [source,{source with instrument := "other"}]).isOk &&
      !(PacketDomain.prepare "fixture" articleOrdinals (fun _ => none)).isOk do
    return false
  let input := encode packet
  let old := {packet with schema := 4}
  let oldWire := encode old
  unless (match decode (64*1024*1024) oldWire with
      | .error msg => msg == "unsupported schema"
      | .ok _ => false) &&
      !(verify (64*1024*1024) packet oldWire).isOk &&
      !(old.toArticles "fixture" articleOrdinals (some ∘ reference)).isOk do return false
  -- The same spelling is not authority to change the typed variant.
  -- Malformed JSON constructors/fields must fail actual packet decoding.
  let wrongTag := input.replace "\"registered\"" "\"unrecognized-law-identity\""
  let missingField := input.replace "\"registered\"" "\"pending\""
  let wrongValue := input.replace "\"fixture.referenced\"" "12345"
  unless wrongTag != input && missingField != input && wrongValue != input &&
      !(decode (64*1024*1024) wrongTag).isOk &&
      !(decode (64*1024*1024) missingField).isOk &&
      !(decode (64*1024*1024) wrongValue).isOk do return false
  let typed := withReadings packet roster
  unless typed != packet do return false
  let typedInput := encode typed
  let .ok typedChecked := verify (64*1024*1024) typed typedInput | return false
  unless agrees typedChecked.decoded typed &&
      !(verify (64*1024*1024) (withReadings packet {roster with preferred := some `ordinary}) typedInput).isOk &&
      !(verify (64*1024*1024) (withReadings packet {roster with context := none}) typedInput).isOk &&
      !(verify (64*1024*1024) (withReadings packet {roster with window := ⟨"fixture-ticks",
        ⟨roster.window.value.scope,.timed 20260101 10 .hour,
          some (.timed 20260101 15 .hour,.superseded)⟩⟩}) typedInput).isOk do
    return false
  let .ok checked := verify (64*1024*1024) packet input | return false
  let .ok articles := checked.decoded.toArticles "fixture" articleOrdinals (some ∘ reference) |
    return false
  let .ok db := registry (some ∘ reference)
    (fun id ref => if id != key then none else if ref == reference false then some (pin false)
      else if ref == reference true then some (pin true) else none)
    (fun id e => if id == key then some (pin e) else none) articles | return false
  for edition in [false,true] do
    let .ok selected := select db key (.unique edition (reference edition)) | return false
    let .ok named := query selected `claim.registeredLaw | return false
    let .ok pending := query selected `claim.pendingLaw | return false
    let .ok namedValue := named.cursor.bound | return false
    let .ok pendingValue := pending.cursor.bound | return false
    unless named.id != pending.id &&
        namedValue.meaning == some (.lawIdentity (.registered "fixture.referenced")) &&
        pendingValue.meaning == some (.lawIdentity (.pending "fixture.referenced" "Hypothetical instrument")) &&
        namedValue.meaning != pendingValue.meaning &&
        namedValue.identity.isNone && namedValue.referent.isNone &&
        pendingValue.identity.isNone && pendingValue.referent.isNone do return false
    let mut words := []
    for i in [:selected.record.tree.index.nodes.size] do
      let some c := Cursor.at? selected i | return false
      words := Cursor.spelling c :: words
    unless words.reverse == ["甲","做","乙","做乙","。","甲做乙。"] do return false
  let changed := { packet with articles := packet.articles.map fun a =>
    {a with sentences := a.sentences.map fun s =>
      {s with rows := s.rows.map fun t => {t with row := {t.row with input := some `extra}}}} }
  let shifted := {packet with editions := packet.editions.reverse}
  return agrees checked.decoded packet &&
    !(verify (64*1024*1024) changed input).isOk &&
    !(verify (64*1024*1024) shifted input).isOk &&
    !(shifted.toArticles "fixture" articleOrdinals (some ∘ reference)).isOk &&
    !(packet.toArticles "other" articleOrdinals (some ∘ reference)).isOk &&
    !(packet.toArticles "fixture" articleOrdinals (fun _ => none)).isOk &&
    !(Packet.fromArticles "fixture" articleOrdinals (fun _ => some (reference false)) [demo]).isOk &&
    !(Packet.fromArticles "fixture" articleOrdinals (fun _ => some ⟨"other","old"⟩) [demo]).isOk &&
    !(Packet.fromArticles "other" articleOrdinals (some ∘ reference) [demo]).isOk

#guard checks

/-- retained nominal link windows overlap or leave a gap -/
#guard_msgs (error, substring := true) in
formalized_article overlappingNominalLinks retained_from false where
  | S passage source 1 "2"
    | NOUN .nsubj as group
      | NOUN through false as first
        | NOUN "A"
      | CCONJ "and" through false as connector1
      | NOUN through false as second
        | NOUN "B"
      | CCONJ "and" through false as connector2
      | NOUN category NOUN .conj through false
        | NOUN "C"
    | VERB "acts"

/-- invalid unspecified domain source -/
#guard_msgs (error, substring := true) in
formalized_article wrongScopeRole retained_from false where
  | S passage source 1 "1"
    | NOUN "scope" .obj => model extent : SourceOperation := .unspecifiedDomain

/-- invalid unspecified domain source -/
#guard_msgs (error, substring := true) in
formalized_article wrongScopePhrase retained_from false where
  | S passage source 1 "1"
    | NOUN .obl model extent : SourceOperation := .unspecifiedDomain
      | NOUN "scope"

/-- invalid preceding-sentence temporal source -/
#guard_msgs (error, substring := true) in
formalized_article wrongDiscourseTimeRole retained_from false where
  | S passage source 1 "1"
    | NOUN "from then" .obj => model relation : Tense.Connective.Relation := .since =>
        model antecedent : ReferentConstraint := .precedingSentence

/-- invalid preceding-sentence temporal source -/
#guard_msgs (error, substring := true) in
formalized_article missingDiscourseTimeRelation retained_from false where
  | S passage source 1 "1"
    | NOUN "from then" .obl => model antecedent : ReferentConstraint := .precedingSentence

/-- invalid discourse-perspective temporal source -/
#guard_msgs (error, substring := true) in
formalized_article wrongPerspectiveRole retained_from false where
  | S passage source 1 "1"
    | NOUN "later" .obj => model relation : Tense.Connective.Relation := .after =>
        model anchor : ReferentConstraint := .discoursePerspective

/-- invalid discourse-perspective temporal source -/
#guard_msgs (error, substring := true) in
formalized_article missingPerspectiveRelation retained_from false where
  | S passage source 1 "1"
    | NOUN "later" .obl => model anchor : ReferentConstraint := .discoursePerspective

/-- invalid discourse-perspective temporal source -/
#guard_msgs (error, substring := true) in
formalized_article wrongPerspectiveRelation retained_from false where
  | S passage source 1 "1"
    | NOUN "later" .obl => model relation : Tense.Connective.Relation := .since =>
        model anchor : ReferentConstraint := .discoursePerspective

/-- invalid relation orientation source -/
#guard_msgs (error, substring := true) in
formalized_article wrongOrientationRole retained_from false where
  | S passage source 1 "1"
    | NOUN "together" .obj => model orientation : CnLaw.Syntax.RelationClaims.Orientation := .symmetric
/-- invalid clausal nominal context marker -/
#guard_msgs (error, substring := true) in
formalized_article wrongSceneRole retained_from false where
  | S passage source 1 "1"
    | ADP "under" .obl => model scene : CnLaw.PredicativeNominalContent := .underEventContext

end StaticArtifactFixture
