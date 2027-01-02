import tests.fixtures.authoring.editions.StaticEnumInput
import CnLawNormVerify.RetainedConstructorEvidence
import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Kernel.Syntax.Compiler.Input
open CnLaw CnLaw.LawSource StaticEnum
#eval show Lean.MetaM Unit from do
  let some aliases := (CnLaw.Edition.sourceAliasIndex.getState (← Lean.getEnv)).find?
      ``StaticEnum.articleOrdinals | throwError "missing imported registry"
  for (name, slot) in [("enacted2000-01-01",0), ("enacted2000",0),
      ("amended2001-01-01",1), ("amended2001",1)] do
    unless aliases.spellings.find? (Lean.Name.mkSimple name) == some slot do
      throwError "wrong registered ordinal for {name}"
  if aliases.spellings.contains `amended2000 then throwError "invented alias"
  let sec : Sec := { id := "fixture-enum#art1", lawId := "fixture-enum", articleNo := 1, status := .inForce, subs := [("1",.inForce)] }
  for (e, expected) in [(StaticEnum.Edition.enacted2000,``Act.old),(StaticEnum.Edition.amended2001,``Act.current)] do
    let some ref := editionFamily.reference? e | throwError "missing family"
    let statute : Statute := {(default : Statute) with id := "fixture-enum", sections := [sec], effectiveDate := ref.key}
    let outline : NormSemanticsPilot.SourceStructure := ⟨ref,statute,ref.key,"pin","pin"⟩
    let check := fun digest word => CnLawNormVerify.checkedRetainedConstructors
      (.ofList ["tests.fixtures.authoring.editions.StaticEnumInput"]) [{outline with actualDigest := digest}]
      [⟨SourceText.inEdition ref 1 "1" word,["1"],[]⟩]
    let ok ← check "pin" "甲"
    unless ok.toList == [expected] && !ok.contains ``Act.sameIdentity && !ok.contains ``Act.unbound do
      throwError "wrong constructor evidence: {ok.toList}"
    let wrongRoster ← CnLawNormVerify.checkedRetainedConstructors (.ofList ["unrelated.fixture"])
      [outline] [⟨SourceText.inEdition ref 1 "1" "甲",["1"],[]⟩]
    unless wrongRoster.isEmpty do throwError "accepted constructor from wrong authorized module"
    unless (← check "wrong" "甲").isEmpty && (← check "pin" "乙").isEmpty do
      throwError "accepted incorrect independent evidence"

-- The formal author and packet share the exact sparse source coordinates.
private def retainedPacket : Bool := Id.run do
  let .ok packet := CnLaw.Syntax.Static.Artifact.Packet.fromArticles "fixture-enum" articleOrdinals
    editionFamily.reference? [sample] | return false
  let .ok decoded := CnLaw.Syntax.Static.Artifact.decode (64*1024)
    (CnLaw.Syntax.Static.Artifact.encode packet) | return false
  let [article] := decoded.articles | return false
  let [_,sentence] := article.sentences | return false
  let forged := {packet with articles := packet.articles.map fun a =>
    {a with sentences := a.sentences.map fun s =>
      {s with constructorOrigins := s.constructorOrigins.map fun origin =>
        if origin.ctor == ``Act.old then {origin with ctor := ``Act.sameIdentity} else origin}}}
  return sentence.constructorOrigins.map (·.ctor) == [``Act.old,``Act.current] &&
    sentence.constructorOrigins.map (·.field) == [`exampleSentence.prior,`exampleSentence.later] &&
    decide (decoded = packet) && decide (forged ≠ packet) &&
    !(CnLaw.Syntax.Static.Artifact.verify (64*1024) packet
      (CnLaw.Syntax.Static.Artifact.encode forged)).isOk
#guard retainedPacket

-- The sealed worker's check is only structural closure, not legal source
-- selection. Use an actual authored packet and deliberate reference edits
-- with arbitrary article names and namespaces unrelated to the law.
#guard (show Bool from Id.run do
  let base := CnLaw.Syntax.Static.Artifact.ArticleData.ofArticle sample
  let declaration := {base with name := `volume.part, symbols := `Synthetic.Region.Section}
  let some sentence := base.sentences.head? | return false
  let some row := sentence.rows.head? | return false
  let caller := fun scope references =>
    let changedRow := {row.row with
      names := [`request.result]
      grammar := {row.row.grammar with references}}
    let changedSentence := {sentence with rows := [{row with row := changedRow}]}
    {base with name := `reader, symbols := scope, sentences := [changedSentence]}
  let check := CnLaw.Syntax.Static.Direct.verifyNames
  let claim := fun target => CnLaw.Syntax.Static.Link.alias `request.result target
  let inScope := `Synthetic.Region.Client
  let foreignScope := `Other.Region.Client
  let relative := `Section.exampleSentence.prior
  for target in [`exampleSentence.prior,`volume.part.exampleSentence.prior,
      `Synthetic.Region.Section.exampleSentence.prior,relative] do
    unless (check #[declaration,caller inScope [claim target]]).isOk do return false
  -- Qualification is allowed globally only by its actual complete spelling.
  -- A terminal namespace component must not act as a global alias.
  unless !(check #[declaration,caller foreignScope [claim relative]]).isOk &&
      (check #[declaration,caller foreignScope [claim `Synthetic.Region.Section.exampleSentence.prior]]).isOk &&
      !(check #[declaration,caller inScope [claim relative],caller foreignScope [claim relative]]).isOk &&
      !(check #[declaration,caller inScope [claim `missing.field]]).isOk &&
      !(check #[declaration,caller inScope [.descendant `request.result `missing.field]]).isOk &&
      !(check #[declaration,caller inScope [.alias `request.result relative (.category `missing.system)]]).isOk do
    return false
  -- Repeated names can belong to distinct sources or versions. Their legal
  -- ambiguity remains the selected registry's responsibility, not success
  -- of this structural existence check.
  let another := {declaration with name := `another}
  return (check #[declaration,another,caller inScope [claim `exampleSentence.prior]]).isOk)

-- The same encoded identity is not authority to assert a different constructor.
/-- error: static_article is emitted only by formalized_article -/
#guard_msgs in
@[static_article] def forgedEnum : CnLaw.Syntax.Static.Article Edition
    CnLaw.Syntax.Static.Label CnLaw.Syntax.Static.Bindings :=
  {sample with sentences := sample.sentences.map fun s =>
    {s with constructorOrigins := s.constructorOrigins.map fun origin =>
      if origin.ctor == ``Act.old then {origin with ctor := ``Act.sameIdentity} else origin}}

-- The official source reader, not only the Lean attribute, refuses a second
-- ordinary command adjacent to a true author declaration.
#eval show Lean.CoreM Unit from do
  let source := "import CnLaw.Kernel.Syntax.Article\nnamespace P\nformalized_article a retained_from .enacted2000 where\n  | S row source 1 \"1\"\n    | VERB \"甲\"\nend P\n"
  let env ← Lean.getEnv
  let (header,_,_) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext source "probe.lean")
  let imports := Lean.Elab.HeaderSyntax.imports header
  let discover := CnLaw.Syntax.Static.Direct.discoverCommand env imports "probe.lean"
  unless (← discover source).isSome do throwError "ordinary author source rejected"
  let discoverActual := CnLaw.Syntax.Static.Direct.discoverFile env "probe.lean"
  let some actual ← discoverActual source | throwError "single header discovery rejected author"
  unless actual.imports == imports && some actual.headerBytes == (← discover source) do
    throwError "discovered header changed the expected import roster or byte extent"
  let whitespace := source.replace "import CnLaw.Kernel.Syntax.Article\n"
    "import CnLaw.Kernel.Syntax.Article\n\n"
  let some shifted ← discoverActual whitespace | throwError "whitespace-only source rejected"
  unless shifted.imports == actual.imports && shifted.headerBytes == actual.headerBytes + 1 &&
      shifted.reuseBytes == actual.reuseBytes do
    throwError "native parser did not preserve trimmed header boundary"
  let importsChanged := source.replace "import CnLaw.Kernel.Syntax.Article\n"
    "import CnLaw.Kernel.Syntax.Article\nimport Lean\n"
  let some extra ← discoverActual importsChanged | throwError "changed import not recognized"
  unless extra.imports != actual.imports && (← discover importsChanged).isNone do
    throwError "changed import was accepted under old exact roster"
  let optionsChanged := source.replace "formalized_article" "set_option pp.universes true in\nformalized_article"
  unless (← discoverActual optionsChanged).isNone do throwError "extra command accepted"
  unless (← CnLaw.Syntax.Static.Direct.discoverCommand env #[] "probe.lean" source).isNone do
    throwError "wrong expected imports accepted"
  unless (← discoverActual (source ++ "@[static_article] def forged := a\n")).isNone do
    throwError "single header discovery accepted a forged owner command"
  unless (← discover (source ++ "@[static_article] def forged := a\n")).isNone do
    throwError "official source reader accepted a forged owner command"

private def checkPowers : Bool := Id.run do
  let some ref := editionFamily.reference? .amended2001 | return false
  let key := sample.key `authority
  let source := SourceText.inEdition ref 1 "2" "甲乙丙"
  let sec : Sec := { id := "fixture-enum#art1", lawId := "fixture-enum", articleNo := 1,
                     status := .inForce, subs := [("1",.inForce),("2",.inForce)], childPaths := [[2,1]] }
  let statute : Statute := {(default : Statute) with id := "fixture-enum", sections := [sec], effectiveDate := ref.key}
  let outline : NormSemanticsPilot.SourceStructure := ⟨ref,statute,ref.key,"pin","pin"⟩
  let full : NormSemanticsPilot.CompleteSourceEvidence := ⟨source,["1","2"],[[2,1]]⟩
  let site : CnLaw.Syntax.Static.Site := ⟨key,⟨"fixture","archive-pin",1,[2,1]⟩,.paragraph "2",source⟩
  let .ok db := CnLaw.Syntax.Static.registry editionFamily.reference? (fun _ _ => some site)
    (fun _ _ => some site) [sample] | return false
  let .ok s := CnLaw.Syntax.Static.select db key (.unique .amended2001 ref) | return false
  let .ok list := CnLaw.Syntax.Static.query s `authority.items | return false
  let check := CnLawNormVerify.checkedNumberedItems? list.cursor
  let some [item] := check [outline] [full] | return false
  let .ok _ := item.action `authority.action | return false
  let .ok issuer := CnLaw.Syntax.Static.query s `authority.issuer | return false
  return (check [{outline with actualDigest := "bad"}] [full]).isNone &&
    (check [{outline with expectedDigest := "other"}] [full]).isNone &&
    (check [outline] [{full with childPaths := [[2,2]]}]).isNone &&
    (check [outline] [{full with full := {source with quotation := "甲乙丙丁"}}]).isNone &&
    (CnLawNormVerify.checkedNumberedItems? issuer.cursor [outline] [full]).isNone

#guard checkPowers
