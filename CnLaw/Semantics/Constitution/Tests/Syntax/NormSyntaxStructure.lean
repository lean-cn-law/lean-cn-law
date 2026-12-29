-- @audit-tag norm-syntax
import CnLawNormVerify.SyntaxStructure
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

/-! The exact same source words can form a correct tree, a flat tree, or a
tree with an incorrect condition scope. These are synthetic examples. -/
namespace CnLawNormVerify.SyntaxStructureTests
open CnLaw CnLaw.LawSource CnLaw.Syntax NormSemanticsPilot
open CnLawNormVerify.SyntaxStructure CnLaw.Syntax.Static

private def sentence : SourceText :=
  ⟨⟨.registered "fixture", "v1", .ordinary 1, "1"⟩, "依法审核、登记。"⟩

private def norm : Norm :=
  { kind := .procedure, who := "", what := "审核、登记", cond := ["依法"], quote := sentence.quotation }

private def sec : Sec :=
  { id := "fixture#art1", lawId := "fixture", articleNo := 1,
    status := .inForce, subs := [("1", .inForce)] }

private def audit : Snapshot :=
  { law := "fixture", edition := "v1", items := [⟨⟨sec, "1", some 0⟩, [norm], true⟩] }

private def condition : List Shape := [.token "依",.token "法",.branch 2]
private def targets : List Shape := [.token "审核",.token "、",.token "登记",.branch 3]
private def exact := condition ++ targets ++ [.token "。",.branch 3]
private def flat : List Shape :=
  [.token "依",.token "法",.token "审核",.token "、",.token "登记",.token "。",.branch 6]
private def narrow := condition ++ [.token "审核",.branch 2,.token "、",.token "登记",.token "。",.branch 4]

private def derived (tree : List Shape) (source := sentence) : List SentenceShape := Id.run do
  let rows : Program Unit Unit := tree.map fun shape => {shape, grammar := ()}
  let some prepared := certify rows | return []
  let ref : Edition.Reference := ⟨"fixture","v1"⟩
  let id : ProvisionId := ⟨"fixture.line"⟩
  let site : Site := ⟨id,⟨"fixture","pin",.ordinary 1,[1]⟩,.paragraph "1",source⟩
  let db : Archive Unit Unit Unit :=
    { reference := fun _ => some ref, corpus := fun _ _ => some site
      record := fun _ _ => .ok ⟨site,prepared⟩ }
  let .ok s := select db id (.unique () ref) | return []
  return [SentenceShape.ofSelected s]

private def sharedScope : ReviewedAttachment := ⟨.condition, "依法", "审核、登记"⟩

#guard [exact, flat, narrow].all (fun tree => (derived tree).length == 1)
#guard compareConstituents audit sentence (derived exact) .condition == .agrees
#guard compareConstituents audit sentence (derived flat) .condition == .differs
private def fused := [Shape.token "依法"] ++ targets ++ [.token "。",.branch 3]
#guard compareConstituents audit sentence (derived fused) .condition == .agrees
#guard compareReviewedParts audit sentence (derived exact) "依法" ["依", "法"] == .agrees
#guard compareReviewedParts audit sentence (derived fused) "依法" ["依", "法"] == .differs
#guard compareConstituents audit sentence (derived narrow) .condition == .agrees
-- The component also occurs outside the reviewed constituent.
private def repeatedSentence : SourceText := { sentence with quotation := "法应依法。" }
private def repeatedAudit : Snapshot :=
  { audit with items := [⟨⟨sec, "1", some 0⟩, [{ norm with quote := repeatedSentence.quotation }], true⟩] }
private def repeatedProjection :=
  derived ([Shape.token "法",.token "应"] ++ condition ++ [.token "。",.branch 4]) repeatedSentence
#guard compareReviewedParts repeatedAudit repeatedSentence repeatedProjection "依法" ["依", "法"] == .agrees

#guard compareAttachment audit sentence (derived exact) sharedScope == .agrees
#guard compareAttachment audit sentence (derived flat) sharedScope == .differs
#guard compareAttachment audit sentence (derived narrow) sharedScope == .differs
#guard compareAttachment { audit with edition := "v2" } sentence (derived exact) sharedScope == .unavailable
#guard compareAttachment audit sentence (derived exact) { sharedScope with target := "未知" } == .unavailable
#guard compareConstituents audit sentence (derived exact) .exclusion == .unavailable

#guard (compareProjections audit (derived exact)).map (·.condition) == [.agrees]
#guard (compareProjections audit (derived exact ++ derived flat)).map (·.condition) == [.unavailable]

#guard (derived exact {sentence with quotation := "错位"}).isEmpty

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Resolve each sentence in its own registered edition before reading its shape.
private def article1Rows : Option (List SentenceShape) := do
  let db ← (registryFor [article1]).toOption
  let editions ← supportedEditions.mapM fun e => do
    let ref ← articlePreparedWindows.referenceFor? e
    let i ← article1.domain.ordinal? e
    (article1.sentences.filter (·.scope.contains i)).mapM fun sentence => do
      let s ← (select db (article1.key sentence.owner) (.unique e ref)).toOption
      return SentenceShape.ofSelected s
  return editions.flatten

#guard article1Rows.any fun rows => rows.length == 19 && rows.all fun row =>
  row.spans.head?.any fun root =>
    root.parent.isNone && root.span == (0, row.site.source.quotation.length)

end CnLawNormVerify.SyntaxStructureTests
