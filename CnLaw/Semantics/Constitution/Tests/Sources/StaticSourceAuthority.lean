-- @audit-tag static-source-authority
import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.Sources.StaticSourceAuthority
open CnLaw CnLaw.Syntax.Static CnLaw.TemporalValidity
open CnLaw.Semantics.Constitution GeneralPrinciple

private def checkAuthority : Bool := Id.run do
  let .ok db := HistoricalCorpus.registryFor [article1] | return false
  let .ok selected := db.atEdition (article1.key `stateNature) .amended2018 | return false
  let .ok prior := db.atEdition (article1.key `stateNature) .amended2004 | return false
  let source := selected.record.site.source
  let earlier := prior.record.site.source
  let windows := articlePreparedWindows.windowIndex
    (articlePreparedWindows.recordedFrom .enacted1982)
  let .ok found := db.exactSource (.unique selected.edition selected.ref) source | return false
  let .error .wrongSource := db.exactSource (.unique selected.edition selected.ref)
    { source with quotation := source.quotation ++ "伪" } | return false
  let .error .wrongSource := db.exactSource (.unique selected.edition selected.ref) earlier | return false
  unless found == selected.record.site &&
      db.sourceValidAt windows dateClock source 20180311 &&
      !db.sourceValidAt windows dateClock source 20180310 &&
      db.sourceValidAt windows dateClock earlier 20180310 &&
      !db.sourceValidAt windows dateClock earlier 20180311 do return false
  -- Several independently printed sentences share a paragraph address.
  -- Only the exact quotation identifies a unique site, including its
  -- original printed ordinal; a missing candidate cannot certify that.
  let .ok fundamental := db.atEdition (article1.key `fundamentalSystem) .amended2018 | return false
  let .ok party := db.atEdition (article1.key `partyLeadership) .amended2018 | return false
  let .ok ban := db.atEdition (article1.key `prohibitUndermine) .amended2018 | return false
  let f := fundamental.record.site
  let p := party.record.site
  let b := ban.record.site
  unless f.source.provision == p.source.provision && p.source.provision == b.source.provision &&
      f.position.path != p.position.path && p.position.path != b.position.path &&
      f.position.path != b.position.path do return false
  for site in [f,p,b] do
    let .ok resolvedSite := db.exactSource (.unique selected.edition selected.ref) site.source | return false
    unless resolvedSite == site && db.sourceValidAt windows dateClock site.source 20180311 do return false
  let .error .wrongSource := db.exactSource (.unique selected.edition selected.ref)
    { f.source with quotation := f.source.quotation ++ p.source.quotation } | return false
  let incomplete : Registry Edition :=
    {db with corpus := fun owner ref => if owner == p.identity then none else db.corpus owner ref}
  let .error .missingEvidence := incomplete.exactSource (.unique selected.edition selected.ref) f.source | return false
  -- Equal source text at two different genuine printed positions is
  -- still ambiguous: a quotation alone cannot choose between them.
  let repeatedQuote : Registry Edition :=
    {db with corpus := fun owner ref => if owner == p.identity then some {p with source := f.source}
      else db.corpus owner ref}
  let .error .conflict := repeatedQuote.exactSource (.unique selected.edition selected.ref) f.source | return false
  let duplicateOwner : Registry Edition :=
    {db with sourceOwners := fun e provision => do
      let owners ← db.sourceOwners e provision
      return f.identity :: owners}
  let .error .conflict := duplicateOwner.exactSource (.unique selected.edition selected.ref) f.source | return false
  let mislocated : Registry Edition :=
    {db with corpus := fun owner ref => if owner == p.identity then some {p with source := source}
      else db.corpus owner ref}
  let .error .wrongSource := mislocated.exactSource (.unique selected.edition selected.ref) f.source | return false
  -- A caller cannot use one day for candidate validity and a different
  -- day for the edition lookup, even when both are individually valid.
  let inconsistent : EditionClock Day :=
    { legalDay := id
      boundaryAt? := fun basis _ =>
        if basis == "legal day" then some (.date 20180311) else none }
  unless !db.sourceValidAt windows inconsistent source 20180310 do return false
  let noReverse : Registry Edition :=
    { reference := db.reference, corpus := db.corpus, record := db.record }
  let .error .missingEvidence := noReverse.exactSource (.unique selected.edition selected.ref) source | return false
  let duplicate := { article1 with name := `duplicateSource }
  let .ok ambiguous := HistoricalCorpus.registryFor [article1,duplicate] | return false
  let .error .conflict := ambiguous.exactSource (.unique selected.edition selected.ref) source | return false
  -- Registration remains independent of the optional reverse index; a
  -- malformed overlapping address schedule cannot authenticate any source.
  let first :: rest := article1.sentences | return false
  let repeated :: _ := first.addresses | return false
  let malformed := {article1 with sentences := {first with addresses := repeated :: first.addresses} :: rest}
  let .ok invalidSchedule := HistoricalCorpus.registryFor [malformed] | return false
  let .error .conflict := invalidSchedule.exactSource (.unique selected.edition selected.ref) source | return false
  unless !invalidSchedule.sourceValidAt windows dateClock source 20180311 do return false
  return true

#guard checkAuthority
end CnLaw.Semantics.Constitution.Tests.Sources.StaticSourceAuthority


/-! The independent synthetic corpus has one nonnumeric paragraph label
and two genuinely different sentence positions with the same words. -/
namespace ExplicitSentenceOrdinalFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

edition_family for registered "fixture-explicit-ordinal" titled "Same quotation, distinct sentences" where
  enacted ("2020-01-01", 20200101)

formalized_article explicitFixture retained_from .enacted2020 where
  | S firstSentence source 7 "b[1]"
    | NOUN "甲" => model first : ObjectId := ⟨"first"⟩ => { explanation := "First." }
    | PUNCT "。"
  | S secondSentence source 7 "b[2]"
    | NOUN "甲" => model second : ObjectId := ⟨"second"⟩ => { explanation := "Second." }
    | PUNCT "。"

private def firstKey := explicitFixture.key `firstSentence
private def secondKey := explicitFixture.key `secondSentence

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let n ← if id == firstKey then some 1 else if id == secondKey then some 2 else none
  let addr := LawSource.ArticlePosition.sentence "b" n []
  -- The structural paragraph is child 7, not a parsing of label "b".
  return ⟨id,⟨"explicit-ordinal-corpus","independent-digest",7,[7,n]⟩,addr,
    LawSource.SourceText.inEdition ref 7 addr.key "甲。"⟩

private def checkExplicit : Bool := Id.run do
  let e := Edition.enacted2020
  let some ref := editionFamily.reference? e | return false
  let corpus := fun owner observed => if observed == ref then pin owner e else none
  let .ok db := registry editionFamily.reference? corpus pin [explicitFixture] | return false
  let some first := pin firstKey e | return false
  let some second := pin secondKey e | return false
  let choice := CnLaw.Edition.WindowLookup.unique e ref
  unless first.source.quotation == second.source.quotation && first.source.provision != second.source.provision &&
      first.position.path != second.position.path do return false
  for site in [first,second] do
    let .ok [owner] := db.sourceOwners e site.source.provision | return false
    let .ok actual := db.exactSource choice site.source | return false
    let .ok selected := select db owner choice | return false
    unless owner == site.identity && actual == site && selected.record.site == site do return false
  let third := LawSource.SourceText.inEdition ref 7 "b[3]" "甲。"
  let coarse := LawSource.SourceText.inEdition ref 7 "b" "甲。"
  let malformed := LawSource.SourceText.inEdition ref 7 "b[0]" "甲。"
  let .error .missingEvidence := db.exactSource choice third | return false
  let .error .missingEvidence := db.exactSource choice coarse | return false
  let .error .missingEvidence := db.exactSource choice malformed | return false
  -- Substituting the other valid ordinal while preserving the first
  -- owner's declared source is a contradictory independent corpus pin.
  let wrong : Registry Edition :=
    {db with corpus := fun owner seen =>
      if owner == firstKey then some {first with position := second.position}
      else db.corpus owner seen}
  let .error .wrongSource := wrong.exactSource choice first.source | return false
  let .ok other := wrong.exactSource choice second.source | return false
  let wrongTail : Registry Edition :=
    {db with corpus := fun owner seen =>
      if owner == firstKey then some {first with position := {first.position with path := [7,1,1]}}
      else db.corpus owner seen}
  let .error .wrongSource := wrongTail.exactSource choice first.source | return false
  -- Existing arbitrary-depth item paths remain valid, including
  -- nonnumeric paragraph labels; only an inconsistent tail is rejected.
  let address := LawSource.ArticlePosition.sentence "b" 1 [4,2]
  let nested : Site := { first with
    address := address
    source := LawSource.SourceText.inEdition ref 7 address.key "甲"
    position := {first.position with path := [7,1,4,2]} }
  return other == second && !({first with position := second.position} : Site).matches firstKey ref &&
    nested.matches firstKey ref &&
    !({nested with position := {nested.position with path := [7,1,4,3]}} : Site).matches firstKey ref

#guard checkExplicit
end ExplicitSentenceOrdinalFixture
