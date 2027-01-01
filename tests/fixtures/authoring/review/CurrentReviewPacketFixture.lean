import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»

open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact
open CnLaw.Semantics.Constitution

/-- Local qualification only. Real compiled source subset and exact independent
archive; this packet is never a full-law approval or publication receipt. -/
def main (args : List String) : IO Unit := do
  let (path,withContext) ← match args with
    | [path] => pure (path,false)
    | [path,"--competition-context"] => pure (path,true)
    | _ => throw (IO.userError "expected private packet path and optional competition context")
  let selected := [GeneralPrinciple.article1, RestAndLeave.article43]
  let archive := CnLaw.Generated.Corpus.Constitution.archive
  unless Corpus.coversRegistered archive selected .amended2018 &&
      Corpus.coversDocument archive [GeneralPrinciple.article1] .amended2018 (.ordinary 1) &&
      Corpus.coversDocument archive [RestAndLeave.article43] .amended2018 (.ordinary 43) do
    throw (IO.userError "real selected document source audit rejected")
  -- The first declarations of the actual competing concepts live in
  -- paragraphs 5 and 6 of the unnumbered body. Include precisely these
  -- source owners for the positive competition, rather than declaring
  -- that the partial body covers the complete independent document.
  let support := [Preamble.Paragraph05.preamble, Preamble.Paragraph06.preamble]
  let articles ← if withContext then do
    for shard in support do
      let some sites := Corpus.indexed archive shard .amended2018 |
        throw (IO.userError "real support shard source audit rejected")
      unless !sites.isEmpty do throw (IO.userError "missing actual support sources")
    pure (selected ++ support)
  else pure selected
  let .ok packet := Packet.fromArticles articlePreparedWindows.family.instrument articleOrdinals
      articlePreparedWindows.referenceFor? articles |
    throw (IO.userError "real typed source packet rejected")
  let wire := Artifact.encode packet
  let .ok _ := Artifact.verify (64*1024*1024) packet wire |
    throw (IO.userError "private packet verification rejected")
  IO.FS.writeFile path wire
