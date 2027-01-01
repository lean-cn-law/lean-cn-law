import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»

open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact
open CnLaw.Semantics.Constitution

/-- Local qualification only. Real compiled source subset and exact independent
archive; this packet is never a full-law approval or publication receipt. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected private packet path")
  let articles := [GeneralPrinciple.article1, RestAndLeave.article43]
  let archive := CnLaw.Generated.Corpus.Constitution.archive
  unless Corpus.coversRegistered archive articles .amended2018 &&
      Corpus.coversDocument archive [GeneralPrinciple.article1] .amended2018 (.ordinary 1) &&
      Corpus.coversDocument archive [RestAndLeave.article43] .amended2018 (.ordinary 43) do
    throw (IO.userError "real selected document source audit rejected")
  let .ok packet := Packet.fromArticles articlePreparedWindows.family.instrument articleOrdinals
      articlePreparedWindows.referenceFor? articles |
    throw (IO.userError "real typed source packet rejected")
  let wire := Artifact.encode packet
  let .ok _ := Artifact.verify (64*1024*1024) packet wire |
    throw (IO.userError "private packet verification rejected")
  IO.FS.writeFile path wire
