-- @audit-tag corpus-shard-coverage
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

namespace CnLaw.ConstitutionCorpusShardChecks
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def whole := GeneralPrinciple.article1
private def first := { whole with sentences := whole.sentences.take 1 }
private def second := { whole with sentences := whole.sentences.drop 1 }
private def shards := [first, second]

-- Ordinary numbered articles use the same section mechanism as unnumbered text.
#guard supportedEditions.all fun e =>
  Corpus.coversDocument archive [whole] e (.ordinary 1) &&
    Corpus.coversDocument archive shards e (.ordinary 1) &&
    Corpus.coversRegistered archive shards e &&
    !Corpus.coversRegistered archive [first] e &&
    !Corpus.coversEdition archive shards e &&
    !Corpus.coversDocument archive [first] e (.ordinary 1) &&
    !Corpus.coversDocument archive (first :: shards) e (.ordinary 1) &&
    ((indexed first e).getD [] ++ (indexed second e).getD []) == (indexed whole e).getD []

#guard (registryFor shards).isOk
#guard !(registryFor (first :: shards)).isOk

-- Same historical source geometry, including authentic 1999 movement.
#guard supportedEditions.all fun e =>
  Corpus.coversDocument archive [EconomicSystem.article6] e (.ordinary 6)

end CnLaw.ConstitutionCorpusShardChecks
