/- Deprecated compatibility module. Source data is generated independently in
`CnLaw.Generated.Corpus.Constitution`; registration, source matching and proof
APIs live in the generic kernel. Old imports remain during caller migration. -/
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution

namespace CnLaw.Semantics.Constitution.History
open CnLaw CnLaw.Syntax.Static

@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev CorpusRow := Corpus.CorpusRow
private abbrev canonicalArchive := CnLaw.Generated.Corpus.Constitution.archive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev archive := canonicalArchive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev metadata := canonicalArchive.metadata
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev supportedEditions := canonicalArchive.editions
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev indexed := Corpus.indexed canonicalArchive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev pin := Corpus.pin canonicalArchive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev corpus := Corpus.corpus canonicalArchive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev ownerEntries := @Corpus.ownerEntries Edition
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev ownerIndex := @Corpus.ownerIndex Edition
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev ownerPin := Corpus.ownerPin canonicalArchive
@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
abbrev registryFor := Corpus.registryFor canonicalArchive articlePreparedWindows.referenceFor?

private abbrev Input := Article Edition Label Bindings

@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
theorem memOwnerEntries (articles : List Input) (article : Input) (sentence : Sentence Label Bindings)
    (articleMem : article ∈ articles) (sentenceMem : sentence ∈ article.sentences) :
    (article.key sentence.owner,article) ∈ Corpus.ownerEntries articles :=
  Corpus.memOwnerEntries articles article sentence articleMem sentenceMem

@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
theorem uniqueOwnerOfCardinality (articles : List Input) (id : ProvisionId)
    (article : Input) (member : article ∈ articles)
    (owned : article.sentences.any (fun s => article.key s.owner == id) = true)
    (one : (articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id))).length = 1) :
    articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article] :=
  Corpus.uniqueOwnerOfCardinality articles id article member owned one

@[deprecated "Use the generated independent corpus and the generic Corpus API (or HistoricalCorpus in tests)." (since := "2026-12-30")]
theorem registryOwnerPin (articles : List Input)
    (uniqueKeys : ((Corpus.ownerEntries articles).map (·.1.key)).Nodup)
    (id : ProvisionId) (article : Input)
    (member : (id,article) ∈ (Corpus.ownerEntries articles))
    (uniqueOwner : articles.filter (fun a => a.sentences.any (fun s => a.key s.owner == id)) = [article]) :
    ∃ owners, Corpus.ownerIndex articles = .ok owners ∧
      ∀ e, Corpus.ownerPin canonicalArchive owners id e = Corpus.pin canonicalArchive articles id e :=
  Corpus.registryOwnerPin canonicalArchive articles uniqueKeys id article member uniqueOwner

end CnLaw.Semantics.Constitution.History
