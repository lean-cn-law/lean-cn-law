-- @audit-tag national-office-identity
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»

-- Check the two national offices against the original term and exclude the premier.
open CnLaw.Syntax CnLaw.Semantics.Constitution in
#guard (show Option Bool from do
  let owner := Preamble.Paragraph05.preamble
  let db ← (Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive
    articlePreparedWindows.referenceFor? [owner]).toOption
  let selected ← (db.atEdition (owner.key `paragraph5.sentence1) .amended2018).toOption
  let term ← (selected.term `paragraph5.sentence1.prcTerm).toOption
  let country ← term.origin.objectId.toOption
  return country == ⟨"cn-prc"⟩ &&
    Personnel.officeBody .president == country &&
    Personnel.officeBody .vicePresident == country &&
    Personnel.officeBody .premier != country).getD false

#print axioms CnLaw.Semantics.Constitution.Personnel.officeBody
#print axioms CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.removalAt?
#print axioms CnLaw.Semantics.Constitution.Personnel.selectionForOffice
#print axioms CnLaw.Semantics.Constitution.Personnel.removalForOffice
#print axioms CnLaw.Semantics.Constitution.Personnel.Power.nominationEvidence
