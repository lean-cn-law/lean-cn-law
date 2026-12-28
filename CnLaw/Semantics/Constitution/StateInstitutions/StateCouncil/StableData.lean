import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Source.LawSource

/-! GENERATED: StableDataSource; do not edit. -/
namespace CnLaw.Semantics.Constitution.StateCouncil.StableData

open CnLaw.Semantics.Constitution.Personnel

abbrev offices : List Office := [CnLaw.Semantics.Constitution.Personnel.Office.premier, CnLaw.Semantics.Constitution.Personnel.Office.vicePremier, CnLaw.Semantics.Constitution.Personnel.Office.stateCouncillor, CnLaw.Semantics.Constitution.Personnel.Office.minister, CnLaw.Semantics.Constitution.Personnel.Office.commissionDirector, CnLaw.Semantics.Constitution.Personnel.Office.auditorGeneral, CnLaw.Semantics.Constitution.Personnel.Office.secretaryGeneral]
def councilHead : Office := CnLaw.Semantics.Constitution.Personnel.Office.premier
def ministryHead : Office := CnLaw.Semantics.Constitution.Personnel.Office.minister
def commissionHead : Office := CnLaw.Semantics.Constitution.Personnel.Office.commissionDirector

def compositionOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 86), paragraph := "1" }, quotation := "国务院由下列人员组成：总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长。" }
def councilOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 86), paragraph := "2" }, quotation := "国务院实行总理负责制。" }
def departmentOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 86), paragraph := "2" }, quotation := "各部、各委员会实行部长、主任负责制。" }

end CnLaw.Semantics.Constitution.StateCouncil.StableData
