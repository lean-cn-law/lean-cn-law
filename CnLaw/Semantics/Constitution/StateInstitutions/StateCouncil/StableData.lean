import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableDataVocabulary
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
abbrev termLimitedMembers : List OfficeMember := [{ spelling := "总理", office := CnLaw.Semantics.Constitution.Personnel.Office.premier }, { spelling := "副总理", office := CnLaw.Semantics.Constitution.Personnel.Office.vicePremier }, { spelling := "国务委员", office := CnLaw.Semantics.Constitution.Personnel.Office.stateCouncillor }]
abbrev termCeiling : Nat := 2
abbrev assistingMembers : List OfficeMember := [{ spelling := "副总理", office := CnLaw.Semantics.Constitution.Personnel.Office.vicePremier }, { spelling := "国务委员", office := CnLaw.Semantics.Constitution.Personnel.Office.stateCouncillor }]
abbrev assistanceRecipient : Office := CnLaw.Semantics.Constitution.Personnel.Office.premier
abbrev executiveMeetingMembers : List OfficeMember := [{ spelling := "总理", office := CnLaw.Semantics.Constitution.Personnel.Office.premier }, { spelling := "副总理", office := CnLaw.Semantics.Constitution.Personnel.Office.vicePremier }, { spelling := "国务委员", office := CnLaw.Semantics.Constitution.Personnel.Office.stateCouncillor }, { spelling := "秘书长", office := CnLaw.Semantics.Constitution.Personnel.Office.secretaryGeneral }]
abbrev presidingOffice : Office := CnLaw.Semantics.Constitution.Personnel.Office.premier
abbrev presidedMeetingMembers : List MeetingMember := [{ spelling := "国务院常务会议", meeting := CnLaw.Semantics.Constitution.StateCouncil.Meeting.executive }, { spelling := "国务院全体会议", meeting := CnLaw.Semantics.Constitution.StateCouncil.Meeting.plenary }]
def durationOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 87), paragraph := "1" }, quotation := "国务院每届任期同全国人民代表大会每届任期相同。" }
def limitOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 87), paragraph := "2" }, quotation := "总理、副总理、国务委员连续任职不得超过两届。" }
def assistanceOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 88), paragraph := "1" }, quotation := "副总理、国务委员协助总理工作。" }
def leadershipOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 88), paragraph := "1" }, quotation := "总理领导国务院的工作。" }
def standingMeetingOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 88), paragraph := "2" }, quotation := "总理、副总理、国务委员、秘书长组成国务院常务会议。" }
def proceedingsOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 88), paragraph := "3" }, quotation := "总理召集和主持国务院常务会议和国务院全体会议。" }

end CnLaw.Semantics.Constitution.StateCouncil.StableData
