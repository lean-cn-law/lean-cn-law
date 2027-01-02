import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Entity.OrganizationIdentity
import CnLaw.Semantics.Shared.NumericBounds

/-! GENERATED: Presidency.StableDataSource; do not edit. -/
namespace CnLaw.Semantics.Constitution.Presidency.StableData
open CnLaw.Semantics.Constitution.Personnel CnLaw.Organization
open CnLaw.Semantics.ComparisonConditions

abbrev headOfState : Office := CnLaw.Semantics.Constitution.Personnel.Office.president
abbrev congress : OrgId := ⟨"cn-npc"⟩
abbrev committee : OrgId := ⟨"cn-npcsc"⟩
abbrev elector : OrgId := ⟨"cn-npc"⟩
abbrev appointments : List Office := [CnLaw.Semantics.Constitution.Personnel.Office.premier, CnLaw.Semantics.Constitution.Personnel.Office.vicePremier, CnLaw.Semantics.Constitution.Personnel.Office.stateCouncillor, CnLaw.Semantics.Constitution.Personnel.Office.minister, CnLaw.Semantics.Constitution.Personnel.Office.commissionDirector, CnLaw.Semantics.Constitution.Personnel.Office.auditorGeneral, CnLaw.Semantics.Constitution.Personnel.Office.secretaryGeneral]
abbrev electionOffices : List Office := [CnLaw.Semantics.Constitution.Personnel.Office.president, CnLaw.Semantics.Constitution.Personnel.Office.vicePresident]
abbrev eligibleOffices : List Office := [CnLaw.Semantics.Constitution.Personnel.Office.president, CnLaw.Semantics.Constitution.Personnel.Office.vicePresident]
abbrev termOffices : List Office := [CnLaw.Semantics.Constitution.Personnel.Office.president, CnLaw.Semantics.Constitution.Personnel.Office.vicePresident]
abbrev termReference : OrgId := ⟨"cn-npc"⟩
abbrev minimumAge : Nat := 45
abbrev ageComparison : Comparison := .ge
abbrev termCeiling : Option Nat := none
abbrev electionOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 79), paragraph := "1" }, quotation := "中华人民共和国主席、副主席由全国人民代表大会选举。" }
abbrev eligibilityOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 79), paragraph := "2" }, quotation := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。" }
abbrev termOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 79), paragraph := "3" }, quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同。" }
abbrev domesticOrigin : CnLaw.LawSource.SourceText := { provision := { law := (CnLaw.LawSource.LawIdentity.registered "cn_01_001"), edition := "2018-03-11", article := (CnLaw.ArticleId.ordinary 80), paragraph := "1" }, quotation := "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令。" }

end CnLaw.Semantics.Constitution.Presidency.StableData
