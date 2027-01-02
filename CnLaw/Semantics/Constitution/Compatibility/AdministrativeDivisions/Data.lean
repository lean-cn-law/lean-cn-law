import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.Vocabulary
import CnLaw.Kernel.Entity.ObjectId

/-! GENERATED: AdministrativeDivisionDataSource; do not edit. -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionData

abbrev firstLevelUnitsMembers : List DivisionMember := [{ spelling := "省", unit := .province }, { spelling := "自治区", unit := .autonomousRegion }, { spelling := "直辖市", unit := .municipality }]
abbrev firstLevelUnits : List Unit := firstLevelUnitsMembers.map DivisionMember.unit
abbrev provincialChildrenMembers : List DivisionMember := [{ spelling := "自治州", unit := .autonomousPrefecture }, { spelling := "县", unit := .county }, { spelling := "自治县", unit := .autonomousCounty }, { spelling := "市", unit := .city }]
abbrev provincialChildren : List Unit := provincialChildrenMembers.map DivisionMember.unit
abbrev countyChildrenMembers : List DivisionMember := [{ spelling := "乡", unit := .township }, { spelling := "民族乡", unit := .ethnicTownship }, { spelling := "镇", unit := .town }]
abbrev countyChildren : List Unit := countyChildrenMembers.map DivisionMember.unit
abbrev provinceScopeMembers : List DivisionMember := [{ spelling := "省", unit := .province }, { spelling := "自治区", unit := .autonomousRegion }]
abbrev provinceScope : List Unit := provinceScopeMembers.map DivisionMember.unit
abbrev countyScopeMembers : List DivisionMember := [{ spelling := "县", unit := .county }, { spelling := "自治县", unit := .autonomousCounty }]
abbrev countyScope : List Unit := countyScopeMembers.map DivisionMember.unit
abbrev cityScopeMembers : List DivisionMember := [{ spelling := "直辖市", unit := .municipality }, { spelling := "市", unit := .city }]
abbrev cityScope : List Unit := cityScopeMembers.map DivisionMember.unit
abbrev cityChildrenMembers : List DivisionMember := [{ spelling := "区", unit := .municipalDistrict }, { spelling := "县", unit := .county }]
abbrev cityChildren : List Unit := cityChildrenMembers.map DivisionMember.unit
abbrev prefectureChildrenMembers : List DivisionMember := [{ spelling := "县", unit := .county }, { spelling := "自治县", unit := .autonomousCounty }, { spelling := "市", unit := .city }]
abbrev prefectureChildren : List Unit := prefectureChildrenMembers.map DivisionMember.unit
abbrev ethnicAutonomousAreasMembers : List DivisionMember := [{ spelling := "自治区", unit := .autonomousRegion }, { spelling := "自治州", unit := .autonomousPrefecture }, { spelling := "自治县", unit := .autonomousCounty }]
abbrev ethnicAutonomousAreas : List Unit := ethnicAutonomousAreasMembers.map DivisionMember.unit
abbrev qualifiedCity : Unit := .city
abbrev prefectureParent : Unit := .autonomousPrefecture
abbrev largerCityQualification : CnLaw.Objects.ObjectId := ⟨"cn.constitution.art30.legallyLargerCity"⟩

end CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionData
