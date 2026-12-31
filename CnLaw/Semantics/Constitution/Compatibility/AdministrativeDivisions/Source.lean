import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.Vocabulary
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution

/-! Compatibility data is selected from the official source tree.
No closed category list is an input to this export. -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionDataSource
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution GeneralPrinciple

structure Output where
  firstLevelUnits : List DivisionMember
  provincialChildren : List DivisionMember
  countyChildren : List DivisionMember
  provinceScope : List DivisionMember
  countyScope : List DivisionMember
  cityScope : List DivisionMember
  cityChildren : List DivisionMember
  prefectureChildren : List DivisionMember
  ethnicAutonomousAreas : List DivisionMember
  qualifiedCity : Unit
  prefectureParent : Unit
  largerCityQualification : ObjectId
  deriving DecidableEq

/-- Translation into the externally retained vocabulary, not a second
classification or inference rule. Only this type adapter is named. -/
private def ofIdentity : String → Option Unit
  | "cn.category.administrative-division.province" => some .province
  | "cn.category.administrative-division.municipality" => some .municipality
  | "cn.category.administrative-division.county" => some .county
  | "cn.category.administrative-division.city" => some .city
  | "cn.category.administrative-division.municipal-district" => some .municipalDistrict
  | "cn.category.administrative-division.township" => some .township
  | "cn.category.administrative-division.ethnic-township" => some .ethnicTownship
  | "cn.category.administrative-division.town" => some .town
  | "cn.category.administrative-division.autonomous-region" => some .autonomousRegion
  | "cn.category.administrative-division.autonomous-prefecture" => some .autonomousPrefecture
  | "cn.category.administrative-division.autonomous-county" => some .autonomousCounty
  | _ => none

private def token : Unit → String
  | .province => "province"
  | .municipality => "municipality"
  | .county => "county"
  | .city => "city"
  | .municipalDistrict => "municipalDistrict"
  | .township => "township"
  | .ethnicTownship => "ethnicTownship"
  | .town => "town"
  | .autonomousRegion => "autonomousRegion"
  | .autonomousPrefecture => "autonomousPrefecture"
  | .autonomousCounty => "autonomousCounty"
  | .specialAdministrativeRegion => "specialAdministrativeRegion"
  | .region => "region"
  | .peopleCommune => "peopleCommune"

private def registry := (CnLaw.Syntax.Static.Corpus.registryFor
  CnLaw.Generated.Corpus.Constitution.archive articlePreparedWindows.referenceFor?
  [article1,article30]).toOption


def atEdition? (e : Edition) : Option Output := do
  let db ← registry
  let outline ← (db.atEdition (article30.key `divisionOutline) e).toOption
  let system ← (← (query outline `divisionOutline.system).toOption).cursor.objectId.toOption
  guard (system.key == "cn.classification.administrative-division")
  let group (owner name : Lean.Name) (role : UD.DepRel) : Option (List DivisionMember) := do
    let selected ← (db.atEdition (article30.key owner) e).toOption
    let c := (← (query selected name).toOption).cursor
    guard (c.node.row.grammar.dependency == some role)
    let members := (← c.coordination).members
    members.mapM fun m => do
      let h ← m.nominalHead.toOption
      let unit ← ofIdentity (← (h.categoryKeyFor system).toOption).key
      return { spelling := h.spelling, unit }
  let national ← group `divisionOutline `divisionOutline.nationalUnits .obj
  let provinceScope ← group `divisionOutline `divisionOutline.provincialParents .nsubj
  let provincialChildren ← group `divisionOutline `divisionOutline.provincialUnits .obj
  let countyScope ← group `divisionOutline `divisionOutline.countyParents .nsubj
  let countyChildren ← group `divisionOutline `divisionOutline.countyUnits .obj
  let cityScope ← group `cityDivision `cityDivision.parentScope .nsubj
  let cityChildren ← group `cityDivision `cityDivision.units .obj
  let prefectureChildren ← group `prefectureDivision `prefectureDivision.units .obj
  let ethnicAutonomousAreas ← group `autonomousAreas `autonomousAreas.units .nsubj
  let city ← (db.atEdition (article30.key `cityDivision) e).toOption
  let parentScope := (← (query city `cityDivision.parentScope).toOption).cursor
  let members := (← parentScope.coordination).members
  let condition ← (query city `cityDivision.qualifiedCity).toOption
  let [qualified] := members.filter (fun member =>
    member.node.start ≤ condition.id && condition.id < member.id) | none
  let qualifiedHead ← qualified.nominalHead.toOption
  let qualifiedCity ← ofIdentity (← (qualifiedHead.categoryKeyFor system).toOption).key
  let largerCityQualification ← condition.cursor.objectId.toOption
  let prefecture ← (db.atEdition (article30.key `prefectureDivision) e).toOption
  let prefectureRoot := (← (query prefecture `prefectureDivision).toOption).cursor
  let parent ← prefectureRoot.role .nsubj
  let prefectureParent ← ofIdentity (← (parent.categoryKeyFor system).toOption).key
  return {
    firstLevelUnits := national
    provincialChildren := provincialChildren
    countyChildren := countyChildren
    provinceScope := provinceScope
    countyScope := countyScope
    cityScope := cityScope
    cityChildren := cityChildren
    prefectureChildren := prefectureChildren
    ethnicAutonomousAreas := ethnicAutonomousAreas
    qualifiedCity, prefectureParent, largerCityQualification }

def selected? : Option Output := atEdition? .amended2018

def render (value : Output) : String :=
  let member := fun (m : DivisionMember) => "{ spelling := " ++ reprStr m.spelling ++
    ", unit := ." ++ token m.unit ++ " }"
  let line := fun name xs => "abbrev " ++ name ++ "Members : List DivisionMember := [" ++
    String.intercalate ", " (xs.map member) ++ "]\n" ++
    "abbrev " ++ name ++ " : List Unit := " ++ name ++ "Members.map DivisionMember.unit\n"
  "import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.Vocabulary\nimport CnLaw.Kernel.Entity.ObjectId\n\n/-! GENERATED: AdministrativeDivisionDataSource; do not edit. -/\nnamespace CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionData\n\n" ++
  line "firstLevelUnits" value.firstLevelUnits ++
  line "provincialChildren" value.provincialChildren ++
  line "countyChildren" value.countyChildren ++
  line "provinceScope" value.provinceScope ++
  line "countyScope" value.countyScope ++
  line "cityScope" value.cityScope ++
  line "cityChildren" value.cityChildren ++
  line "prefectureChildren" value.prefectureChildren ++
  line "ethnicAutonomousAreas" value.ethnicAutonomousAreas ++
  "abbrev qualifiedCity : Unit := ." ++ token value.qualifiedCity ++ "\n" ++
  "abbrev prefectureParent : Unit := ." ++ token value.prefectureParent ++ "\n" ++
  "abbrev largerCityQualification : CnLaw.Objects.ObjectId := ⟨" ++ reprStr value.largerCityQualification.key ++ "⟩\n" ++
  "\nend CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionData\n"

end CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionDataSource
