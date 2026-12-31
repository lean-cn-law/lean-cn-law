-- @audit-tag stable-data-certificate
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableDataSource
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableData
import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.DataSource
import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.Data

namespace CnLaw.Semantics.Constitution.StateCouncil

/-- A stale payload, failed selected source or unresolved identity fails closed.
  The generated list and heads must agree with the actual selected syntax. -/
theorem stableData_agrees_with_selected_source :
    StableDataSource.selected? = some
      { offices := StableData.offices, councilHead := StableData.councilHead,
        ministryHead := StableData.ministryHead, commissionHead := StableData.commissionHead,
        compositionOrigin := StableData.compositionOrigin, councilOrigin := StableData.councilOrigin,
        departmentOrigin := StableData.departmentOrigin
        termLimitedMembers := StableData.termLimitedMembers
        termCeiling := StableData.termCeiling
        assistingMembers := StableData.assistingMembers
        assistanceRecipient := StableData.assistanceRecipient
        executiveMeetingMembers := StableData.executiveMeetingMembers
        presidingOffice := StableData.presidingOffice
        presidedMeetingMembers := StableData.presidedMeetingMembers
        durationOrigin := StableData.durationOrigin
        limitOrigin := StableData.limitOrigin
        assistanceOrigin := StableData.assistanceOrigin
        leadershipOrigin := StableData.leadershipOrigin
        standingMeetingOrigin := StableData.standingMeetingOrigin
        proceedingsOrigin := StableData.proceedingsOrigin } := by
  decide +kernel

#guard CnLaw.Generated.Corpus.Constitution.archive.editions.all fun e =>
  (StableDataSource.atEdition? e).any fun actual =>
    actual.termLimitedMembers == StableData.termLimitedMembers &&
    actual.termCeiling == StableData.termCeiling &&
    actual.assistingMembers == StableData.assistingMembers && actual.assistanceRecipient == StableData.assistanceRecipient &&
    actual.executiveMeetingMembers == StableData.executiveMeetingMembers &&
    actual.presidingOffice == StableData.presidingOffice &&
    actual.presidedMeetingMembers == StableData.presidedMeetingMembers
#guard StableData.termLimitedMembers.map OfficeMember.office == [.premier,.vicePremier,.stateCouncillor]
#guard StableData.termCeiling == 2
#guard StableData.assistingMembers.map OfficeMember.office == [.vicePremier,.stateCouncillor]
#guard StableData.assistanceRecipient == .premier
#guard StableData.executiveMeetingMembers.map OfficeMember.office == [.premier,.vicePremier,.stateCouncillor,.secretaryGeneral]
#guard StableData.presidingOffice == .premier
#guard StableData.presidedMeetingMembers.map MeetingMember.meeting == [.executive,.plenary]

end CnLaw.Semantics.Constitution.StateCouncil

#print axioms CnLaw.Semantics.Constitution.StateCouncil.stableData_agrees_with_selected_source

namespace CnLaw.Semantics.Constitution.LocalOrgans
private def expectedDivisionData : AdministrativeDivisionDataSource.Output :=
  {
    firstLevelUnits := AdministrativeDivisionData.firstLevelUnitsMembers
    provincialChildren := AdministrativeDivisionData.provincialChildrenMembers
    countyChildren := AdministrativeDivisionData.countyChildrenMembers
    provinceScope := AdministrativeDivisionData.provinceScopeMembers
    countyScope := AdministrativeDivisionData.countyScopeMembers
    cityScope := AdministrativeDivisionData.cityScopeMembers
    cityChildren := AdministrativeDivisionData.cityChildrenMembers
    prefectureChildren := AdministrativeDivisionData.prefectureChildrenMembers
    ethnicAutonomousAreas := AdministrativeDivisionData.ethnicAutonomousAreasMembers
    qualifiedCity := AdministrativeDivisionData.qualifiedCity
    prefectureParent := AdministrativeDivisionData.prefectureParent
    largerCityQualification := AdministrativeDivisionData.largerCityQualification }

theorem administrativeDivisionData_agrees_with_selected_source :
    AdministrativeDivisionDataSource.selected? = some expectedDivisionData := by
  decide +kernel

-- Every historical edition retains the independently checked category geometry.
#guard CnLaw.Generated.Corpus.Constitution.archive.editions.all fun e =>
  decide (AdministrativeDivisionDataSource.atEdition? e = some expectedDivisionData)
#guard expectedDivisionData.firstLevelUnits.map DivisionMember.unit == [.province,.autonomousRegion,.municipality]
#guard expectedDivisionData.provincialChildren.map DivisionMember.unit == [.autonomousPrefecture,.county,.autonomousCounty,.city]
#guard expectedDivisionData.countyChildren.map DivisionMember.unit == [.township,.ethnicTownship,.town]
#guard expectedDivisionData.provinceScope.map DivisionMember.unit == [.province,.autonomousRegion]
#guard expectedDivisionData.countyScope.map DivisionMember.unit == [.county,.autonomousCounty]
#guard expectedDivisionData.cityScope.map DivisionMember.unit == [.municipality,.city]
#guard expectedDivisionData.cityChildren.map DivisionMember.unit == [.municipalDistrict,.county]
#guard expectedDivisionData.prefectureChildren.map DivisionMember.unit == [.county,.autonomousCounty,.city]
#guard expectedDivisionData.ethnicAutonomousAreas.map DivisionMember.unit == [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]
#guard expectedDivisionData.qualifiedCity == .city
#guard expectedDivisionData.prefectureParent == .autonomousPrefecture
#guard expectedDivisionData.largerCityQualification.key == "cn.constitution.art30.legallyLargerCity"

end CnLaw.Semantics.Constitution.LocalOrgans

#print axioms CnLaw.Semantics.Constitution.LocalOrgans.administrativeDivisionData_agrees_with_selected_source
