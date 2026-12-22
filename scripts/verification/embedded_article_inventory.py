"""Shared inventory of Constitution regressions run separately from production."""

SEMANTICS_TEST_ROOT = "CnLaw/Semantics/Constitution"

EARLY_ARTICLE_TESTS = (
    "1-GeneralPrinciples/001-StateNature.lean",
    "1-GeneralPrinciples/002-PopularSovereignty.lean",
    "2-FundamentalRightsAndDuties/038-PersonalityDignity.lean",
    "2-FundamentalRightsAndDuties/039-DwellingInviolability.lean",
    "2-FundamentalRightsAndDuties/040-CommunicationsProtection.lean",
    "2-FundamentalRightsAndDuties/041-CivicSupervision.lean",
    "2-FundamentalRightsAndDuties/042-LaborAndEmployment.lean",
    "2-FundamentalRightsAndDuties/043-RestAndLeave.lean",
    "2-FundamentalRightsAndDuties/044-RetirementAndSupport.lean",
    "2-FundamentalRightsAndDuties/045-MaterialAssistance.lean",
    "2-FundamentalRightsAndDuties/046-EducationRights.lean",
    "2-FundamentalRightsAndDuties/047-CreativeFreedom.lean",
    "2-FundamentalRightsAndDuties/048-EqualRights.lean",
    "2-FundamentalRightsAndDuties/049-FamilyProtection.lean",
    "2-FundamentalRightsAndDuties/050-OverseasChinese.lean",
    "2-FundamentalRightsAndDuties/051-ExerciseLimits.lean",
    "2-FundamentalRightsAndDuties/052-UnityDuties.lean",
    "2-FundamentalRightsAndDuties/053-CivicDuties.lean",
    "2-FundamentalRightsAndDuties/054-Motherland.lean",
    "2-FundamentalRightsAndDuties/055-DefenseAndService.lean",
    "2-FundamentalRightsAndDuties/056-TaxDuty.lean",
    "3-StateInstitutions/057-CongressStatus.lean",
    "3-StateInstitutions/058-LegislativePower.lean",
    "3-StateInstitutions/059-CongressComposition.lean",
    "3-StateInstitutions/060-CongressTerm.lean",
    "3-StateInstitutions/061-CongressSessions.lean",
    "3-StateInstitutions/062-CongressPowers.lean",
    "3-StateInstitutions/063-CongressRemoval.lean",
    "3-StateInstitutions/064-CongressVoting.lean",
    "3-StateInstitutions/065-StandingCommitteeComposition.lean",
    "3-StateInstitutions/066-StandingCommitteeDuration.lean",
    "3-StateInstitutions/067-StandingCommitteePowers.lean",
    "3-StateInstitutions/068-StandingCommitteeLeadership.lean",
    "3-StateInstitutions/069-StandingCommitteeAccountability.lean",
    "3-StateInstitutions/070-SpecialCommittees.lean",
    "3-StateInstitutions/071-InvestigationCommittees.lean",
    "3-StateInstitutions/072-ProposalRights.lean",
    "3-StateInstitutions/073-Interpellation.lean",
    "3-StateInstitutions/074-DeputyProceduralProtection.lean",
    "3-StateInstitutions/075-DeputyMeetingProtection.lean",
    "3-StateInstitutions/076-DeputyDuties.lean",
    "3-StateInstitutions/077-DeputySupervisionAndRecall.lean",
    "3-StateInstitutions/078-CongressLegislativeReservation.lean",
    "3-StateInstitutions/079-PresidentialElection.lean",
    "3-StateInstitutions/080-PresidentialDomesticPowers.lean",
    "3-StateInstitutions/081-PresidentialForeignPowers.lean",
    "3-StateInstitutions/082-VicePresidentialDuties.lean",
    "3-StateInstitutions/083-PresidentialContinuance.lean",
    "3-StateInstitutions/084-PresidentialVacancies.lean",
    "3-StateInstitutions/085-StateCouncilIdentity.lean",
    "3-StateInstitutions/086-StateCouncilOrganization.lean",
    "3-StateInstitutions/087-StateCouncilTerm.lean",
    "3-StateInstitutions/088-StateCouncilMeetings.lean",
    "3-StateInstitutions/089-StateCouncilPowers.lean",
    "3-StateInstitutions/090-StateCouncilDepartmentalWork.lean",
    "3-StateInstitutions/091-StateCouncilAudit.lean",
    "3-StateInstitutions/092-StateCouncilAccountability.lean",
    "3-StateInstitutions/093-MilitaryCommission.lean",
    "3-StateInstitutions/094-MilitaryAccountability.lean",
    "3-StateInstitutions/095-LocalInstitutions.lean",
    "3-StateInstitutions/096-LocalCongressStatus.lean",
    "3-StateInstitutions/097-LocalDeputyElections.lean",
    "3-StateInstitutions/098-LocalCongressTerms.lean",
    "3-StateInstitutions/099-LocalCongressPowers.lean",
    "3-StateInstitutions/100-LocalLegislation.lean",
    "3-StateInstitutions/101-LocalPersonnel.lean",
    "3-StateInstitutions/102-LocalDeputySupervision.lean",
    "3-StateInstitutions/103-LocalCommitteeComposition.lean",
    "3-StateInstitutions/104-LocalCommitteePowers.lean",
    "3-StateInstitutions/105-LocalExecutiveStatus.lean",
    "3-StateInstitutions/106-LocalExecutiveTerm.lean",
    "3-StateInstitutions/107-LocalAdministration.lean",
    "3-StateInstitutions/108-LocalGovernmentDirection.lean",
    "3-StateInstitutions/112-AutonomousOrganComposition.lean",
)

RETAINED_ARTICLE_TESTS = (
    "1-GeneralPrinciples/003-StateOrganization.lean",
    "1-GeneralPrinciples/004-EthnicRelations.lean",
    "1-GeneralPrinciples/005-RuleOfLaw.lean",
)

REMAINING_ARTICLE_TESTS = (
    "1-GeneralPrinciples/006-EconomicSystem.lean",
    "1-GeneralPrinciples/007-StateOwnershipEconomy.lean",
    "1-GeneralPrinciples/008-CollectiveEconomy.lean",
    "1-GeneralPrinciples/009-NaturalResources.lean",
    "1-GeneralPrinciples/010-Land.lean",
    "1-GeneralPrinciples/011-NonPublicEconomy.lean",
    "1-GeneralPrinciples/012-PublicProperty.lean",
    "1-GeneralPrinciples/013-PrivateProperty.lean",
    "1-GeneralPrinciples/014-EconomicDevelopment.lean",
    "1-GeneralPrinciples/015-EconomicOrder.lean",
    "1-GeneralPrinciples/016-StateEnterprise.lean",
    "1-GeneralPrinciples/017-CollectiveEnterprise.lean",
    "1-GeneralPrinciples/018-ForeignInvestment.lean",
    "1-GeneralPrinciples/019-Education.lean",
    "1-GeneralPrinciples/020-ScienceAndTechnology.lean",
    "1-GeneralPrinciples/021-HealthAndSports.lean",
    "1-GeneralPrinciples/022-CultureAndHeritage.lean",
    "1-GeneralPrinciples/023-ProfessionalTalent.lean",
    "1-GeneralPrinciples/024-CivicEducation.lean",
    "1-GeneralPrinciples/025-PopulationPolicy.lean",
    "1-GeneralPrinciples/026-Environment.lean",
    "1-GeneralPrinciples/027-PublicService.lean",
    "1-GeneralPrinciples/028-PublicOrder.lean",
    "1-GeneralPrinciples/029-NationalDefense.lean",
    "1-GeneralPrinciples/030-AdministrativeDivisions.lean",
    "1-GeneralPrinciples/031-SpecialAdministrativeRegions.lean",
    "1-GeneralPrinciples/032-ForeignPersons.lean",
    "2-FundamentalRightsAndDuties/033-CitizenshipAndRights.lean",
    "2-FundamentalRightsAndDuties/034-ElectoralRights.lean",
    "2-FundamentalRightsAndDuties/035-PoliticalFreedoms.lean",
    "2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean",
    "2-FundamentalRightsAndDuties/037-PersonalFreedom.lean",
)

ARTICLE_TESTS = EARLY_ARTICLE_TESTS + RETAINED_ARTICLE_TESTS + REMAINING_ARTICLE_TESTS

# These are imported only by the embedded test, never by the production target.
EMBEDDED_TEST_DEPENDENCIES = {
    "3-StateInstitutions/093-MilitaryCommission.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/094-MilitaryAccountability.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/095-LocalInstitutions.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/096-LocalCongressStatus.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/097-LocalDeputyElections.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/098-LocalCongressTerms.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/099-LocalCongressPowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/100-LocalLegislation.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/101-LocalPersonnel.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/102-LocalDeputySupervision.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/103-LocalCommitteeComposition.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/104-LocalCommitteePowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/105-LocalExecutiveStatus.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/106-LocalExecutiveTerm.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/107-LocalAdministration.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/108-LocalGovernmentDirection.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/092-StateCouncilAccountability.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/091-StateCouncilAudit.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/090-StateCouncilDepartmentalWork.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/089-StateCouncilPowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/088-StateCouncilMeetings.lean": (
        "CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/087-StateCouncilTerm.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/086-StateCouncilOrganization.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/085-StateCouncilIdentity.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/084-PresidentialVacancies.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/083-PresidentialContinuance.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/082-VicePresidentialDuties.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/081-PresidentialForeignPowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/080-PresidentialDomesticPowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/079-PresidentialElection.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/078-CongressLegislativeReservation.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/077-DeputySupervisionAndRecall.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/076-DeputyDuties.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/075-DeputyMeetingProtection.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/074-DeputyProceduralProtection.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/073-Interpellation.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/072-ProposalRights.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/071-InvestigationCommittees.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/068-StandingCommitteeLeadership.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/069-StandingCommitteeAccountability.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/070-SpecialCommittees.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/067-StandingCommitteePowers.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/066-StandingCommitteeDuration.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/065-StandingCommitteeComposition.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/064-CongressVoting.lean": (
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/063-CongressRemoval.lean": (
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/062-CongressPowers.lean": (
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers",
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel",
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers",
    ),
    "3-StateInstitutions/061-CongressSessions.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress",
        "CnLawNational.N.Constitution.S001.Part001",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/060-CongressTerm.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress",
        "CnLawNational.N.Constitution.S001.Part001",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/059-CongressComposition.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress",
        "CnLawNational.N.Constitution.S001.Part001",
        "CnLawNational.N.Constitution.S001.Part002",
    ),
    "3-StateInstitutions/058-LegislativePower.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers",
        "CnLawNational.N.Constitution.S001.Part001",
    ),
    "3-StateInstitutions/057-CongressStatus.lean": (
        "CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers",
        "CnLawNational.N.Constitution.S001.Part001",
    ),
    "1-GeneralPrinciples/001-StateNature.lean": (
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature", "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/002-PopularSovereignty.lean": (
        "CnLawNormVerify.ArticleAlignment", "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty",
        "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/003-StateOrganization.lean": (
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization", "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/010-Land.lean": (
        "CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLand", "CnLawNational.N.Constitution.S001",
    ),
}
