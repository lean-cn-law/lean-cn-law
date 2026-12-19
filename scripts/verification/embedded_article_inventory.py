"""Shared inventory of Constitution regressions run separately from production."""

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
    "1-GeneralPrinciples/001-StateNature.lean": (
        "CnLawNormVerify.ConstitutionStateNature", "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/002-PopularSovereignty.lean": (
        "CnLawNormVerify.ArticleAlignment", "CnLawNormVerify.ConstitutionSovereignty",
        "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/003-StateOrganization.lean": (
        "CnLawNormVerify.ConstitutionOrganization", "CnLawNational.N.Constitution.S001",
    ),
    "1-GeneralPrinciples/010-Land.lean": (
        "CnLawNormVerify.ConstitutionLand", "CnLawNational.N.Constitution.S001",
    ),
}
