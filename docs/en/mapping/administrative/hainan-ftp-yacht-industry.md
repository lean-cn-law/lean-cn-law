# Hainan Free Trade Port Yacht Industry Promotion Regulation (2022-07-01) Semantic Mapping

Model: [`CnLaw/Semantics/Administrative/HainanFtp/YachtIndustryPromotion.lean`](../../../../CnLaw/Semantics/Administrative/HainanFtp/YachtIndustryPromotion.lean), source key `hainan_ftp_yacht_industry_2022`, version tag `2022-07-01`. Based on the 56-article Hainan Free Trade Port Yacht Industry Promotion Regulation (adopted 2022-03-25, effective 2022-07-01); all monetary amounts use integer fen (10,000 yuan = 1,000,000 fen).

| Provision | Lean definitions / theorems |
|---|---|
| Art. 2, Art. 55(1) | `art2Art55ExclusionList`, `art2Art55ExclusionMapping`, `art2Art55YachtScope`; theorems `art2_any_exclusion_established_negates`, `art2_exclusion_undetermined_stays_pending`, `art2_no_exclusion_power_boundary` |
| Art. 22(1) | `art22RegistrationEligibility`; theorem `art22_registration_eligibility_boundary` |
| Art. 24 | `art24AgeRelaxation`; theorem `art24_age_boundary` (age ceiling 5, boundary 5/6; no baseline age is specified) |
| Art. 25(2) | `art25LeasingOperatorQualification`; theorem `art25_leasing_operator_age_boundary` (age boundary 65/66) |
| Art. 25(3) | `art25CertificateReplacement`, `art25ShortTermNoReplacement`; theorem `art25_certificate_route_boundary` |
| Art. 26 | `art26PassengerShipRegimeRequired`; theorem `art26_quota_boundary` (boundary 29/30) |
| Art. 27 | `art27RealNameCompliance`; theorem `art27_real_name_compliance_iff` |
| Art. 28(1) | `art28NavigationRules`, `art28NavigationRulesMapping`, `art28NavigationCompliance`, `art28NightNavigation`; theorems `art28_navigation_compliance_iff`, `art28_night_navigation_boundary` |
| Art. 28(2) | `art28EntryExitProhibited`; theorem `art28_entry_exit_prohibited_boundary` |
| Art. 31(2), (3) | `art31LeaseDuties`, `art31LeaseDutiesMapping`, `art31DutyCompliance`, `art31BeyondTwentyNmProhibited`; theorems `art31_five_duties_compliance_iff`, `art31_coastal_distance_boundary` ("beyond" means strictly greater than 20, boundary 20/21) |
| Art. 38(2) | `art38BoardingInspectionPrinciple`; theorem `art38_boarding_inspection_boundary` |
| Art. 46 | `art46Penalty`; theorem `art46_penalty_boundary` |
| Art. 47–50 | `art47Penalty`, `art48Penalty`, `art49Penalty`, `art50Penalty`; theorems `art47_penalty_boundary`, `art48_penalty_boundary`, `art49_penalty_boundary`, `art50_penalty_boundary` |
| Art. 51 | `art51Penalty`; theorems `art51_gain_boundary` (illegal-gain boundary 999,999/1,000,000 fen) and `penalty_tiers_share_30000_yuan_endpoints` |
| Art. 52 | `art52Subjects`, `art52SubjectsMapping`, `art52LiabilityScope`; theorems `art52_only_public_subjects`, `art52_private_operators_excluded` |
| Art. 53, Art. 56 | `art53ReferralStatus`, `art56EffectiveDate`; theorems `art53_referral_established_iff`, `art56_effective_date` (2022-07-01) |
| Cross-law bridge | `yacht_art84_authorized`, `yacht_penalty_no_ultra_vires`, `yacht_revoke_business_license_defect`, `yacht_rule_fine_cap_defect` |
**Model boundaries and legal-review points**
- Excluded categories, mechanical propulsion, and the open-ended "other vessels" in Art. 2 and Art. 55(1) enter as external facts; whether unlisted vessel types fall within the yacht definition requires review.
- Art. 24 models the 5-year ceiling in whole `Nat` years; no statutory baseline age is provided, so no baseline comparison is modeled.
- "Short term" in Art. 25(3) is undefined and remains an external `FactStatus` input; in the serious tier of Art. 46, the operator is subject to suspension up to revocation of the competency certificate without a separately stated fine, so the operator fine fields are set to zero and whether a fine also applies requires legal review.
- Illegal gains under Art. 51 are measured in fen; 999,999 and 1,000,000 fen fall under different fine structures because "less than 10,000 yuan" is strictly less than 1,000,000 fen.

**Cross-law bridge boundary**: The Legislation Law Art. 84(3) authorization route, provincial-local-regulation penalty powers, and rule fine cap are used only for bridge verification; the factual supplemental procedure is left to the legislative record.
