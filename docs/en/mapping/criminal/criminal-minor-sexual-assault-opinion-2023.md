# Formalization Mapping: 2023 Four-Ministry Opinion on Criminal Cases of Sexual Assault against Minors

- **Module Path**: `CnLaw/Semantics/Criminal/GeneralProvisions/MinorSexualAssaultOpinion2023.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.MinorSexualAssaultOpinion2023`
- **Primary Source**: Joint Opinion on Handling Criminal Cases of Sexual Assault against Minors (issued 2023-05-24, effective 2023-06-01, repealing `Fa Fa [2013] No. 12`, pending key `fayan_2023_minor_sexual`)
- **Cross-Law Bridges**: Criminal Law (`cn_08_001`) Arts. 236, 236-1, 237, 358, 359 (`PersonalRightsAndSelfDefense.art236AggravationProngs`, `art237ChildMolestationProngs`); Minors Protection Law (`MinorsProtectionLaw.LegalLiability` Arts. 117, 118, 126)

## I. Rule and Theorem Mapping

| Articles | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Arts. 1–3 | `art1CoveredOffenses`, `art1CoveredOffensesMapping`, `art2PrinciplesCompliance`, `art3FemaleStaffParticipation`, `art2_art3_three_valued_spec` | Enumerates 9 listed sexual offenses against minors; enforces dual protection when defendant is a minor; requires female staff involvement/interviewing for female minor victims |
| Arts. 5–7, 16 | `art5DirectFilingRequired`, `art5ReviewWithinSevenDays`, `art6_7JurisdictionUncertainAction`, `art16PublicDocumentAllowed`, `art5_6_7_16_iff` | 4 mandatory direct-filing triggers and 7-day principle review ceiling; urgent protection regardless of jurisdiction; strict identity non-disclosure in public judicial documents |
| Arts. 17–18 | `art17KnowsYoungGirl`, `art18InPublicPresence`, `art17_art18_exact_boundaries` | Presumes knowledge under age 12 and contextual review for ages 12–13; public presence holds regardless of actual witnessing, bridged to Criminal Law Arts. 236/237 |
| Arts. 23, 30–31 | `art23RepeatQuestioningAllowed`, `art30NonExperientialDetailAdmissible`, `art31TrueWillComprehensiveAssessment`, `art23_30_31_spec` | Single-interview dual gate; non-experiential detail admissibility; prohibits sole reliance on explicit objection or consent for victims aged 14–17 |
| Arts. 33–35, 37–38, 40 | `art33HivPepTriggered`, `art34GuardianReprimandBridge`, `art35RevocationAndSupport`, `art37_38MinorsLawBridge`, `art40EffectiveEdition` | HIV post-exposure prophylaxis; bridges to Minors Protection Law Arts. 118, 117, and 126; switches effective edition on 2023-06-01 repealing `Fa Fa [2013] No. 12` |

## II. Scope & Three-Valued Semantics Statement

- This module models statutory structures and cross-law interfaces from the official 2023 joint opinion text and does not replace judicial fact-finding on evaluative standards such as proof beyond reasonable doubt or holistic assessment.
- Three-valued strong Kleene predicates return negated only when a required element is explicitly negated; where no element is negated and at least one required fact remains undetermined, the result remains undetermined.
