# Formalization Mapping: 2020 Guiding Opinions on Self-Defense (`Fa Fa [2020] No. 31`)

- **Module Path**: `CnLaw/Semantics/Criminal/GeneralProvisions/SelfDefenseGuidance2020.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.SelfDefenseGuidance2020`
- **Primary Source**: Joint Guiding Opinions on Lawfully Applying the System of Justifiable Defense (`Fa Fa [2020] No. 31`, issued 2020-08-28, 22 items, pending key `fafa_2020_31`)
- **Cross-Law Bridges**: Criminal Law (`cn_08_001`) Art. 18 (`CriminalCapacityLeniency`), Art. 20 (`PersonalRightsAndSelfDefense`), Art. 21 (`CriminalNecessity`); Civil Code (`cn_03_001`) Art. 181 (`CivilCodeDefenses`)

## I. Rule and Theorem Mapping

| Items | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Items 5–6 | `art5QualifiesUnlawfulInfringement`, `art6IsOngoingInfringement`, `art5_art6_iff` | Item 5 acts as a positive recognizer for four listed protected interests without negating unlisted state/public interests; Item 6 covers imminent danger, temporary interruption with continuation risk, and recoverable property pursuit, with clear termination taking priority |
| Item 7 (sentence group 2) | `art7CounterattackAgainstIncapableAllowed`, `art7_retreat_threshold_pointwise_matches_art21_necessity` | Proves pointwise equality on the single `noOtherWay` slice against Art. 21 necessity with the other seven inputs fixed when `K=.established, S=.negated`; includes the `K=.established, S=.established, N=.negated` counterexample disproving unconditional equivalence |
| Items 8–10 | `art8_10ValidDefenseCharacter`, `art8_10_specs_and_prior_prep_non_veto` | Excludes provocation and two abuses of defense; splits Item 9 pathway 2 into a three-part conjunction (`otherStruckFirst`, `victimTriedToAvoidConflict`, `otherContinuedInfringement`); returns `.undetermined` rather than `.negated` when no bar holds and none of the three positive pathways fire; prior defense preparation is not an independent veto |
| Items 13, 18 | `art13IsMajorHarm`, `art18GeneralDefenseFallbackBridge`, `art13_and_art18_core_theorems` | Excludes graded, attributable slight injury and below from major harm; cites Item 15 as text only; under established general self-defense prerequisites, failing special-defense prerequisites does not bar ordinary justifiable defense when limits are not clearly exceeded |
| Regressions | `eight_official_benchmark_cases_calibrated`, `synthetic_boundary_and_ablation_regressions` | Eight calibrated examples drawn from official benchmark cases (Case 7 Yang Jianping corrected to `.otherPersonRights`), plus synthetic single-factor/ablation regressions without real case names |

## II. Scope & Three-Valued Semantics Statement

- This module formalizes selected rules of Items 5–10, 13, and 18 with conditional links to existing models (Item 15 cited as text only), and does not replace judicial fact-finding on evaluative standards such as public common perception.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
