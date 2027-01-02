# Online Obscene Electronic Information Interpretations (Fa Shi [2004] No. 11, [2010] No. 3, [2017] No. 19) Mapping

- **Module path**: `CnLaw/Semantics/Criminal/GeneralProvisions/OnlineObscenityInterp.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.OnlineObscenityInterp`
- **Primary sources**: Fa Shi [2004] No. 11 (effective 2004-09-06), Fa Shi [2010] No. 3 (effective 2010-02-04), and Fa Shi [2017] No. 19 cloud-drive reply (effective 2017-12-01)
- **Companion statute**: Criminal Law of the PRC (`cn_08_001`) Arts. 363(1), 364(1), and 367(1), bridged to `ObscenePublicationsCrimes`

## Rule and Theorem Mapping

| Articles | Models & Theorems | Legal Meaning and Scope |
| :--- | :--- | :--- |
| 2004 Interp. Arts. 1–2 × 2010 Interp. Art. 1 | `profitBaseThreshold`, `evaluateProfitObscenityTier`, `profitTier_anchor_and_multipliers` | Encodes the 6 profit-seeking thresholds and 5x/25x tiers; halves all 6 thresholds when content depicts minors under 14; preserves undetermined when there is no explicit negation of serious consequences |
| 2004 Interp. Art. 3 × 2010 Interp. Arts. 2–3 | `evaluateNonProfitDissemination`, `nonProfit_anchor_and_iff`, `nonProfit_boundaries_and_undetermined` | Encodes the 2x non-profit thresholds (e.g., 40 videos; halved to 20 for under-14 content) and the 30-member group rule; preserves undetermined when there is no explicit negation |
| 2004 Interp. Arts. 6, 9 × 2010 Interp. Art. 11 × 2017 Reply | `art6AggravationUnder18`, `art9Exclusions`, `art11ProfitFineBoundsFen`, `cloudDriveComprehensiveReviewRequired` | Encodes under-18 sentencing aggravation, medical/artistic exclusions, 1x–5x fine guidance, and mandatory comprehensive review for cloud-drive cases |
| Cross-article structural theorems | `targeted_private_adult_intimate_media_structural_gap`, `age_14_to_17_minor_media_threshold_cliff`, `art9_no_good_faith_evidence_preservation_exclusion` | Proves targeted private sharing of a small number of adult intimate videos fails both Arts. 363 and 364; proves the 14–17 minor threshold cliff against under-18 aggravation; records absence of a good-faith evidence-preservation exclusion |

## Scope Boundary

- This module formalizes the literal text of the three interpretations alongside Criminal Law Arts. 363–364 and does not displace general-part defenses or judicial assessment of serious consequences.
- Three-valued strong Kleene evaluators return negated only upon explicit negation of a required element; if there is no explicit negation while material facts remain unresolved, they return undetermined.
