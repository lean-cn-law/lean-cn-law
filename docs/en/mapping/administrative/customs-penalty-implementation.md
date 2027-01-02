# Regulations on the Implementation of Customs Administrative Penalties (2022 Revision) Mapping

- **Module path**: `CnLaw/Semantics/Administrative/CustomsLaw/PenaltyImplementation.lean`
- **Namespace**: `CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation`
- **Source identity**: `LawIdentity.pending "sc_decree_752_customs_penalty_2022" "中华人民共和国海关行政处罚实施条例"` (edition key `"2022-05-01"`)
- **Promulgation and revision**: Promulgated by State Council Decree No. 420 on 2004-09-19; revised by State Council Decree No. 752 on 2022-03-29, effective 2022-05-01
- **Reused upper-level statute**: `CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability` (Customs Law Arts. 82–84)

## 1. Core Rules and Theorem Mapping

| Article | Models and Theorems | Verified Conclusion and Boundary |
| :--- | :--- | :--- |
| Art. 7 | `art7SmugglingModes`, `art7IsSmuggling`, `art7_isSmuggling_tristate_iff` | Three-valued conjunctive test across six smuggling modalities; undetermined prerequisites stay `.undetermined` |
| Art. 8 | `art8DeemedSmuggling`, `art8_bridges_customsLaw_art83`, `art8_dutiable_articles_omission` | Matches Customs Law Art. 83 under the five-field mapping; preserves literal omission of dutiable "articles" in item (2); item (1) explicitly writes "knowing" (not explicitly written in Customs Law Art. 83(1) as recorded in repo) |
| Art. 9 | `art9Penalty`, `art9ConveyanceAndDeviceRule`, `art9_penalty_exact_caps_and_discretionary_fine`, `art9p2_three_times_threshold_and_special_device` | All four sub-categories impose mandatory confiscation and discretionary fines (RMB 1M / 100k / equal value / 3x evaded tax); para. 2 mandates confiscation for dedicated or 3+ uses within 2 years; possessing hidden compartments mandates confiscation/demolition while actual use independently triggers aggravation |
| Art. 10 vs. Customs Law Art. 84 | `art10ConspiracyRule`, `art10_vs_customsLaw_art84_mandatory_fine_conflict` | For non-criminal conspiracy facilitation, Customs Law Art. 84 mandates a fine whereas Art. 10 delegates to Art. 9's discretionary fine, producing a cross-tier rigidity conflict |
| Art. 11 (2022) | `art11QualificationRule`, `art11_subject_rigidity_asymmetry` | Upon smuggling crime or 2+ smuggling acts within 1 year, supervised-goods enterprises face discretionary revocation while declaration enterprises/staff face mandatory prohibition |
| Art. 15 | `art15FineWithinStatutoryRange`, `art15_overlap_and_exact_ratio_boundaries` | Five misdeclaration tiers using exact integer cross-multiplication for fine legality (warning-only branch in items (1)/(2) tracked outside numeric fine bounds; item (5) FX/export-rebate at 10%–50% of declared price); items (1) and (2) overlap on `[RMB 1,000, RMB 10,000]`; smuggling bars Art. 15 |
| Arts. 22 & 26 (2022) | `art22SanctionRule`, `art26SanctionRule`, `art22_art26_vs_art9_confiscation_and_six_month_cap` | Art. 22 warns plus discretionary fine up to RMB 50k and confiscates illegal gains only when `hasIllegalGains` holds, without confiscating goods or conveyances; Art. 26 (2022, 3 items) orders correction and warning plus up to 6 months suspension (7 months exceeds authority) |

## 2. Scope and Accounting Conventions

- Monetary amounts use integer RMB fen (`Nat`); ratio checks use integer cross-multiplication with zero rounding loss.
- Statutory periods (1 year, 2 years, 6 months) stay in calendar year/month units rather than fixed-day approximations.
- This module does not replace case-specific fact finding, enforcement jurisdiction allocation, or concurrence rules among Art. 9 categories.
