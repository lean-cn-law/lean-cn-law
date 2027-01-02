# Juvenile Criminal Cases Interpretation (Fa Shi [2006] No. 1) Mapping

- **Module path**: `CnLaw/Semantics/Criminal/GeneralProvisions/JuvenileCriminalCasesInterp.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.JuvenileCriminalCasesInterp`
- **Primary source**: Interpretation of the Supreme People's Court on Several Issues Concerning the Specific Application of Law in the Trial of Juvenile Criminal Cases (Fa Shi [2006] No. 1, effective 2006-01-23)
- **Companion statute**: Criminal Law of the PRC (`cn_08_001`) Arts. 17, 37, 72, 236(2), 237, and 269, bridged to `PersonalRightsAndSelfDefense`

## Rule and Theorem Mapping

| Articles | Models & Theorems | Legal Meaning and Scope |
| :--- | :--- | :--- |
| Arts. 1, 2, 4 | `reachedFullAge`, `isJuvenileCriminalCase`, `art4DeterminesReachedAge`, `art2_birthday_vs_next_day_boundaries` | Full age starts on the day after the Gregorian birthday; juvenile cases cover ages 14 to under 18; unresolvable age doubts default below threshold, while proven age with unknown exact birthdate still qualifies |
| Arts. 5, 10 | `art17Para2Offences`, `art5LiableAge14To16`, `art10EvaluateConversion`, `art10_anchor_and_exact_branches` | Ages 14 to under 16 bear liability only for the 8 enumerated offences under Art. 17(2) (excluding Amendment XI's 2021 Art. 17(3) approval rule); no robbery conversion for ages 14 to under 16 |
| Art. 6 × Criminal Law Art. 236(2) | `art6CloseAgeSexExemption`, `art6_established_iff`, `art6_negated_iff`, `art6_sixteen_year_single_day_cliff_bridge`, `art6_literal_girl_intercourse_asymmetry` | Close-age exemption applies when all criteria hold and stays undetermined whenever there is no explicit negation of required facts; proves the single-day cliff at age 16 and literal restriction to sexual intercourse with a girl under 14 |
| Arts. 7, 9 | `art7EvaluateMinorDemand`, `art9TheftExemptionEligible`, `art9_three_times_boundary_and_undetermined` | Distinguishes minor school extortion rules for ages 14–16 versus 16–18; models theft exemption up to 3 counts with confession, restitution, and one qualifying factor, preserving undetermined when there is no explicit negation |
| Arts. 15, 16, 17 | `art15FineFloorFen`, `art15FineValidFen`, `art16ShallGrantProbation`, `art17ShallExemptPunishment` | Encodes the 500 RMB (50,000 fen) minimum fine floor, mandatory probation triggers, and mandatory exemption from punishment triggers using exact three-valued semantics |

## Scope Boundary

- This module formalizes the literal text of Fa Shi [2006] No. 1 and does not replace judicial discretion regarding minor circumstances, serious consequences, or rehabilitation.
- Three-valued strong Kleene evaluators return negated only upon explicit negation of a required element; if there is no explicit negation while material facts remain unknown, they return undetermined.
