# Formalization Mapping: 2025 Public Security Administration Punishment Law Arts. 134–144

- **Module Path**: `CnLaw/Semantics/Administrative/PublicSecurityPenalty/SealingAndSupplementaryRules.lean`
- **Namespace**: `CnLaw.Semantics.Administrative.PublicSecurityPenalty.SealingAndSupplementaryRules`
- **Primary Source**: Public Security Administration Punishment Law of the PRC (revised 2025-06-27, effective 2026-01-01, `cn_04_046`)
- **Cross-Law Bridges**: `HainanFtp.DutyFreeDiscredit` (Arts. 3/5 three-year publicity period), `Criminal.Sentencing.OccupationalBan` (Criminal Law Art. 37-1 occupational ban)
- **Non-Overlap Note**: Leaves open PRs #4166/#4167/#4169 and existing 5 procedural modules untouched.

## I. Rule and Theorem Mapping

| Articles | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Art. 134 | `art134PublicOfficialNotice`, `art134_official_notice_iff` | Public-official notice to supervision organs when statutory sanction is required |
| Art. 135 | `art135FineSeparationCompliant`, `art135_fine_separation_iff` | Fine separation, full treasury remittance, no rebate, and no budget linkage |
| Art. 136 | `art136RecordSealing`, `art136_sealing_and_exceptions_iff` | Seals public-security violation records and bans public disclosure with two statutory exceptions and confidentiality duty |
| Art. 136 Conflict | `art136VsLocalDiscreditPublicityConflict`, `art136_conflicts_with_public_security_discredit_publicity` | Direct conflict when non-criminal public-security penalty triggers three-year local discredit publicity |
| Art. 138 | `art138PersonalInfoUseAllowed`, `art138_personal_info_iff` | Bars unrelated use, sale, or external disclosure of investigative personal data and samples |
| Art. 142 | `art142CoastGuardAuthority`, `art142_coast_guard_iff` | Coast guard maritime public-security enforcement authority |
| Art. 144 | `art144InForce2025Revision`, `art144_in_force_iff` | Effective-date boundary on `2026-01-01` using calendar integers |

## II. Scope & Three-Valued Semantics Statement

- This module formalizes the statutory text of Arts. 134–136, 138, 142, and 144 alongside logical conflict boundaries with local discredit publicity rules; it does not substitute for judicial determinations of specific national authorization instruments.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
