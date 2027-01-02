# Hainan FTP Offshore Duty-Free Proxy-Purchasing and Three-Tier Anti-Smuggling Bridge Mapping

- **Module path**: `CnLaw/Semantics/Administrative/HainanFtp/AntiSmugglingThreeTierBridge.lean`
- **Namespace**: `CnLaw.Semantics.Administrative.HainanFtp.AntiSmugglingThreeTierBridge`
- **Reused modules**: `HainanFtp.{AntiSmuggling, DutyFreeDiscredit, SecondLineCustomsCredit, SanwuVessels}`, `CustomsLaw.{SupervisionAndLiability, PenaltyImplementation}`, `Criminal.GeneralProvisions.SmugglingOffences`

## 1. Core Bridges and Theorem Mapping

| Bridge Chain | Models and Theorems | Verified Conclusion and Boundary |
| :--- | :--- | :--- |
| Unconditional duty-free quota resale referral | `resaleThreeTierRoute`, `quota_resale_never_local_and_repeat_zero_tax_criminalizes` | For-profit resale using others' or one's own quota never falls into local Art. 37 fines; non-profit returns `.notApplicableNonProfit` and negated smuggling premise returns `.customsNonSmugglingOrNoPenalty`; a third smuggling act after receiving two administrative penalties for smuggling within 1 year triggers Criminal Law Art. 153 even at 0 fen tax and links to discredit/attention lists; undetermined facts remain `.undeterminedOutcome` |
| Market acquisition two-reading cliff & inversion | `marketAcquisitionThreeTierCompare`, `market_readingB_cliff_inverts_customs_discretion` | At goods value `30_000_001` fen (non-serious), local Art. 37 Reading B mandates an equal-value fine plus suspension, strictly exceeding customs Art. 9's discretionary fine floor (allowing zero fine); direct purchase from a smuggler meeting the **natural-person** tax threshold (RMB 100k; unit threshold is RMB 200k) routes into Criminal Law Art. 155→153 |
| Facilitator four-tier cliff | `facilitatorFourTierBridge`, `facilitator_four_tier_cliff_and_conspiracy_gate` | Bridges local Art. 39 (RMB 300k cap, no goods confiscation), Customs Law Art. 84 (mandatory fine), Decree 752 Art. 10→9 (discretionary fine), and Criminal Law Art. 156 (conspiracy accomplice vs. exclusion without conspiracy) |
| Sanwu vessels & Art. 136 sealing interface | `publicSecurityOnlySealingConflictInterface`, `sanwu_maritime_and_sealing_conflict_interface` | Connects Sanwu vessel definition, maritime deemed smuggling (Art. 155→153), and mandatory confiscation on 3+ uses within 2 years; models the conflict interface between 2025 Public Security Law Art. 136 sealing (`fromFamily securityFamily .v2025`) with a three-valued `FactStatus` source flag and local 3-year discredit publicity (`PeriodSpec.years 3`) |

## 2. Scope Declaration

- Adds no duplicate national coverage shard and imports no unmerged open-PR module.
- Preserves undetermined states in three-valued logic and does not replace case-specific valuation or mens rea findings.
