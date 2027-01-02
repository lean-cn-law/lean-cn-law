# Formalization Mapping: Admin–Criminal Case Transfer and Reverse Linkage (2020 & 2021)

- **Module Path**: `CnLaw/Semantics/Administrative/AdministrativePenalty/AdminCriminalTransferLinkage.lean`
- **Namespace**: `CnLaw.Semantics.Administrative.AdministrativePenalty.AdminCriminalTransferLinkage`
- **Primary Sources**: *Provisions on Transfer of Suspected Criminal Cases by Administrative Enforcement Agencies* (revised 2020-08-07, State Council Decree No. 730, pending key `sc_decree_730_2020`); *SPP Provisions on Advancing Linkage between Administrative Enforcement and Criminal Justice* (`Gao Jian Fa Shi Zi [2021] No. 4`, effective 2021-09-06, repealing the 2001 edition, pending key `gaojian_2021_4`)

## I. Rule and Theorem Mapping

| Articles | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| SC Art. 3 | `art3TransferRequired`, `art3_transfer_required_iff` | General mandatory transfer of suspected crimes, plus the 2020 IP reasonable-suspicion pathway requiring police evidence gathering |
| SC Arts. 5, 8, 9 | `art5TransferApprovalCompliant`, `art8PoliceReviewAndFiling`, `art9ReconsiderationAndSupervision`, `art5_art8_art9_timing_bounds` | Task force size >= 2, 3-day approval, 24-hour dispatch; 3-day police filing review; three separate 3-day reconsideration and prosecutorial supervision windows |
| SC Art. 11 | `art11NoFineSubstitutionAndOffset`, `art11_no_fine_sub_and_offset_iff` | Bars replacing transfer with administrative penalty; preserves prior warnings/suspensions/revocations; offsets prior fines against criminal fines |
| SPP Arts. 7–9, 13, 16 × SC Arts. 10, 13, 18–19 | `sppArt7ForwardSupervision`, `sppArt8ReverseLinkage`, `dutyCrimeReferralAndSevenDayDeadlines`, `spp_bidirectional_and_deadlines_verified` | Forward prosecutorial supervision and police notice; 3-day reverse administrative-penalty opinion after non-prosecution (two-month reply modeled symbolically without 60-day approximation); duty-crime referral; 7-day written consultation and platform-entry deadlines |

## II. Scope & Three-Valued Semantics Statement

- This module models statutory transfer thresholds, procedural deadlines, and bidirectional linkage rules without substituting for substantive criminal-filing or administrative-penalty determinations.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
