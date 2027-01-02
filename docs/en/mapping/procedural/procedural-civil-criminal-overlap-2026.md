# Formalization Mapping: SPC Rules on Civil Disputes Involving Crime (`Fa Shi [2026] No. 19`)

- **Module Path**: `CnLaw/Semantics/Procedural/CivilCriminalOverlap/ParallelTrialAndOrderRelativity.lean`
- **Namespace**: `CnLaw.Semantics.Procedural.CivilCriminalOverlap.ParallelTrialAndOrderRelativity`
- **Primary Source**: *SPC Rules on Civil Disputes Involving Crime* (`Fa Shi [2026] No. 19`, adopted 2025-08-25, effective 2026-09-22, registered key `civil_criminal_overlap`, edition `"2025-08-25"`)

## I. Rule and Theorem Mapping

| Articles | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Arts. 2–5 | `art2IsSameFact`, `art3_5ParallelTrialAndStay`, `art2_same_fact_iff`, `art4_parallel_trial_and_stay_iff` | Distinguishes same facts from related facts; mandates parallel trial for related disputes (returning `.undeterminedProcedure` if same-fact or undetermined) and stays only when basic civil facts depend on an unconcluded criminal judgment |
| Art. 6 | `art6CriminalJudgmentFactBinding`, `art6_fact_binding_and_escalation_verified` | Exempts facts in effective criminal judgments from proof unless rebutted by sufficient contrary evidence, with notice and escalation for conviction facts |
| Art. 8 | `art8ProofStandardRelativity`, `art8_proof_standard_relativity_iff` | Facts unproven under the criminal standard may still be found under the civil standard (dual-track relativity of legal orders) |
| Arts. 9, 14 | `art9CivilDeductionSupported`, `art14IllegalFundraisingExecStay`, `art9_civil_deduction_iff`, `art14_fundraising_exec_stay_iff` | Offsets criminal recovery/restitution against civil liability and models stay and offset conditions for illegal fundraising execution (transfer and termination follow the statutory text) |
| Art. 15 (Art. 16 companion) | `art15NoCriminalLiabilityCivilProceeds`, `art15_civil_proceeds_iff` | Models Art. 15(1) duty to accept civil suits based on the same facts after non-filing, dismissal, non-prosecution, acquittal, or exemption from criminal responsibility (Art. 15(2) and Art. 16 cited as companion text) |
| Arts. 17–20 | `art17_20CriminalContractValidity`, `art19_20_contract_validity_verified` | Three-valued `FactStatus` inputs throughout; rejects Art. 154 invalidity claims for collusion (distinguishing effectiveness against the organization), adds a fault gate for unauthorized non-apparent agency, and models embezzlement/misappropriation |

## II. Scope & Three-Valued Semantics Statement

- This module formalizes the statutory text and logical structure of `Fa Shi [2026] No. 19` without substituting for judicial fact-finding on identity of basic facts, rebuttal sufficiency, or counterparty fault.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
