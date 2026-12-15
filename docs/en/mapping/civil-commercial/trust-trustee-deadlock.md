# Trust Law: Trustee Appointment, Co-Trustee Deadlock, and Resignation Consent

Module: [TrusteeDeadlock.lean](../../../../CnLaw/Semantics/CivilCommercial/Trust/TrusteeDeadlock.lean).

## 1. Source and edition

- Trust Law of the People's Republic of China, adopted 28 April 2001 and in force from 1 October 2001, Articles 13, 31, 38, 40, 49 and 52.
- Article locations and verbatim quotations are anchored to the national-law skeleton `CnLawNational.S.CivilCommercial.S016`, pinned to `lexifina/china-law@8cfb75cfc5`, paths `法律/信托法/第xxx条.md`. The official text is published in the National Laws and Regulations Database.
- This module does not convert court appointment, regulatory approval, or trust-instrument terms into express rules of Articles 13, 31 or 38.

Source checked: 14 December 2026.

## 2. Scope

### 2.1 Article 13(2): appointment under a testamentary trust

Where the will provides another appointment rule, that rule controls. Otherwise the beneficiaries appoint another trustee. The model recognises a determinate appointment only when all beneficiaries choose the same person. Different choices, or a beneficiary who has not yet chosen, leave Article 13(2) itself without a unique trustee. `none` means that no appointment has been formed; it is not a legal finding that a person is disqualified.

### 2.2 Article 31(3): disagreement among co-trustees

Where the trust instrument is silent, the text says “the settlor, the beneficiary, or an interested party shall decide.” The module keeps two literal readings side by side:

- any-one reading: every decision actually made enters the set of effective decisions;
- joint reading: decisions actually made must all agree, otherwise there is no decision.

Neither reading is shown to have been excluded by an authoritative interpretation. The model proves disagreement and deadlock on the same case; it does not assert a priority between the readings and does not invent majority voting or a ranking of decision-makers.

### 2.3 Articles 38, 40, 49 and 52: resignation and replacement

Article 38(1) requires the consent of both the settlor and the beneficiary. If the settlor dies, the article itself provides no substitute or representative consent. Article 40 starts only after the trustee's duties have terminated. Article 49(1) limits the court-ruling route to the rights in Articles 20–23. Article 52 states that the trust does not terminate on the death of the settlor or trustee, loss of civil capacity, lawful dissolution, revocation or bankruptcy of the trustee, or the trustee's resignation, unless this Law or the trust instrument provides otherwise. The model therefore separates “resignation not approved,” “duties not terminated,” and “replacement not yet triggered.”

Public-trust resignation is governed by the final sentence of Article 38(1), which refers to other provisions of the Law. This module does not generalise those provisions.

## 3. Theorem map

All theorems are in the namespace `CnLaw.Semantics.TrusteeDeadlock`.

| Provision and purpose | Theorem and exact conclusion |
|---|---|
| Art. 13(2), unanimous appointment | `unanimousChoice_eq_some_iff`: unanimous appointment holds exactly when the first beneficiary chose t and every other beneficiary chose the same person. |
| Art. 13(2), will priority | `document_priority`: a provision in the will controls over an as-yet-unformed beneficiary choice. |
| Art. 13(2), unanimous result | `unanimous_appointment`: with no contrary will provision, unanimous choice of t yields t. |
| Art. 13(2), conflicting choices | `conflicting_beneficiaries_unresolved`: two beneficiaries choosing different persons leaves Article 13 itself without a unique trustee. |
| Art. 13(2), pending choice | `pending_beneficiary_unresolved`: while one beneficiary has not chosen, the others' agreement cannot alone determine the appointment. |
| Art. 13(2), reform comparison | `fallback_resolves`: a court or competent-authority fallback removes the deadlock; this is not an express rule of Article 13. |
| Art. 31(3), any-one reading | `any_reading_opposed`: with two different decisions, the any-one reading treats both as effective. |
| Art. 31(3), joint reading | `joint_reading_deadlock`: on the same input, the joint reading yields no decision because the choices disagree. |
| Art. 31(3), interpretive divergence | `art31_candidates_not_unique`: a concrete case exists in which the any-one reading accepts `first` while the joint reading does not. |
| Art. 31(3), divergence witness | `readings_disagree`: the two open candidates reach opposite conclusions on the same case. |
| Art. 31(3), reform comparison | `rule_resolves`: an express trust-instrument or tie-break rule removes the deadlock; this is not the current text. |
| Art. 38(1), settlor's death | `settlor_death_blocks`: in a private trust, the settlor's death blocks resignation consent. |
| Art. 38(1), both consents | `both_consents_allow`: consent by both settlor and beneficiary permits resignation. |
| Art. 38(1), refusal | `refusal_blocks`: refusal by either side blocks resignation. |
| Art. 38(1), unknown consent | `unknown_consent_undetermined`: where the settlor's consent is unverified and the beneficiary has not refused, resignation cannot be confirmed. |
| Art. 38(2), continuing duties | `duties_continue_unless_allowed`: unless resignation is allowed, the status is blocked or undetermined; resignation cannot be confirmed effective. |
| Art. 52, trust continuity | `trust_continues_after_listed_event`: any one of the seven listed events does not terminate the trust absent a contrary provision; `trust_continues_on_settlor_death` gives the settlor-death branch; `trust_continuity_contrary_provision` proves that a contrary provision removes this article's protection. |
| Arts. 38 and 40, replacement precondition | `no_successor_by_blocked_resignation`: blocked resignation cannot itself trigger Article 40 replacement. |
| Art. 40(1), order | `successor_document`, `successor_settlor`, `successor_beneficiary`, `successor_guardian`: trust instrument, settlor, beneficiary in order; guardian acts only where the beneficiary lacks or has limited civil capacity. |
| Art. 40(1), no route and capacity boundary | `successor_full_capacity_no_guardian`: a beneficiary with full civil capacity who does not complete appointment cannot fall back to the guardian; `successor_incapacitated_no_guardian`: an incapacitated beneficiary without a guardian who can act yields no new trustee; `successor_none`: no route produces a new trustee. |
| Art. 49(1), scope of rights | `art49_not_resignation_consent`: Article 49 does not include Article 38 resignation consent within its court-ruling route. |
| Art. 38(1), reform comparison | `approval_resolves_death`: beneficiary consent plus court or competent-authority approval removes the missing-settlor-consent gap; this is not express current law. |

## 4. Matters reserved for legal review

This topic corresponds to existing candidates:

- `b4a5cd1b9be5`: Article 13 deadlock in a multi-beneficiary testamentary appointment;
- `56cef480b7a9`: Article 31 ranking/decision-maker gap in a co-trustee deadlock;
- `ce2e28a1bd49`: Articles 38, 40, 49 and 52 gap after the settlor's death.

All three remain “machine-screened, awaiting human legal review” in the unified defect ledger. The module proves appointment indeterminacy, co-trustee decision deadlock, and blocked resignation at the model level. It does not classify them as `legislativeDefect`. The two Article 31 readings are open candidates, not authoritative interpretations. The fallback and approval rules are expressly marked as reform or interpretive comparisons. Final classification belongs to the civil-and-commercial review entry and legal researchers.

Review entry: [Civil and Commercial Law review #443](https://github.com/lean-cn-law/lean-cn-law/issues/443).
