## Assembly Law Art. 28: Penalties for Public Order Violations and Failure to Apply or Comply with Permission

Article 28 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides in two paragraphs for penalties for public order violations, and for police warning or detention of up to 15 days for failure to apply, refusal of permission, or failure to comply with the permitted terms while ignoring a stop order.

Module `CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`, namespace `CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28(1) (public order violation penalty) | Holds assembly, procession or demonstration ∧ commits public order violation ∧ punished per the Public Security Administration Penalties Law → paragraph 1 holds. | `art28_public_order_penalty_iff`, `art28_public_order_penalty_negated_iff`, `art28_public_order_penalty_edges` |
| Art. 28(2) (failure to apply or comply) | Holds activity ∧ (no application or permission denied ∨ deviates from permitted purpose, manner, slogans, times, places or route and ignores stop) ∧ `detentionDays ≤ 15` ∧ police warn or detain responsible persons → paragraph 2 holds. | `art28_permit_penalty_iff`, `art28_permit_penalty_negated_iff`, `art28_permit_penalty_edges` |

**Not included.** Specific findings on public order violations, the two circumstances, responsible persons and warning or detention are left to external facts or authoritative interpretation; "up to 15 days" uses exact integer `Nat` days with 15/16-day boundary checks; "may impose" is discretionary and marked by input facts.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module; quotation complete with list items); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/PublicOrderAndPermitPenalties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/assembly-public-order-permit-penalties.json`](../../../../data/semantic_coverage/assembly-public-order-permit-penalties.json).
