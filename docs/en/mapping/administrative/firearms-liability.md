## Firearms Control Law Arts. 39, 40, 41, 42, 45: Criminal and Detention Liability (Thematic Batch)

This batch covers Art. 39 unlicensed manufacture/trade/transport and unit crime (2 paragraphs), Art. 40 designated manufacturers'/sellers' three listed violations, Art. 41 illegal possession/concealment and illegal transport/carrying into or out of China, Art. 42 unsafe firearm transport criminal liability and detention of not more than 15 days where no crime is constituted, and Art. 45 public security staff's four listed violations with criminal and administrative liability.

Module `CnLaw.Semantics.Administrative.FirearmsControl.Liability`, same namespace. It does not duplicate existing `FirearmsControl.*` modules or the first two batches.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 39(1) | Manufacture, trade or transport firearms without permission → criminal liability under the Criminal Law; absence of the act means not triggered. | `art39_paragraph1_iff`, `art39_paragraph1_negated_iff`, `art39_paragraph1_edges` |
| Art. 39(2) | Unit commits the preceding paragraph's act → fine on the unit ∧ criminal liability of directly responsible managers/personnel under the Criminal Law. | `art39_paragraph2_iff`, `art39_paragraph2_negated_iff`, `art39_paragraph2_edges` |
| Art. 40 | Designated manufacturer/seller commits one of three listed acts → fine on the unit ∧ criminal liability of directly responsible managers/personnel; ordering suspension or revoking licences by the public security organ is an authorized measure. | `art40_iff`, `art40_negated_iff`, `art40_edges` |
| Art. 41 | Illegally holds/possesses firearms ∨ illegally transports/carries firearms into or out of China → criminal liability under the Criminal Law. | `art41_iff`, `art41_negated_iff`, `art41_edges` |
| Art. 42 (criminal) | Violates firearm transport safety rules ∧ serious circumstances → criminal liability under the Criminal Law. | `art42_criminal_iff`, `art42_criminal_negated_iff`, `art42_criminal_edges` |
| Art. 42 (detention) | Violates firearm transport safety rules ∧ does not constitute a crime → public security organ detains directly responsible persons for not more than 15 days; exact Nat days ≤ 15 (boundaries 14/15/16). | `art42_detention_iff`, `art42_detention_negated_iff`, `art42_detention_edges` |
| Art. 45 (criminal) | Public security staff commit one of four listed acts → criminal liability under the law. | `art45_criminal_iff`, `art45_criminal_negated_iff`, `art45_criminal_edges` |
| Art. 45 (administrative) | Public security staff commit one of four listed acts ∧ no crime is constituted → administrative sanction under the law. | `art45_administrative_iff`, `art45_administrative_negated_iff`, `art45_administrative_edges` |

**Not included in this batch.** Arts. 43–44 and 46–50 left for later batches; specific findings on crime elements, serious circumstances, unit crime and administrative sanctions are left to external facts or authoritative interpretation. The authorization in Art. 40 to order suspension or revoke licences is recorded as an authorized measure without imposing a mandatory consequence.

**Usage note.** All eight models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FirearmsControl.Liability`; `python scripts/check_semantics_conformance.py --base origin/main`; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/Liability.lean --check-downstream`. Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_030/articles/第039、040、041、042、045条.md`; national coverage registration is in [`data/semantic_coverage/firearms-liability.json`](../../../../data/semantic_coverage/firearms-liability.json).
