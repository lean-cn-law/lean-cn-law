## Assembly Law Art. 30: Penalties for Disrupting, Attacking or Destroying Lawfully Held Activities

Article 30 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) provides that police may impose a warning or detention of up to 15 days for disrupting, attacking or otherwise destroying a lawfully held assembly, procession or demonstration, and criminal liability under the Criminal Law where the circumstances are serious and a crime is constituted.

Module `CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`, namespace `CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 administrative liability | Lawfully held assembly, procession or demonstration ∧ disrupts, attacks or otherwise destroys ∧ `detentionDays ≤ 15` ∧ police impose warning or detention → administrative liability holds. | `art30_disruption_administrative_penalty_iff`, `art30_disruption_administrative_penalty_negated_iff`, `art30_disruption_administrative_penalty_edges` |
| Art. 30 criminal liability | Lawfully held ∧ disrupts, attacks or otherwise destroys ∧ serious circumstances constituting crime ∧ criminal liability pursued under Criminal Law → criminal liability holds. | `art30_disruption_criminal_liability_iff`, `art30_disruption_criminal_liability_negated_iff`, `art30_disruption_criminal_liability_edges` |

**Not included.** Specific findings on lawful holding, disruption, serious circumstances constituting crime and criminal liability are left to external facts or authoritative interpretation; "up to 15 days" uses exact integer `Nat` days with 15/16-day boundary checks; "may impose" is discretionary and marked by input facts.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 30. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.DisruptionPenalties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/DisruptionPenalties.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/assembly-disruption-penalties.json`](../../../../data/semantic_coverage/assembly-disruption-penalties.json).
