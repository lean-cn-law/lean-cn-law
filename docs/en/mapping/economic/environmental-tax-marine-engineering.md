## Environmental Protection Tax Law Art. 22: Declaration and Payment Rules for Marine Engineering Discharges

Article 22 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides that where taxpayers engage in marine engineering and discharge taxable air pollutants, water pollutants or solid waste into sea areas under PRC jurisdiction, the specific rules for declaration and payment of environmental protection tax shall be prescribed by the State Council tax administration together with the State Council ecology and environment administration.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22 | Where marine engineering discharging taxable pollutants into PRC jurisdictional sea areas holds, specific rules must be prescribed by the State Council tax administration ∧ together with the State Council ecology and environment administration; an unestablished scenario is treated as not triggered. | `art22_iff`, `art22_negated_iff`, `art22_edges` |

**Not included.** Marine engineering, sea areas under PRC jurisdiction, taxable pollutant scope and specific rules are left to external facts or authoritative interpretation; the prescribing subjects are the State Council tax administration together with the ecology and environment administration, without separate subject-type gating.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxMarineEngineering`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxMarineEngineering.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-marine-engineering.json`](../../../../data/semantic_coverage/environmental-tax-marine-engineering.json).
