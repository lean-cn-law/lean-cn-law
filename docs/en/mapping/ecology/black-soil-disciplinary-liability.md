## Black Soil Protection Law Art. 29: Graded Administrative Discipline for Violations

Article 29 of the PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01) provides that where relevant departments or local governments commit any of the listed acts (withholding/misappropriating funds, failing to promptly investigate destruction, or other failures causing damage), direct responsible supervisors and other directly responsible persons are disciplined: warning, demerit or major demerit for ordinary circumstances; demotion or removal for relatively serious circumstances; dismissal for serious circumstances.

Module `CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`, namespace `CnLaw.Semantics.BlackSoil.DisciplinaryLiability`. It does not duplicate existing `BlackSoil` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29 (ordinary) | Listed conduct ∧ ordinary circumstances → warning, demerit or major demerit; unestablished precondition not triggered. | `art29_ordinary_iff`, `art29_ordinary_negated_iff`, `art29_ordinary_edges` |
| Art. 29 (relatively serious) | Listed conduct ∧ relatively serious circumstances → demotion or removal; unestablished precondition not triggered. | `art29_relatively_serious_iff`, `art29_relatively_serious_negated_iff`, `art29_relatively_serious_edges` |
| Art. 29 (serious) | Listed conduct ∧ serious circumstances → dismissal; unestablished precondition not triggered. | `art29_serious_iff`, `art29_serious_negated_iff`, `art29_serious_edges` |

**Not included.** Specific findings on the three listed acts, severity, discipline tiers and responsible persons are left to external facts or authoritative interpretation; the three tiers are modelled with independent severity facts without additional mutual-exclusion inequalities.

**Usage note.** Uses the strong Kleene conditional norm `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_07_021/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/black-soil-disciplinary-liability.json`](../../../../data/semantic_coverage/black-soil-disciplinary-liability.json).
