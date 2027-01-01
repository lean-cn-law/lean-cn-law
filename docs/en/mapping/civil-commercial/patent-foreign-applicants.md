## Patent Law Art. 17: Basis for Patent Applications by Foreign Entities without Residence in China

Article 17 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) provides that where foreigners, foreign enterprises or other foreign organizations without habitual residence or business office in China apply for a patent in China, the application is handled according to an agreement between their home country and China, an international treaty to which both are parties, or the principle of reciprocity, and in accordance with this Law.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`. It does not duplicate existing `Patent*` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 | Where a foreign entity without habitual residence or business office in China applies for a patent in China, the application must be handled according to agreement, treaty or reciprocity ∧ according to this Law; either failed consequence yields negation. | `art17_iff`, `art17_negated_iff`, `art17_edges` |

**Not included.** Determination of foreign persons/enterprises/organizations, habitual residence or business office, agreements, treaties and reciprocity is left to external facts or authoritative interpretation; no application means not triggered.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/patent-foreign-applicants.json`](../../../../data/semantic_coverage/patent-foreign-applicants.json).
