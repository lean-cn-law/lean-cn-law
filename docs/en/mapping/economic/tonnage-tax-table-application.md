## Ship Tonnage Tax Law Art. 2: tonnage tax items and rates applied per attached table

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 2: tonnage tax items and rates are implemented in accordance with the attached Ship Tonnage Tax Item and Rate Table.

Module `CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`, namespace `CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (tax table) | Tonnage tax items ∧ rates ∧ applied per attached table → Article 2 satisfied. | `art2_tax_table_application_iff`, `art2_tax_table_application_negated_iff`, `art2_tax_table_application_edges` |

**Outside this module.** The assessment of the table's content and application — all determined by external norms or facts.

**Scope note.** Article 2 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxTableApplication.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-table-application.json`](../../../../data/semantic_coverage/tonnage-tax-table-application.json).
