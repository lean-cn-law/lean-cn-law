## Ship Tonnage Tax Law Art. 20: supplementary application for tonnage tax collection

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 20: for the collection of tonnage tax, matters not provided for in this Law are governed by the provisions of laws and administrative regulations on tax collection and administration.

Module `CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`, namespace `CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 20 (fallback) | Tonnage tax collection ∧ this Law has no provision ∧ tax collection laws and administrative regulations apply → Article 20 satisfied. | `art20_tax_collection_fallback_iff`, `art20_tax_collection_fallback_negated_iff`, `art20_tax_collection_fallback_edges` |

**Outside this module.** The assessment of collection matters, absence of provision and supplementary application — all determined by external norms or facts.

**Scope note.** Article 20 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.TaxCollectionFallback.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第020条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-collection-fallback.json`](../../../../data/semantic_coverage/tonnage-tax-collection-fallback.json).
