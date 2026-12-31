## Ship Tonnage Tax Law Art. 19: tonnage tax, late payment surcharges and fines calculated in RMB

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 19: tonnage tax, tax late payment surcharges and fines are calculated in RMB.

Module `CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`, namespace `CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 19 (denomination) | Tonnage tax in RMB ∧ late payment surcharge in RMB ∧ fine in RMB → Article 19 satisfied. | `art19_currency_denomination_iff`, `art19_currency_denomination_negated_iff`, `art19_currency_denomination_edges` |

**Outside this module.** The assessment of amounts and denominations — all determined by external norms or facts.

**Scope note.** Article 19 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.CurrencyDenomination.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第019条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-currency.json`](../../../../data/semantic_coverage/tonnage-tax-currency.json).
