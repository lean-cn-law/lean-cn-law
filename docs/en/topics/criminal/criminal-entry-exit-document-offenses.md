# Providing forged or altered entry-exit documents, selling entry-exit documents: elements and fixed-term bounds under Criminal Law Art. 320

[中文](../../../topics/criminal/criminal-entry-exit-document-offenses.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean) · [Mapping](../../mapping/criminal/criminal-entry-exit-document-offenses.md)

Article 320 of the Criminal Law provides: providing others with forged or altered passports, visas or other entry-exit documents, or selling passports, visas or other entry-exit documents — up to five years and a fine; if the circumstances are serious: five years or more and a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 320; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 319 on fraudulently obtaining exit documents); no duplication.
- Not covered: the assessment of “forged or altered”, “entry-exit documents”, “providing others”, “selling” and “serious circumstances”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 320 (elements)**: provides others with forged or altered passports, visas or other entry-exit documents ∨ sells passports, visas or other entry-exit documents → elements established.
- **Article 320 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 320 fixed-term bounds**: basic tier up to five years = 6–60 months; aggravated tier five years or more, capped at fifteen years by Article 45 = 60–180 months (no criminal detention or public surveillance; fines not modeled).

## Examples and boundaries

- Alternative elements: any one act established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Month bounds: in the 6–60 tier, 5 negated, 6 and 60 established, 61 negated; in the 60–180 tier, 59 negated, 60 and 180 established, 181 negated.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined.

## Questions for legal review

1. **“Providing others”**: the scope of the act (whether lending, transferring, etc. are included).
2. **“Entry-exit documents”**: the scope of documents.
3. **“Serious circumstances”**: the assessment standard.
4. **“Five years or more”**: whether the fifteen-year cap of Article 45 applies as a matter of course, and how it interacts with Articles 50 and 69.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 320 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
