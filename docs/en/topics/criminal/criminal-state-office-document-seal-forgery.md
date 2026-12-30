# Forging, altering or trading documents, certificates and seals of state organs, etc.: elements and fixed-term bounds under Criminal Law Art. 280

[中文](../../../topics/criminal/criminal-state-office-document-seal-forgery.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/StateOfficeDocumentSealForgeryCrime.lean) · [Mapping](../../mapping/criminal/criminal-state-office-document-seal-forgery.md)

Article 280 of the Criminal Law has three paragraphs: paragraph 1 — forging, altering, trading, stealing, snatching or destroying documents, certificates or seals of state organs: up to three years, criminal detention, public surveillance or deprivation of political rights, and a fine; if the circumstances are serious: three to ten years and a fine. Paragraph 2 — forging the seal of a company, enterprise, institution or people's organization: up to three years, criminal detention, public surveillance or deprivation of political rights, and a fine. Paragraph 3 — forging, altering or trading resident identity cards, passports, social security cards, driver's licences and other certificates lawfully usable to prove identity: up to three years, criminal detention, public surveillance or deprivation of political rights, and a fine; if the circumstances are serious: three to seven years and a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 280; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 280-1 on using fake or stealing others' identity documents); no duplication.
- Not covered: the assessment of “documents, certificates or seals of state organs”, “company, enterprise, institution or people's organization”, “serious circumstances” and “other certificates lawfully usable to prove identity”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance, deprivation of political rights and fines.

## Boundaries proved by the model

- **Article 280 para. 1 (elements)**: forging, altering or trading ∨ stealing or snatching ∨ destroying documents, certificates or seals of state organs → elements established.
- **Article 280 para. 1 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 280 para. 1 fixed-term bounds**: basic tier up to three years is 6–36 months; aggravated tier three to ten years is 36–120 months.
- **Article 280 para. 2 (elements)**: forging the seal of a company ∨ enterprise ∨ institution ∨ people's organization → elements established.
- **Article 280 para. 2 fixed-term bounds**: up to three years is 6–36 months.
- **Article 280 para. 3 (elements)**: forging ∨ altering ∨ trading resident identity cards, passports, social security cards, driver's licences and other certificates lawfully usable to prove identity → elements established.
- **Article 280 para. 3 (two penalty tiers)**: elements established and not serious circumstances → basic tier; elements established and serious circumstances → aggravated tier; the tiers are exclusive.
- **Article 280 para. 3 fixed-term bounds**: basic tier up to three years is 6–36 months; aggravated tier three to seven years is 36–84 months.

## Examples and boundaries

- Para. 1: any one of the three groups established → elements established; all three negated → negated; one undetermined with the other two negated → undetermined; one undetermined with another established → established.
- Para. 2: any one of the four seal categories forged → established; all four negated → negated; one undetermined with the rest negated → undetermined.
- Para. 3: any one of the three acts established → established; all three negated → negated; one undetermined with the other two negated → undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–120 tier, 35 negated, 36 and 120 established, 121 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.
- Exclusivity: when elements are established and serious circumstances are undetermined, both tiers are undetermined and neither tier is entered by default.

## Questions for legal review

1. **“Documents, certificates or seals of state organs”**: scope and assessment.
2. **“Company, enterprise, institution or people's organization”**: types of entities and scope of seals.
3. **“Serious circumstances”**: the assessment standard for paras. 1 and 3.
4. **“Other certificates lawfully usable to prove identity”**: the open-ended scope of certificates in para. 3.
5. **Relationship with Article 280-1**: Article 280-1 (using fake identity documents or stealing others' identity documents) is not modeled here; the boundary between the offences is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 280 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StateOfficeDocumentSealForgeryCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StateOfficeDocumentSealForgeryCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
