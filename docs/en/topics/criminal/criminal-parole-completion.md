# Expiry of the parole period: the legal-consequence requirement under Criminal Law Art. 85

[中文](../../../topics/criminal/criminal-parole-completion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean) · [Mapping](../../mapping/criminal/criminal-parole-completion.md)

Article 85 of the Criminal Law provides: for an offender on parole, community correction shall be implemented according to law during the parole period; if there is no circumstance provided in Article 86 of this Law, upon expiry of the parole period, the original sentence shall be deemed completely executed and shall be publicly announced.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 85.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “parole period expires” and “Article 86 circumstance”; content and implementation of community correction; public announcement procedure; Article 86 parole revocation (separate module).

## Boundaries proved by the model

- **Article 85 (expiry of parole period)**: parole period expires ∧ no Article 86 circumstance → original sentence deemed completely executed.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Article 86 circumstance”**: interaction with the Article 86 module.
2. **Community correction**: content and implementation (not modeled).
3. **“Publicly announced”**: procedure (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 85 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
