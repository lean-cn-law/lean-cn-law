# Commencement date: Notary Law Art. 47

[中文](../../../topics/administrative/notarization-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/NotarizationCommencement.lean) · [Mapping](../../mapping/administrative/notarization-commencement.md)

Article 47 of the Notary Law provides: 本法自2006年3月1日起施行。

## Sources and scope

- The Notary Law of the PRC (`cn_04_047`, amended 2017-09-01, effective 2018-01-01).
- Distinct from the existing `LawyersAndNotarization` / `Notarization` modules; no duplication.
- Not covered: specific assessment of effect of the commencement date.

## Boundaries proved by the model

- **Article 47**: this Law takes effect on March 1, 2006.

## Examples and boundaries

- Single element: established / negated / undetermined.

## Questions for legal review

1. **Transitional coordination**: coordination with other laws and norms.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 47 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationCommencement.lean --check-downstream` generated 2 candidates (2 valid, 0 invalid), killed 2/2 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
