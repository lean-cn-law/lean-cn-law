# Spreading venereal diseases: elements and fixed-term bounds under Criminal Law Art. 360

[中文](../../../topics/criminal/criminal-venereal-disease-prostitution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/VenerealDiseaseProstitutionCrime.lean) · [Mapping](../../mapping/criminal/criminal-venereal-disease-prostitution.md)

Article 360 of the Criminal Law provides: knowingly suffering from syphilis, gonorrhoea or other serious venereal diseases and engaging in prostitution or soliciting prostitution — up to five years, criminal detention or public surveillance, and a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 360; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “syphilis, gonorrhoea or other serious venereal diseases”, “knowingly”, “prostitution” and “soliciting prostitution”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and fines.

## Boundaries proved by the model

- **Article 360 (elements)**: knowingly suffers from syphilis, gonorrhoea or other serious venereal diseases ∧ (engages in prostitution ∨ solicits prostitution) → elements established.
- **Article 360 fixed-term bounds**: up to five years = 6–60 months (criminal detention, public surveillance and fines not modeled).

## Examples and boundaries

- Conjunction plus alternative: knowingly ill and either prostitution or soliciting established → established; not knowing → negated; neither prostitution nor soliciting → negated; knowingly ill established with prostitution undetermined and soliciting negated → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Syphilis, gonorrhoea or other serious venereal diseases”**: the scope of serious venereal diseases.
2. **“Knowingly”**: the assessment standard (including constructive knowledge).
3. **“Prostitution” and “soliciting prostitution”**: forms of conduct and the requirement of consideration.
4. **Concurrence with intentional injury (Article 234)**: the characterization where a knowingly ill person infects another — left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 360 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VenerealDiseaseProstitutionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VenerealDiseaseProstitutionCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
