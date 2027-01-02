# Adaptive or supplementary provisions for ethnic autonomous areas: the three requirements under Criminal Law Art. 90

[中文](../../../topics/criminal/criminal-ethnic-autonomy-adaptation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean) · [Mapping](../../mapping/criminal/criminal-ethnic-autonomy-adaptation.md)

Article 90 of the Criminal Law provides: where an ethnic autonomous area cannot fully apply the provisions of this Law, the people's congress of the autonomous region or province may, in light of the political, economic and cultural characteristics of the local ethnic groups and the basic principles of this Law, formulate adaptive or supplementary provisions and submit them to the Standing Committee of the National People's Congress for approval before implementation.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 90.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “cannot fully apply this Law”, “people's congress of the autonomous region or province”, “political, economic and cultural characteristics of local ethnic groups”, “adaptive or supplementary provisions” and “approval before implementation”; the approval and implementation procedure.

## Boundaries proved by the model

- **Article 90 (adaptive or supplementary provisions)**: ethnic autonomous area cannot fully apply this Law ∧ people's congress of autonomous region or province formulates adaptive or supplementary provisions ∧ submitted to NPC Standing Committee for approval → provisions implemented.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Cannot fully apply this Law”**: the assessment standard.
2. **“Political, economic and cultural characteristics of local ethnic groups”**: the assessment standard.
3. **“Basic principles of this Law”**: scope.
4. **Approval and implementation procedure**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 90 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
