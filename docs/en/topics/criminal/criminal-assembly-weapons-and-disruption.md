# Assembly order: elements and fixed-term bounds under Criminal Law Arts. 297 and 298

[中文](../../../topics/criminal/criminal-assembly-weapons-and-disruption.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyWeaponsAndDisruptionCrime.lean) · [Mapping](../../mapping/criminal/criminal-assembly-weapons-and-disruption.md)

Article 297 of the Criminal Law provides: violating legal provisions by carrying weapons, controlled knives or explosives to participate in an assembly, procession or demonstration — up to three years or criminal detention, and/or public surveillance or deprivation of political rights. Article 298 provides: disrupting, storming or otherwise interfering with a lawfully held assembly, procession or demonstration, thereby causing public disorder — up to five years or criminal detention, and/or public surveillance or deprivation of political rights.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 297 and 298; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violating legal provisions”, “weapons”, “controlled knives”, “explosives”, “participates in an assembly, procession or demonstration”, “disrupts”, “storms”, “otherwise interferes with”, “lawfully held” and “causes public disorder”; the application of public surveillance, criminal detention and deprivation of political rights; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 297 (illegally carrying weapons, controlled knives or explosives to an assembly, procession or demonstration)**: violates legal provisions ∧ (carries weapons ∨ carries controlled knives ∨ carries explosives) ∧ participates in an assembly, procession or demonstration → elements established; fixed-term 6–36 months.
- **Article 298 (disrupting an assembly, procession or demonstration)**: (disrupts ∨ storms ∨ otherwise interferes with) ∧ lawfully held assembly, procession or demonstration ∧ causes public disorder → elements established; fixed-term 6–60 months.

## Examples and boundaries

- Under Article 297, assume both a violation of law and participation in an assembly, procession or demonstration are established. Carrying any one listed item suffices even if one or both other items remain undetermined. One undetermined item and two negated items give an undetermined result. The elements are negated if all three items are ruled out or if either the violation or participation is negated.
- Under Article 298, assume the event was lawfully held and public disorder resulted. Any one established act suffices even if one or both other acts remain undetermined. One undetermined act and two negated acts give an undetermined result. The elements are negated if all three acts are ruled out, the event was not lawfully held, or no public disorder resulted.
- Month bounds: Article 297 5 negated, 6 and 36 established, 37 negated; Article 298 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Violating legal provisions”**: the scope of “violating legal provisions” in Article 297 (e.g. permit and safety rules for assemblies, processions and demonstrations) and its connection with carrying the items.
2. **Item scope**: the assessment standard and appraisal criteria for “weapons”, “controlled knives” and “explosives”.
3. **Acts and consequences**: the forms of “disrupting”, “storming” and “otherwise interfering with”, and the assessment and causation of “causing public disorder”.
4. **Concurrence**: the interface with the crime of illegally carrying firearms, ammunition, controlled knives or dangerous articles endangering public safety (Article 130), the crime of holding an unlawful assembly, procession or demonstration (Article 296) and other adjacent offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 297 and 298 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyWeaponsAndDisruptionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyWeaponsAndDisruptionCrime.lean --check-downstream` ran 24 candidate mutations, all valid and all detected, 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
