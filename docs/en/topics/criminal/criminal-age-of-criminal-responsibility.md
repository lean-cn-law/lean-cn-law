# Age of criminal responsibility: the five paragraphs of Criminal Law Art. 17

[中文](../../../topics/criminal/criminal-age-of-criminal-responsibility.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AgeOfCriminalResponsibilityCrime.lean) · [Mapping](../../mapping/criminal/criminal-age-of-criminal-responsibility.md)

Article 17 of the Criminal Law provides: a person who has reached sixteen commits a crime shall bear criminal responsibility. A person who has reached fourteen but not sixteen and commits intentional homicide, intentional injury causing serious injury or death, rape, robbery, drug trafficking, arson, explosion or releasing dangerous substances shall bear criminal responsibility. A person who has reached twelve but not fourteen and commits intentional homicide or intentional injury causing death or serious injury by especially cruel means causing severe disability, in heinous circumstances and upon approval for prosecution by the Supreme People's Procuratorate, shall bear criminal responsibility. Persons under eighteen who are held criminally liable under the preceding paragraphs shall be given lighter or mitigated punishment. A person who is not criminally punished because of being under sixteen shall be ordered to be disciplined by parents or other guardians; when necessary, specialized correctional education shall be conducted according to law.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 17.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “the eight listed crimes”, “especially cruel means”, “severe disability”, “heinous circumstances”, “SPP approval for prosecution”, “parents or other guardians” and “when necessary”.

## Boundaries proved by the model

- **Para. 1 (aged 16 or over)**: commits crime ∧ age ≥ 16 → shall bear criminal responsibility.
- **Para. 2 (aged 14 to under 16)**: commits one of eight listed crimes ∧ 14 ≤ age < 16 → shall bear criminal responsibility.
- **Para. 3 (aged 12 to under 14)**: commits intentional homicide or injury ∧ causes death or severe disability by especially cruel means ∧ heinous circumstances ∧ SPP approval ∧ 12 ≤ age < 14 → shall bear criminal responsibility.
- **Para. 4 (under 18)**: held liable under paras. 1–3 ∧ age < 18 → shall be given lighter or mitigated punishment.
- **Para. 5 (discipline order / specialized correctional education)**: not criminally punished ∧ age < 16 → discipline order; ∧ when necessary → specialized correctional education.

## Examples and boundaries

- Age boundaries: 15/16/17; 13/14/15/16; 11/12/13/14; 17/18; 15/16.

## Questions for legal review

1. **Scope of the eight crimes**: whether theft, fraud etc. are included (per judicial interpretations).
2. **“Especially cruel means”, “severe disability”, “heinous circumstances”**: assessment standards.
3. **“Approval for prosecution by the Supreme People's Procuratorate”**: procedure.
4. **Choice of “lighter or mitigated” under para. 4**: discretionary standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
