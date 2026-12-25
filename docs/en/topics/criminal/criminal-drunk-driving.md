# Dangerous driving: four situations and owner or manager liability under Criminal Law Art. 133-1

[中文](../../../topics/criminal/criminal-drunk-driving.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DrunkDrivingCrime.lean) · [Mapping](../../mapping/criminal/criminal-drunk-driving.md)

Article 133-1 of the Criminal Law (dangerous driving): driving a motor vehicle on a road where (i) chasing and racing under serious circumstances, (ii) drunk driving, (iii) severe overloading or speeding in school bus or passenger transport, or (iv) transporting hazardous chemicals in violation of safety rules endangering public safety — criminal detention plus fine. The owner or manager of the motor vehicle directly responsible for item 3 or 4 is punished under the preceding paragraph. Where the act also constitutes another crime, the heavier punishment applies.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 133-1.
- Distinct from the other articles in the same chapter (Arts. 116–126, 129–132); no duplication.
- Not covered: the penalty is criminal detention plus fine only, with no fixed-term imprisonment tier (no month-bound model); detention length, fine amounts, the heavier-punishment rule in paragraph 3, concurrence with the traffic accident offence (Art. 133) and other offences, the assessment of “road”, “motor vehicle”, “drunk” and other elements, surrender, meritorious service and sentencing discretion.

## Boundaries proved by the model

- **Article 133-1(1) (elements, four alternative situations)**: driving a motor vehicle on a road ∧ (chasing and racing under serious circumstances ∨ drunk driving ∨ severe overloading or speeding in school bus or passenger transport ∨ transporting hazardous chemicals endangering public safety) → established.
- **Article 133-1(2) (owner or manager liability)**: owner or manager of the motor vehicle ∧ directly responsible for the act in item 3 or 4 of paragraph 1 → punished under paragraph 1.

## Examples and boundaries

- Driving on a road + drunk driving → elements established; driving on a road + all four failing → negated; not driving on a road while drunk → negated; one situation undetermined with the rest negated → undetermined.
- Owner/manager + directly responsible for item 3 or 4 → paragraph 2 applies; items 1 and 2 do not trigger paragraph 2.
- The subject element of paragraph 2 negated → paragraph 2 negated.

## Questions for legal review

1. **“Road” and “motor vehicle”**: the scope of road (whether campuses, residential compounds, parking lots are included); the scope of motor vehicle (electric bicycles, etc.).
2. **The four situations**: the standard for “chasing and racing under serious circumstances”; the meaning of “drunk” (blood alcohol threshold); the thresholds for “severe overloading” and “severe speeding”; the meaning of “hazardous chemicals” and “endangering public safety”.
3. **Paragraph 2 and paragraph 3**: the “direct responsibility” of owners/managers; the heavier-punishment rule when concurring with the traffic accident offence.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 133-1 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DrunkDrivingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DrunkDrivingCrime.lean --check-downstream` generated 24 candidates (22 valid, 2 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第133条之一.md`; national coverage entries are in [`data/semantic_coverage/criminal-drunk-driving.json`](../../../../data/semantic_coverage/criminal-drunk-driving.json).
