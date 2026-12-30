# Transporting others across the national border illegally: elements, aggravating circumstances, penalty tiers and combined punishment under Criminal Law Art. 321

[中文](../../../topics/criminal/criminal-transport-illegal-border-crossing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TransportIllegalBorderCrossingCrime.lean) · [Mapping](../../mapping/criminal/criminal-transport-illegal-border-crossing.md)

Article 321 of the Criminal Law provides: whoever transports others across the national border illegally is punished with fixed-term imprisonment of not more than five years, criminal detention or public surveillance, and a fine; under any of the following circumstances, with fixed-term imprisonment of not less than five years and not more than ten years, and a fine: (1) repeatedly transporting or transporting a large number of persons; (2) the ships, vehicles or other means of transport used do not have the necessary safety conditions and are sufficient to cause serious consequences; (3) the illegal gains are huge; (4) other especially serious circumstances. Whoever, in the course of transporting others across the national border illegally, causes serious injury or death to the persons transported, or resists inspection by violence or threat, is punished with fixed-term imprisonment of not less than seven years and a fine. Whoever commits the crimes of the preceding two paragraphs and commits crimes such as killing, injury, rape or trafficking against the persons transported, or crimes such as killing or injury against inspectors, is punished in accordance with the rules on combined punishment for several crimes. This topic separates the paragraph 1 elements, the paragraph 1 four aggravating circumstances, the paragraph 1 two penalty tiers and fixed-term bounds, the paragraph 2 aggravated circumstances and fixed-term bounds, and the paragraph 3 combined punishment rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 321 paragraphs 1–3; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “transporting others”, “crossing the national border illegally”, “repeatedly transporting”, “a large number of persons”, “the necessary safety conditions and sufficient to cause serious consequences”, “huge illegal gains”, “other especially serious circumstances”, “serious injury, death”, “violence or threat”, “resisting inspection” and “crimes such as killing, injury, rape or trafficking”; criminal detention, public surveillance and fines; surrender, meritorious service, the specific computation of combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: transporting others ∧ the persons transported cross the national border illegally → elements of the crime established.
- **Paragraph 1 four aggravating circumstances**: repeatedly transporting ∨ transporting a large number of persons ∨ the ships, vehicles or other means of transport used do not have the necessary safety conditions and are sufficient to cause serious consequences ∨ huge illegal gains ∨ other especially serious circumstances (residual) → aggravating circumstances established; item (4) is residual and is not narrowed by this model.
- **Paragraph 1 two penalty tiers**: elements established ∧ aggravating circumstances negated → fixed-term imprisonment of not more than five years, criminal detention or public surveillance, and a fine; elements established ∧ aggravating circumstances → fixed-term imprisonment of not less than five years and not more than ten years, and a fine; the two tiers are mutually exclusive.
- **Paragraph 1 basic tier fixed-term bounds**: 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention, public surveillance and fines are outside this model.
- **Paragraph 1 aggravated tier fixed-term bounds**: 60–120 months (Article 99 “not less than” and “not more than” inclusive).
- **Paragraph 2 aggravating circumstances**: in the course of transporting others across the national border illegally ∧ (causing serious injury ∨ death ∨ resisting inspection by violence or threat) → paragraph 2 aggravating circumstances established.
- **Paragraph 2 fixed-term bounds**: 84–180 months (Article 99 “not less than” inclusive; Article 45 fifteen-year ceiling).
- **Paragraph 3 combined punishment rule**: commits the crimes of the preceding two paragraphs ∧ (crimes such as killing, injury, rape or trafficking against the persons transported ∨ crimes such as killing or injury against inspectors) → punished in accordance with the rules on combined punishment for several crimes; “such crimes” is kept as a residual category.

## Examples and boundaries

- Paragraph 1 requires both transporting another person and that person crossing the border illegally. If either fact is negated, the elements are negated even when the other fact is undetermined. If neither is negated and at least one is undetermined, the result is undetermined.
- Paragraph 1 four aggravating circumstances: any item established → established; all negated → negated; first four negated with item (4) undetermined → undetermined; one item established with item (4) undetermined → established.
- Paragraph 1 tiers: [elements established, aggravating circumstances negated] → basic tier established and aggravated tier negated; [elements established, aggravating circumstances established] → aggravated tier established and basic tier negated; [elements negated, aggravating circumstances established] → both tiers negated; [elements established, aggravating circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; aggravated tier 59 negated / 60 and 120 established / 121 negated.
- Paragraph 2: in transport ∧ (serious injury ∨ death ∨ resisting inspection by violence or threat) with any item established → established; not in transport → negated; in transport with all three negated → negated; in transport with one undetermined and the rest negated → undetermined; in transport with one established and another undetermined → established.
- Paragraph 2 month bounds: 83 negated / 84 and 180 established / 181 negated.
- Paragraph 3: commits the preceding two paragraphs established with any listed crime established → the rule established; commits the preceding two paragraphs negated → negated; all listed crimes negated → negated; commits the preceding two paragraphs established with listed crimes undetermined → undetermined; one crime established with another undetermined → established.

## Questions for legal review

1. **Paragraph 1 “transporting others”, “crossing the national border illegally”, “repeatedly transporting”, “a large number of persons” and “other especially serious circumstances”**: the judicial interpretation standards for the manner, number of times and number of persons.
2. **Paragraph 1 “the ships, vehicles or other means of transport used do not have the necessary safety conditions and are sufficient to cause serious consequences”**: the boundary and concurrence with paragraph 2 “causing serious injury or death to the persons transported”.
3. **Paragraph 2 “in the course of transporting others across the national border illegally”, “serious injury, death” and “resisting inspection by violence or threat”**: the connection with the paragraph 1 aggravating circumstances and the relationship between paragraphs 1 and 2.
4. **Paragraph 3 “such crimes”**: the residual scope of crimes beyond the four listed and the computation of combined punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 321 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TransportIllegalBorderCrossingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier models also prove exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TransportIllegalBorderCrossingCrime.lean --check-downstream --fail-on-survived` tested a stratified sample of 24 valid mutants in the author’s local run. The existing proofs rejected all 24.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第321条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-transport-illegal-border-crossing.json`](../../../../data/semantic_coverage/criminal-transport-illegal-border-crossing.json).
