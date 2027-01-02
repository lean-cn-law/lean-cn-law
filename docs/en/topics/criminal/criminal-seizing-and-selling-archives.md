# Seizing or stealing state-owned archives and unauthorized sale or transfer of state-owned archives: elements, fixed-term bounds and heavier-punishment rule under Criminal Law Art. 329

[中文](../../../topics/criminal/criminal-seizing-and-selling-archives.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SeizingAndSellingArchivesCrimes.lean) · [Mapping](../../mapping/criminal/criminal-seizing-and-selling-archives.md)

Article 329 of the Criminal Law provides: whoever seizes or steals archives owned by the state is punished with fixed-term imprisonment of not more than five years or criminal detention. Whoever, in violation of the Archives Law, sells or transfers archives owned by the state without authorization, where the circumstances are serious, is punished with fixed-term imprisonment of not more than three years or criminal detention. Whoever commits the acts of the preceding two paragraphs and also constitutes another crime provided for in this Law is convicted and punished in accordance with the provisions on the heavier punishment. This topic separates the paragraph 1 elements and fixed-term bounds, the paragraph 2 elements and fixed-term bounds, and the paragraph 3 heavier-punishment rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 329 paragraphs 1–3; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “archives owned by the state”, “seizing”, “stealing”, “violating the Archives Law”, “selling without authorization”, “transferring without authorization”, “serious circumstances”, “another crime provided for in this Law” and “heavier punishment”; criminal detention, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: seizing archives owned by the state ∨ stealing archives owned by the state → elements of the crime of seizing or stealing state-owned archives established.
- **Paragraph 1 fixed-term bounds**: not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Paragraph 2 elements**: violating the Archives Law ∧ (selling archives owned by the state without authorization ∨ transferring archives owned by the state without authorization) ∧ serious circumstances → elements of the crime of unauthorized sale or transfer of state-owned archives established.
- **Paragraph 2 fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Paragraph 3 heavier-punishment rule**: (commits the paragraph 1 act ∨ commits the paragraph 2 act) ∧ also constitutes another crime provided for in this Law → convicted and punished in accordance with the provisions on the heavier punishment.

## Worked examples and edges

- Paragraph 1 elements: seizing established or stealing established → established; both negated → negated; one undetermined while the other is negated → undetermined; one undetermined while the other is established → established.
- Paragraph 1 month bounds: 5 negated / 6 and 60 established / 61 negated.
- Paragraph 2 elements: violation established, either transfer act established and serious circumstances → established; both transfer acts negated → negated; violation negated → negated; serious circumstances negated → negated; violation undetermined while the rest are established → undetermined.
- Paragraph 2 month bounds: 5 negated / 6 and 36 established / 37 negated.
- Paragraph 3: either preceding act established and another crime provided for in this Law constituted → rule established; both preceding acts negated → negated; no other crime under this Law constituted → negated; both preceding acts undetermined while the other crime is constituted → undetermined; the other crime undetermined while a preceding act is established → undetermined.

## Questions for legal review

1. **Paragraph 1 “archives owned by the state”, “seizing” and “stealing”**: the scope of archives (Archives Law) and the distinction between seizing and stealing.
2. **Paragraph 2 “violating the Archives Law”**: the specific provisions of the Archives Law violated and the assessment of “selling without authorization” and “transferring without authorization”.
3. **Paragraph 2 “serious circumstances”**: the specific judicial-interpretation standards.
4. **Paragraph 3 “another crime provided for in this Law” and “heavier punishment”**: the method of comparing punishments in concurrence and the scope of the heavier-punishment rule.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 329 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeizingAndSellingArchivesCrimes`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeizingAndSellingArchivesCrimes.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24, 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第329条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-seizing-and-selling-archives.json`](../../../../data/semantic_coverage/criminal-seizing-and-selling-archives.json).
