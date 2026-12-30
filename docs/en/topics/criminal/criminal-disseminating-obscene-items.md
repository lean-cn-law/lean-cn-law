# Disseminating obscene items and organizing the playback of obscene audiovisual materials: elements, two penalty tiers and aggravated punishment rules under Criminal Law Art. 364

[中文](../../../topics/criminal/criminal-disseminating-obscene-items.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisseminatingObsceneItemsCrimes.lean) · [Mapping](../../mapping/criminal/criminal-disseminating-obscene-items.md)

Article 364 of the Criminal Law provides: whoever disseminates obscene books, films, audio-visual materials, pictures or other obscene items, where the circumstances are serious, is punished with fixed-term imprisonment of not more than two years, criminal detention or public surveillance. Whoever organizes the playback of obscene films, videotapes or other audio-visual materials is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine. Whoever produces or copies obscene films, videotapes or other audio-visual materials and organizes their playback is punished more severely in accordance with paragraph 2. Whoever disseminates obscene items to a minor under 18 years of age is punished more severely. This topic separates the paragraph 1 elements and fixed-term bounds of disseminating obscene items, the paragraph 2 elements, two penalty tiers and fixed-term bounds of organizing the playback of obscene audiovisual materials, the paragraph 3 production-and-playback aggravation rule, and the paragraph 4 dissemination-to-minors aggravation rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 364 paragraphs 1–4; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication; Article 366 (unit crimes) and Article 367 (definition of obscene items) are outside this topic.
- Not covered: the assessment of “disseminating”, “obscene items”, “serious circumstances”, “organizing the playback”, “obscene films, videotapes or other audio-visual materials”, “producing, copying” and “minor under 18 years of age”; criminal detention, public surveillance and fines; the specific measure of more severe punishment; surrender, meritorious service; and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: disseminating obscene books, films, audio-visual materials, pictures or other obscene items ∧ serious circumstances → elements of disseminating obscene items established.
- **Paragraph 1 fixed-term bounds**: not more than two years is 6–24 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and public surveillance are outside this model; paragraph 1 imposes no fine.
- **Paragraph 2 elements**: organizing the playback of obscene films, videotapes or other audio-visual materials → elements of organizing the playback of obscene audiovisual materials established.
- **Paragraph 2 two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine; elements established ∧ serious circumstances → fixed-term imprisonment of not less than three years and not more than ten years, and a fine; the two tiers are mutually exclusive.
- **Paragraph 2 basic tier fixed-term bounds**: 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive).
- **Paragraph 2 serious circumstances tier fixed-term bounds**: 36–120 months (Article 99 “not less than” and “not more than” inclusive).
- **Paragraph 3 aggravation rule**: producing or copying obscene films, videotapes or other audio-visual materials ∧ organizing their playback → punished more severely in accordance with paragraph 2.
- **Paragraph 4 aggravation rule**: disseminating obscene items to a minor under 18 years of age → punished more severely.

## Examples and boundaries

- Under paragraph 1, the elements are established when both dissemination and serious circumstances are established. A negated fact makes the result negated even if the other fact is undetermined. If neither fact is negated and at least one is undetermined, the result is undetermined.
- Paragraph 1 month bounds: 5 negated / 6 and 24 established / 25 negated.
- Paragraph 2 elements: organizing playback established → established; negated → negated; undetermined → undetermined.
- Paragraph 2 tiers: [elements established, serious circumstances negated] → basic tier established and serious tier negated; [elements established, serious circumstances established] → serious tier established and basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Paragraph 2 month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious tier 35 negated / 36 and 120 established / 121 negated.
- Paragraph 3: producing or copying established and organizing playback established → the rule established; either negated → negated; one established with the other undetermined → undetermined; producing or copying negated with organizing playback undetermined → negated.
- Paragraph 4: dissemination to a minor under 18 years of age established → the rule established; negated → negated; undetermined → undetermined.

## Questions for legal review

1. **Paragraph 1 “disseminating”, “obscene books, films, audio-visual materials, pictures or other obscene items” and “serious circumstances”**: the distinction of dissemination methods, the assessment of obscene items and judicial interpretation standards for serious circumstances, and the boundary with the profit-oriented crimes in Article 363.
2. **Paragraph 2 “organizing the playback”, “obscene films, videotapes or other audio-visual materials” and “serious circumstances”**: the assessment of organizing the playback and judicial interpretation standards for serious circumstances.
3. **Paragraph 3 “producing or copying obscene films, videotapes or other audio-visual materials and organizing their playback is punished more severely in accordance with paragraph 2”**: whether both acts must be present and the baseline and measure of “in accordance with paragraph 2”.
4. **Paragraph 4 “disseminating obscene items to a minor under 18 years of age is punished more severely”**: whether “disseminating” here includes organizing the playback under paragraph 2, the assessment of “minor under 18 years of age”, and the measure of more severe punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 364 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisseminatingObsceneItemsCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier models also prove exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisseminatingObsceneItemsCrimes.lean --check-downstream` tested a stratified sample of 24 valid mutants. The existing proofs rejected all 24.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第364条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-disseminating-obscene-items.json`](../../../../data/semantic_coverage/criminal-disseminating-obscene-items.json).
