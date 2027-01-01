# Bid rigging: the two paragraphs' elements, penalty application and fixed-term bounds under Criminal Law Art. 223

[中文](../../../topics/criminal/criminal-bid-rigging.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/BidRiggingCrime.lean) · [Mapping](../../mapping/criminal/criminal-bid-rigging.md)

Article 223 of the Criminal Law provides: where bidders collude with each other on bid quotations, harming the interests of the tenderer or other bidders, and the circumstances are serious, they are punished with fixed-term imprisonment of not more than three years or criminal detention, and concurrently or solely with a fine. Where a bidder colludes with the tenderer in bidding, harming the lawful interests of the State, the collective or citizens, the bidder is punished according to the preceding paragraph. This topic verifies the elements of both paragraphs, the penalty application and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 223; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “bidder”, “colludes with each other on bid quotations”, “harms the interests of the tenderer or other bidders”, “circumstances serious”, “colludes with the tenderer in bidding” and “harms the lawful interests of the State, the collective or citizens”; criminal detention; the discretion over fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.
- This topic excludes offenses committed by units under Article 231 and the penalties it prescribes for directly responsible managers and other directly responsible personnel.

## Boundaries proved by the model

- **Paragraph 1 elements**: bidder ∧ colludes with each other on bid quotations ∧ harms the interests of the tenderer or other bidders ∧ circumstances serious → established; negated if any requirement fails.
- **Paragraph 2 elements**: bidder ∧ colludes with the tenderer in bidding ∧ harms the lawful interests of the State, the collective or citizens → the situation is established; the text of paragraph 2 does not state “circumstances serious”, and the model does not add that premise.
- **Penalty application**: paragraph 1 elements established ∨ paragraph 2 elements established (strong Kleene disjunction) → punished according to paragraph 1; if both are negated, not applicable.
- **Fixed-term bounds**: the fixed-term part of “fixed-term imprisonment of not more than three years or criminal detention” is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.

## Worked examples and edges

- Paragraph 1: [bidder established, collusion on quotations established, harm established, circumstances serious established] → established; bidder negated → negated; collusion negated → negated; harm to the tenderer or other bidders negated → negated; circumstances serious negated → negated; bidder undetermined with the rest established → undetermined; circumstances serious undetermined with the rest established → undetermined.
- Paragraph 2: [bidder established, collusion with the tenderer established, harm to the lawful interests of the State, the collective or citizens established] → established; bidder negated → negated; collusion with the tenderer negated → negated; harm negated → negated; bidder undetermined with the rest established → undetermined; harm undetermined with the rest established → undetermined.
- Penalty application depends on the findings under both paragraphs. All nine combinations follow.

| Paragraph 1 and paragraph 2 | Para. 2 established | Para. 2 negated | Para. 2 undetermined |
| --- | --- | --- | --- |
| Para. 1 established | Applies | Applies | Applies |
| Para. 1 negated | Applies | Does not apply | Undetermined |
| Para. 1 undetermined | Applies | Undetermined | Undetermined |

- Month bounds: 5 negated / 6 and 36 established / 37 negated.

## Questions for legal review

1. **“Bidder” and “tenderer”**: the scope of subjects (including tendering agencies, bid evaluation committee members, etc.).
2. **“Colludes with each other on bid quotations” and “colludes with the tenderer in bidding”**: forms of collusion (agreeing on the winning bidder, agreeing that some bidders withdraw, etc.) and the basis for determination.
3. **“Harms the interests of the tenderer or other bidders” and “harms the lawful interests of the State, the collective or citizens”**: the standard for finding harm and evidence.
4. **Paragraph 2 does not state “circumstances serious”**: whether paragraph 2 is also subject to “circumstances serious” (systematic interpretation and judicial interpretation basis); the model faithfully follows the statutory text and does not add that premise to paragraph 2.
5. **“Concurrently or solely with a fine” and sentencing**: the discretion over fine amounts, criminal detention and sentencing.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 223 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BidRiggingCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values.
- [CI mutation testing on commit `4b5bde48`](https://github.com/lean-cn-law/lean-cn-law/actions/runs/52705893038/job/163116114456) generated 43 candidates and sampled 6. The proofs caught all 6.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第223条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-bid-rigging.json`](../../../../data/semantic_coverage/criminal-bid-rigging.json).
