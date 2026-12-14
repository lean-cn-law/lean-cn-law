## Taiwan Investment Protection Law Article 4: Nationalization Prohibition and the Expropriation Exception

This note addresses one structural question: the first clause of Article 4 prohibits “nationalization” and “expropriation” together, while the exception after the semicolon mentions only “expropriation”. Two defensible readings arise, and an unstated interpretive choice should not erase the difference.

### Text

> 国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。

### Two readings

1. **Literal reading**: “nationalization” and “expropriation” are parallel prohibitions in the first clause; the second clause opens only “expropriation”. Nationalization is therefore always prohibited, while expropriation is subject to the four conditions.
2. **Functional reading**: nationalization may take the form of acquiring ownership or control of an investment and can be treated as a species of expropriation; the second clause may therefore cover it.

The two readings reach opposite results when all four conditions hold. The Lean theorem `readings_diverge_on_nationalization` proves that divergence without choosing a winner for legal review.

### Four conditions

Expropriation requires all of the following:

- special circumstances;
- the needs of social public interest;
- legal procedure;
- corresponding compensation.

`expropriation_iff` proves that all four must hold. `missing_compensation_blocks` and `missing_procedure_blocks` prove that a definite denial of compensation or procedure blocks the measure. `pending_compensation` proves that unresolved compensation leaves the result undetermined.

### Two open points

- **Requisition**: Article 4 does not mention “requisition”. The module leaves that branch undetermined and does not automatically open it when the four conditions hold. Whether another legal norm governs requisition requires separate review.
- **Compensation standard**: Article 4 says only “corresponding compensation”; it does not expressly state “timely” or “fair and reasonable”. `literal_gate_ignores_timeliness_and_fairness` proves that the literal model is insensitive to those two dimensions. This does not mean the law permits unfair compensation; it means the text of Article 4 alone does not entail those requirements. Whether systematic interpretation absorbs them into “corresponding” remains for legal review.

### Conclusion boundary

This topic does not classify any provision as a `legislativeDefect`. The checkable results are: under the literal model nationalization is absolutely prohibited, expropriation requires all four conditions, and requisition is not covered by the text; the functional and literal readings genuinely diverge on nationalization. The interpretive choice and the compensation standard remain open for legal review.
