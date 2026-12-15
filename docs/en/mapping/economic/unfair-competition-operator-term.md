---

## Anti-Unfair Competition Law, Article 2: the definition of "business operator" and cross-statute term boundaries (pending legal review)

[PRC Anti-Unfair Competition Law](https://flk.npc.gov.cn/) (revised 27 June 2025, effective 15 October 2025, `cn_05_016`; verified 15 December 2026).
Compared with Article 15(1) of the [PRC Anti-Monopoly Law](https://flk.npc.gov.cn/) (effective 1 August 2022, `cn_05_041`).
Module `CnLaw.Semantics.Economic.UnfairCompetition.OperatorDefinitions`. Linked to [legal review claim #445](https://github.com/lean-cn-law/lean-cn-law/issues/445).

| Provision | Check and result | Public theorems |
| --- | --- | --- |
| Art. 2(3) | A business operator must satisfy both an activity element (production, operation or provision of services, one of three) and a subject element (natural person, legal person or unincorporated organization, one of three). Unknown facts remain undetermined; a definite negation of either element negates the predicate. The parenthetical "goods include services" adds no fourth activity. | `operatorStatus_iff`, `operatorExamples` |
| Art. 2(1) | In production and business activities, the operator must satisfy the listed requirements of voluntariness, equality, fairness, good faith, law and business ethics, and fair market competition. | `principlesStatus_iff` |
| Art. 2(2) | Unfair competition requires operator status plus conduct in production/business, violation of this Law, disturbance of market order and harm to other operators or consumers. A non-operator is excluded outright. | `unfairConductStatus_iff`, `nonOperator_blocks_conduct`, `conductExamples` |
| Art. 2(3) compared with Anti-Monopoly Law Art. 15(1) | Both statutes define "operator" for "this Law". Two candidate readings are stated side by side: strict statutory scope (the definition operates only within its own statute) and systematic equivalence (identical substantive criteria allow cross-statute reference). They diverge only when the case applies the Anti-Monopoly Law, the definitions coincide, the unfair-competition status holds and the anti-monopoly status is not independently established. Both candidates are `unverified` and outside the current rule set. | `crossLaw_disagreement_iff`, `crossLawExamples` |

**Synthetic controls.** Production of goods by a natural person passes; negating all activities or the subject element fails; a missing subject element stays undetermined. In the cross-statute example, where the Anti-Monopoly Law status is not independently established but the definitions coincide, the candidates disagree; once the Anti-Monopoly status is established, they agree.

**Pending legal review.** Whether the parenthetical difference alters the extension of "operator", whether cross-statute reference is permissible, and whether sector-specific operator concepts apply all await legal review. The model does not classify `cfc9ef5d1563` as a legislative defect, interpretive gap or constructive leave, and does not assess specific unfair-competition conduct types. No independent Norm comparison has been performed.
