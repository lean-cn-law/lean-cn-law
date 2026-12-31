# Conditions, procedure, education and notification: Community Corrections Law Art. 19

[中文](../../../topics/procedural/community-corrections-decision-procedure.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/DecisionProcedure.lean) · [Mapping](../../mapping/procedural/community-corrections-decision-procedure.md)

Article 19 of the Community Corrections Law provides: 社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “conditions and procedures in the Criminal Law, Criminal Procedure Law and other laws”, “rules to be observed during community correction”, “legal consequences of violations” and “report on time”.

## Boundaries proved by the model

- **Article 19 para. 1**: (public surveillance ∨ suspended sentence ∨ parole ∨ temporary execution decision/approval) ∧ follows conditions and procedure → satisfied.
- **Article 19 para. 2**: educates subject ∧ informs rules and consequences of violation ∧ orders timely reporting → satisfied.

## Examples and boundaries

- Para. 1: any of the four decisions established with the procedure requirement → established; all four negated → negated; procedure requirement negated → negated.
- Para. 2: three-way conjunction.

## Questions for legal review

1. **“Conditions and procedures in the Criminal Law, Criminal Procedure Law and other laws”**: interaction with those laws.
2. **“Rules to be observed during community correction”**: scope.
3. **“Legal consequences of violations”**: content of the notification.
4. **“Report on time”**: deadline and method.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 19 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
