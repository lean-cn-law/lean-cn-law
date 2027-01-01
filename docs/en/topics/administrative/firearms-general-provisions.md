# General provisions and official firearms allocation (Arts. 1, 2, 3, 5): Firearms Control Law Chapter 1 batch

[中文](../../../topics/administrative/firearms-general-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean) · [Mapping shard](../../mapping/administrative/firearms-general-provisions.md)

Chapter 1 Arts. 1, 2, 3, 5 of the Firearms Control Law in one chapter batch: legislative purposes, scope, strict control and reporting/protection, and official firearms allocation.

## Source and scope

- PRC Firearms Control Law (`cn_04_030`, amended and effective 2015-04-24).
- Does not duplicate existing `FirearmsControl.*` modules; covers 4 articles with 8 models.
- Not included: Arts. 16–18, 21, 22, 24, 39–42, 45–50 left for later batches.

## Boundary checked by the model

- **Art. 1**: strengthen firearms control, maintain social public security order, safeguard public safety.
- **Art. 2**: firearms management within PRC territory applies this Law; PLA/armed police/militia firearms apply separate provisions where provided.
- **Art. 3**: strict control and prohibition on unlawful holding/manufacture/trade/transport/lease/lending; severe punishment, duty to report, protect informants and reward meritorious persons.
- **Art. 5**: listed law enforcement/judicial personnel and dedicated guards/escorts of important units may be equipped with official firearms where necessary (conditional norms); specific measures formulated by State Council public security dept with relevant organs under strict control principle and approved by State Council.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 5 paras. 1–2 conditional norms: any failed precondition is treated as not triggered and holds; precondition met with allocation permitted holds; precondition met with permission denied negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Re-education through labour organs" in Art. 5 para. 1**: succession of subjects after the 2013 abolition of re-education through labour.
2. **"Necessary" in Art. 5 paras. 1–2**: authority and criteria.
3. **"Principle of strict control" in Art. 5 para. 3**: formulation and approval procedure for specific measures.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 1, 2, 3, 5 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All eight models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
