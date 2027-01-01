# Informationization, certificate invalidity, military degrees, honorary doctorates, overseas degrees and commencement (Arts. 36, 38, 42–45): Degree Law thematic batch

[中文](../../../topics/administrative/degree-tail-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/Degree/TailProvisions.lean) · [Mapping shard](../../mapping/administrative/degree-tail-provisions.md)

This final thematic batch covers degree information management, invalid certificates for unlawful conferral, military degrees, honorary doctorates, overseas degrees, commencement and repeal of the Degree Regulations; completing 45/45 coverage.

## Source and scope

- PRC Degree Law (`cn_04_079`, adopted 2024-04-26, effective 2025-01-01).
- Does not duplicate existing `Degree.*` modules or the previous two batches; covers 6 articles with 12 models.
- Not included: specific findings on informationization, invalid certificates, military degree management, honorary doctorates and overseas degree recognition.

## Boundary checked by the model

- **Art. 36**: strengthen informationization ∧ improve degree information system ∧ provide information services according to law.
- **Art. 38**: where degree granted or certificate issued unlawfully, education authority declares invalid and handles under Education Law.
- **Art. 42**: military establishes degree committee managing military academies and research institutions under this Law.
- **Art. 43**: honorary doctorate recipients (outstanding/major contributions, disjunctive premise), conferral procedure by doctoral-granting unit after committee and State Council committee approvals, and award/revocation measures formulated by State Council committee.
- **Art. 44**: overseas individual application conditions/procedures; overseas conferral applies this Law; overseas institution conferring in China complies with Chinese laws; recognition strictly per State provisions.
- **Art. 45**: effective 2025-01-01 (exact Ymd); Degree Regulations repealed simultaneously when Law takes effect (conditional norm).

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Conditional norms: any failed precondition is treated as not triggered and holds; precondition met with consequence holds; precondition met without consequence negated; undetermined facts propagate under strong Kleene semantics.
- Art. 45: 2024-12-31 and 2024-04-26 not yet in force; 2025-01-01, 2025-01-02 and 2026-01-01 in force; 2025-13-01 and 2025-02-29 invalid dates undetermined.

## Questions for legal review

1. **Honorary doctorate conditions in Art. 43 para. 1**: authority and criteria for "outstanding" and "major" contributions.
- **Recognition of overseas certificates in Art. 44 para. 4**: alignment with mutual recognition agreements and certification measures.
- **Repeal of Degree Regulations in Art. 45**: effect on degrees granted under the old regulations.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 36, 38, 42–45 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.Degree.TailProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 12 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/TailProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
