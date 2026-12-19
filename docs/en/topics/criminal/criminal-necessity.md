# Necessity and excessive necessity: boundaries of Criminal Law Art. 21

[中文](../../../topics/criminal/criminal-necessity.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean) · [Mapping](../../mapping/criminal/criminal-necessity.md)

Necessity and self-defence are separated by one line: self-defence responds to an ongoing unlawful infringement, while necessity responds to an ongoing danger, requires that the act be “unavoidable”, and is bounded by necessity; a person with specific duties in office or business cannot invoke paragraph 1 to avoid danger to themselves. This topic models Article 21 paragraph by paragraph: justification, excess, sentencing range and the special-duty exclusion.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 21.
- Not covered: the source of danger and whether it is ongoing, proportionality of interests, concrete standards for “unavoidable” and “necessary limit”, occupational scope of specific-duty persons, whether the damaged interest must belong to a third party, overlap with Article 20 self-defence, and individual sentencing.

## Boundaries proved by the model

- **Justified necessity (Article 21(1)–(3))**: protecting state, public, own or another's personal, property or other rights; ongoing danger; unavoidable; causing damage; not simultaneously exceeding the necessary limit and causing undue damage (either element clearly negated excludes excess; if one is undetermined and the other holds, both results remain pending); and not a special-duty person avoiding danger to themselves. All satisfied → no criminal liability.
- **Excessive necessity (Article 21(2))**: with the basic necessity elements, exceeding the necessary limit and causing undue damage → criminal liability is required.
- **Sentencing range (Article 21(2))**: choose between mitigated punishment and exemption; paragraph 2 does not list lighter punishment.
- **Mutual exclusion**: on the same facts, justified necessity (no liability) and excessive necessity (liability) cannot both hold.
- **Special-duty persons (Article 21(3))**: a person with specific duties in office or business may not rely on paragraph 1's rule on avoiding danger to themselves when avoiding danger to themselves; both elements must hold.

## Examples and boundaries

- Avoiding an ongoing danger when unavoidable and causing damage without exceeding the necessary limit: no criminal liability.
- Exceeding the necessary limit without causing undue damage: still outside paragraph 2; justified necessity holds when other elements are present.
- Exceeding the necessary limit and causing undue damage: criminal liability is required, with a choice between mitigated punishment and exemption; paragraph 2 does not authorize lighter punishment.
- A special-duty person found to be avoiding danger to themselves only (avoiding danger to themselves clearly negated) is not covered by paragraph 1's rule on avoiding danger to themselves; mixed purposes of protecting both oneself and others remain for external determination and are not decided directly by the model.
- On the same facts, justified necessity and excessive necessity are mutually exclusive.

## Questions for legal review

1. **Relationship between “exceeding the necessary limit” and “causing undue damage”**: are they cumulative elements or two sides of one proportionality judgment? The model treats them as independent elements and leaves this for review.
2. **Scope of special-duty persons and the boundary of danger to oneself**: which occupations fall under “specific duties in office or business”, and how should cases protecting both oneself and others be distinguished?
3. **“Unavoidable” and the necessary limit**: the concrete standards for the source of danger, ongoing danger, unavoidability and proportionality, and the boundary/overlap with self-defence.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 21 on given facts; danger, unavoidability, necessity, undue damage, special-duty status and sentencing are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.Necessity` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean --check-downstream` kills 14/14 exhaustive mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-necessity.json`](../../../../data/semantic_coverage/criminal-necessity.json).
