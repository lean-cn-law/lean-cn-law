# How subagency and employment-based agency work: boundaries of Civil Code Arts. 169–170

[中文](../../../topics/civil-commercial/civil-agency-subagency-employment.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencySubagencyEmployment.lean) · [Mapping](../../mapping/civil-commercial/civil-agency-subagency-employment.md)

Whether an agent may delegate to a subagent, who may directly instruct the subagent and what liability the original agent bears are recurring questions in agency law; similarly, when a worker acts in an organization's name, the boundary of the organization's restrictions on official authority against the counterparty must be clear. Articles 169 and 170 of the Civil Code General Part address subagency and employment-based agency. This topic models each paragraph.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 169–170.
- Article 168 self-dealing, Article 171 unauthorized agency, Article 172 apparent authority and related rules are covered by existing modules and not duplicated here.
- Not covered: whether subagency is “needed,” concrete findings on consent or ratification, whether selection or instructions were at fault or improper, findings on emergency and the principal's interests, liability and damage from the subagent's acts, whether the person is carrying out work tasks, the boundary of official authority and restrictions, findings of good faith and burden of proof.

## Boundaries proved by the model

- **Subagency authorization (Article 169(1))**: subagency requires the principal's consent or ratification; either consent or ratification establishes authorization, both negated means no authorization, and a pending fact with no established ground remains undetermined.
- **Consequences of authorized subagency (Article 169(2))**: where subagency is consented to or ratified, the principal may directly instruct the subagent; the original agent is liable only for the subagent's selection and instructions, grounded in fault or impropriety in selection or instruction.
- **Unauthorized subagency liability and emergency exception (Article 169(3))**: without consent or ratification the agent is liable for the subagent's acts, except in an emergency for the principal's interests; this liability basis is established only where authorization is negated and the emergency exception is negated.
- **Employment-based agency (Article 170(1))**: a person carrying out work tasks of a legal person or unincorporated organization, acting within official authority and in the organization's name, binds the organization; a restriction that cannot be asserted against a good-faith counterparty serves as an alternative path to direct effect.
- **Restriction cannot be asserted against good faith (Article 170(2))**: a restriction imposed by the organization on a worker's official authority cannot be asserted against a good-faith counterparty; both the restriction and good faith must hold, either clearly negated defeats it, and pending facts remain undetermined.

## Examples and boundaries

- The principal consents to subagency or later ratifies it: subagency is authorized; both negated: no authorization; only consent or ratification pending: authorization undetermined.
- After authorized subagency, the principal may directly instruct the subagent; if the original agent was at fault or improper in selection or instruction: the liability basis holds; if neither: the original agent does not bear liability for the subagent's other acts beyond selection and instruction.
- Subagency without authorization and without an emergency exception: the basis for the original agent's liability for the subagent's acts is established; an emergency subagency to protect the principal's interests: that basis is negated.
- A worker acts within official authority in the organization's name: binds the organization; outside official authority but a restriction exists and the counterparty is good faith: the restriction cannot be asserted and the direct-effect path holds; counterparty not good faith and outside authority: no direct effect.
- No restriction exists and the counterparty is not good faith: the non-assertability rule is negated; restriction exists but good faith is pending: the second component remains undetermined.

## Questions for legal review

1. Findings of “needing to delegate” under Article 169, forms and scope of consent or ratification, and the boundary of selection and instruction liability.
2. Elements of the emergency exception under Article 169(3) and the basis of the original agent's liability for the subagent's acts.
3. Findings of “carrying out work tasks” and “official authority” under Article 170, and the burden of proving internal restrictions and counterparty good faith.

## Scope and verification

- Proofs establish logical consequences of Articles 169–170 on given facts; subagency necessity, consent or ratification, selection or instruction fault, emergency, restrictions and good faith are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencySubagencyEmployment` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencySubagencyEmployment.lean --check-downstream` kills all generated mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-agency-subagency-employment.json`](../../../../data/semantic_coverage/civil-agency-subagency-employment.json).
