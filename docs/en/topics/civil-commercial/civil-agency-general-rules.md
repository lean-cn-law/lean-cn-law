# When may an agent act, who bears the effects, and when is the agent liable? Boundaries of Civil Code Arts. 161–164

[中文](../../../topics/civil-commercial/civil-agency-general-rules.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyGeneralRules.lean) · [Mapping](../../mapping/civil-commercial/civil-agency-general-rules.md)

Agency law first asks whether a juristic act may be performed through another person, then who bears the effects, and who is liable when an agent fails to perform duties or colludes maliciously. Articles 161–164 of the Civil Code General Part decompose these questions into checkable elements. This topic models each article and links to related topics on self-dealing, subagency, unauthorized agency and apparent authority.

## Sources and scope

- [Civil Code of the PRC](https://www.npc.gov.cn/npc/c30834/202006/75ba6483b8344591abd07917e1d25cc8.shtml) (adopted 2020-05-28, effective 2021-01-01, `cn_03_001`), Articles 161–164.
- Written authorization (Article 165), joint agency (Article 166), unlawful agency matters (Article 167), self-dealing (Article 168), subagency (Article 169), employee authority (Article 170), unauthorized agency (Article 171), apparent authority (Article 172) and termination (Article 173) are covered by existing modules or separate topics and are not duplicated here.
- Not covered: whether a concrete act falls within the personal-performance grounds of law, agreement or nature; the concrete scope and duration of authority; damage amounts, scope of liability, individual findings of malicious collusion, internal shares and recourse.

## Boundaries proved by the model

- **Personal performance exception (Article 161(2))**: an act may not be performed through an agent where law, agreement or the nature of the act requires personal performance; any one of the three grounds triggers the bar, all three must be negated for it not to trigger, and an undetermined ground with no established ground remains undetermined.
- **Agency permitted (Article 161(1)–(2))**: where none of the personal-performance grounds applies, a civil subject may perform the juristic act through an agent; the permission and the personal-performance requirement are exact three-valued complements.
- **Direct attribution of effects (Article 162)**: where the matter may be performed through an agent, the agent acts within authority and in the principal's name, the act takes effect against the principal; any clearly negated element defeats direct attribution and an undetermined element remains undetermined.
- **Agency kinds and basis of authority (Article 163)**: agency includes entrusted and statutory agency; an entrusted agent acts according to the principal's authorization and a statutory agent according to law; a basis of the other kind cannot substitute, and an undetermined basis remains undetermined.
- **Liability for failure or incomplete performance (Article 164(1))**: where an agent fails to perform or incompletely performs duties and causes damage to the principal, civil liability arises; either breach ground together with damage establishes liability, clear negation defeats it, and pending facts remain undetermined.
- **Joint liability for malicious collusion (Article 164(2))**: where the agent and counterparty maliciously collude and harm the principal's lawful rights, both bear joint liability; the two liability components are always equal.

## Examples and boundaries

- Neither law, agreement nor the nature of the act requires personal performance: the act may be performed through an agent.
- The parties agree that personal performance is required: agency is barred even if law and the nature of the act do not require it.
- Whether an agreement requires personal performance is undetermined while law and nature clearly do not require it: both agency permission and the personal-performance requirement remain undetermined.
- The matter may be performed through an agent, the agent acts within authority and in the principal's name: the act takes effect against the principal; acting beyond authority or in the agent's own name does not produce Article 162 direct attribution.
- An entrusted agent has a statutory basis but no principal authorization: statutory authorization cannot replace entrusted authorization; a statutory agent with authorization but no legal basis likewise has no valid basis.
- The agent incompletely performs duties and causes damage: Article 164(1) liability arises; where both non-performance and incomplete performance are negated and only damage remains, this liability does not arise.
- The agent and counterparty maliciously collude and harm the principal's lawful rights: both bear joint liability; where collusion is established but harm remains undetermined, both liability components remain undetermined.

## Questions for legal review

1. The boundary of the three personal-performance grounds in Article 161(2) and the concrete types of acts they cover.
2. The relationship between Article 162's “within authority, in the principal's name” and apparent authority, indirect agency and employee authority.
3. The scope and duration of entrusted authorization and statutory authority, joint agency and unauthorized agency rules.
4. Findings of “failure or incomplete performance” and damage under Article 164, causation, and internal shares and recourse for joint liability based on malicious collusion.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 161–164 on given facts; findings on personal-performance grounds, authority, damage and malicious collusion are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyGeneralRules` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/AgencyGeneralRules.lean --check-downstream` kills all generated mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/civil_code_general.md`; national coverage entries are in [`data/semantic_coverage/civil-agency-general-rules.json`](../../../../data/semantic_coverage/civil-agency-general-rules.json).
