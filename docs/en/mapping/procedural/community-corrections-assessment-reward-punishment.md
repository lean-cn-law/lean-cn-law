## Community Corrections Law Art. 28: assessment, reward and punishment, and use of assessment results

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 28: the institution assesses performance and applies rewards and punishments under relevant rules. Subjects who admit guilt, repent, comply with laws and regulations, obey supervision, and perform outstandingly in education shall be praised. Subjects violating laws and regulations or supervision rules shall be admonished, warned, referred to public security for public security punishment, or referred for revocation of suspension/parole or re-incarceration according to circumstances and law. Assessment results may serve as a basis for determining sincere repentance or serious violation of supervision rules.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment`, namespace `CnLaw.Semantics.CommunityCorrections.AssessmentRewardPunishment`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 28 para. 1 sentence 1 (assessment and reward/punishment) | Based on subject performance ∧ implements assessment and reward/punishment under relevant rules → sentence 1 satisfied. | `art28_assessment_reward_iff`, `art28_assessment_reward_negated_iff`, `art28_assessment_reward_edges` |
| Article 28 para. 1 sentence 2 (praise) | Admits guilt and repents ∧ complies with laws ∧ obeys supervision ∧ outstanding education performance → praise conditions satisfied. | `art28_praise_iff`, `art28_praise_negated_iff`, `art28_praise_edges` |
| Article 28 para. 1 sentence 3 (sanctions) | Violates laws or supervision rules ∧ imposes sanction according to circumstances and law → sentence 3 satisfied. | `art28_sanction_iff`, `art28_sanction_negated_iff`, `art28_sanction_edges` |
| Article 28 para. 2 (assessment result as basis) | Assessment result ∧ used as basis for repentance or serious violation → para. 2 satisfied. | `art28_assessment_basis_iff`, `art28_assessment_basis_negated_iff`, `art28_assessment_basis_edges` |

**Outside this module.** The assessment of “subject performance”, “relevant rules”, “admits guilt and repents”, “outstanding performance”, “according to circumstances”, specific sanctions, and “assessment results” — all determined by external norms or facts.

**Scope note.** The four groups of rules in Article 28 are conjunctions (including the four-way praise condition). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AssessmentRewardPunishment.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第028条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-assessment-reward-punishment.json`](../../../../data/semantic_coverage/community-corrections-assessment-reward-punishment.json).
