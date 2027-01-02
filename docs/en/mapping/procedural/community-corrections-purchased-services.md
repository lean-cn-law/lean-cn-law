## Community Corrections Law Art. 40: purchasing social services, project entrustment and cross-regional exchange

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 40: the institution may, through open competitive purchase, buy community correction social work services or other social services to provide necessary assistance in education, psychological counseling, vocational training and social relations. It may also entrust social organizations through projects to carry out such assistance. The State encourages experienced and resourced social organizations to conduct cross-regional assistance exchange and demonstration activities.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices`, namespace `CnLaw.Semantics.CommunityCorrections.PurchasedServices`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 40 para. 1 (purchasing services) | Open competitive purchase of social work or other social services ∧ provides assistance in education, psychology, vocational training, social relations → para. 1 satisfied. | `art40_purchasing_services_iff`, `art40_purchasing_services_negated_iff`, `art40_purchasing_services_edges` |
| Article 40 para. 2 sentence 1 (project entrustment) | Project entrustment of social organizations ∧ carries out assistance → sentence satisfied. | `art40_project_entrustment_iff`, `art40_project_entrustment_negated_iff`, `art40_project_entrustment_edges` |
| Article 40 para. 2 sentence 2 (cross-regional exchange) | State encourages experienced/resourced social organizations ∧ conducts cross-regional exchange/demonstration → sentence satisfied. | `art40_cross_regional_exchange_iff`, `art40_cross_regional_exchange_negated_iff`, `art40_cross_regional_exchange_edges` |

**Outside this module.** The assessment of “open competitive purchase”, “social work or other social services”, specified assistance areas, “project entrustment”, “experienced and resourced social organizations” and “cross-regional” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 40 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第040条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-purchased-services.json`](../../../../data/semantic_coverage/community-corrections-purchased-services.json).
