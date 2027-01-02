## Red Cross Law Art. 19: Lawful Fundraising and Charity Law Interface

Article 19 of the PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08) provides that the Red Cross may conduct fundraising activities according to law, and that fundraising activities shall comply with the PRC Charity Law.

Module `CnLaw.Semantics.Social.RedCrossSociety.Fundraising`, namespace `CnLaw.Semantics.Social.RedCrossSociety.Fundraising`. It does not duplicate existing `RedCrossSociety` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 19 first sentence (lawful fundraising) | Red Cross conducts fundraising ∧ fundraising conforms to law → lawful fundraising requirement holds. | `art19_lawful_fundraising_iff`, `art19_lawful_fundraising_negated_iff`, `art19_lawful_fundraising_edges` |
| Art. 19 second sentence (Charity Law compliance) | Fundraising occurs ∧ complies with the PRC Charity Law → Charity Law interface requirement holds. | `art19_charity_law_compliance_iff`, `art19_charity_law_compliance_negated_iff`, `art19_charity_law_compliance_edges` |

**Not included.** Specific findings on fundraising, conformity to law and compliance with the Charity Law are left to external facts or authoritative interpretation; "may conduct according to law" is discretionary and marked by input facts.

**Usage note.** The sentences are modeled separately and share the complete quotation of Art. 19. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Social.RedCrossSociety.Fundraising`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第019条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-fundraising.json`](../../../../data/semantic_coverage/red-cross-fundraising.json).
