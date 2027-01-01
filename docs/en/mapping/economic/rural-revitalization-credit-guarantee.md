## Rural Revitalization Promotion Law Art. 63: Fiscal and Financial Policies and Agricultural Credit Guarantee

Article 63 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has two paragraphs: paragraph 1 requires the State to comprehensively apply fiscal, financial and other policy measures, improve the government financing guarantee mechanism, improve rural asset mortgage and guarantee capacity according to law, and improve and strengthen financial support and services for rural revitalization; paragraph 2 requires fiscally funded agricultural credit guarantee institutions mainly to serve business entities engaged in agricultural production and entities directly related to agricultural production.

Module `CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 63 para. 1 | Comprehensive application of policy measures ∧ improved government financing guarantee mechanism ∧ improved rural asset mortgage capacity ∧ improved financial support and services ∧ strengthened financial support and services → para. 1 holds. | `art63_paragraph1_iff`, `art63_paragraph1_negated_iff`, `art63_paragraph1_edges` |
| Art. 63 para. 2 | Mainly serves agricultural production entities ∧ mainly serves entities directly related to agricultural production → para. 2 holds. | `art63_paragraph2_iff`, `art63_paragraph2_negated_iff`, `art63_paragraph2_edges` |

**Not included.** Implementation of each task and the meaning of "fiscal, financial and other policy measures", "government financing guarantee mechanism", "mainly" and "directly related to agricultural production" are left to external facts or authoritative interpretation; "other policy measures" is a non-exhaustive list.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第063条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-credit-guarantee.json`](../../../../data/semantic_coverage/rural-revitalization-credit-guarantee.json).
