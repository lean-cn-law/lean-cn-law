## Community Corrections Law Art. 63: commencement date

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 63: this Law shall come into force on 1 July 2020.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate`, namespace `CnLaw.Semantics.CommunityCorrections.EffectiveDate`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 63 (commencement date) | Valid Gregorian date ≥ 2020-07-01 → established; earlier → negated; invalid → undetermined. Edges: 2020-06-30 negated, 2020-07-01 established, 2020-02-30 undetermined. | `art63_effective_on_date_established_iff`, `art63_effective_on_date_negated_iff`, `art63_effective_date_boundary` |

**Outside this module.** Gregorian calendar validation of “1 July 2020” is given by the `Ymd` model; transitional application and retroactivity are checked separately. This model is not a registered `TemporalValidity.Directive`.

**Scope note.** Article 63 uses a `Ymd` date-boundary model (effective date 2020-07-01, inclusive). The model carries both `.established` and `.negated` characterizations (#3066); invalid dates remain undetermined. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; killed 9/9, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第063条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-effective-date.json`](../../../../data/semantic_coverage/community-corrections-effective-date.json).
