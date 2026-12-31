## Criminal Law Art. 40: announcing release from public surveillance upon expiry

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 40: when the term of public surveillance of an offender expires, the executing authority shall immediately announce the release from public surveillance to the offender and to the masses of the unit where the offender works or the place where the offender resides.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime` · namespace `CnLaw.Semantics.CriminalPublicSurveillanceRelease`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 40 (release announcement) | Offender sentenced to public surveillance ∧ term expires ∧ executing authority announces release to offender and unit/community → Article 40 requirement satisfied. | `art40_release_announcement_iff`, `art40_release_announcement_negated_iff`, `art40_release_announcement_edges` |

**Outside this module.** The assessment of “offender sentenced to public surveillance”, “term expires”, “executing authority” and “unit or community”; the Article 38 term and Article 39 duties — all determined by external norms or facts.

**Scope note.** The release announcement requirement of Article 40 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceReleaseCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceReleaseCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第040条.md`; national coverage entries are in [`data/semantic_coverage/criminal-public-surveillance-release.json`](../../../../data/semantic_coverage/criminal-public-surveillance-release.json).
