## Criminal Law Art. 381: refusing military expropriation or requisition in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 381: in wartime refusing military expropriation or requisition, if the circumstances are serious: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime` · namespace `CnLaw.Semantics.CriminalWartimeExpropriationRefusal`.

Article 381 falls in Chapter VII of the Special Provisions (Crimes Endangering National Defense Interests). The imported [`art381RefuseRequisitionModel`](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NationalSecurityDefenseAndMilitaryDuty.lean) checks wartime separately and returns a combined 0–36 month band that includes criminal detention. The [coverage file](../../../../data/semantic_coverage/criminal-national-security-defense-military-duty.json) lists the joint theorem `art377_and_art381_wartime_only_gates_iff` under Article 377. This module distinguishes the two wartime refusals in three-valued logic and checks the 6–36 month range for fixed-term imprisonment alone.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 381 (elements) | (Refuses military expropriation in wartime ∨ refuses military requisition in wartime) ∧ serious circumstances → elements established. | `art381_elements_iff`, `art381_elements_negated_iff`, `art381_elements_edges` |
| Article 381 (comparison) | With the same wartime, refusal and seriousness inputs, the elements are established here iff the existing model returns the combined band. Its `none` covers both negated and undetermined cases. | `art381_elements_iff_existing_band` |
| Article 381 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art381_fixed_term_bounds_iff`, `art381_fixed_term_bounds_negated_iff`, `art381_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “military expropriation”, “military requisition”, “refuses” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 381 are “(refuses military expropriation in wartime ∨ refuses military requisition in wartime) ∧ serious circumstances”; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeExpropriationRefusalCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (see CI for the commit); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeExpropriationRefusalCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第381条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-expropriation-refusal.json`](../../../../data/semantic_coverage/criminal-wartime-expropriation-refusal.json).
