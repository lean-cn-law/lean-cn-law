## Community Corrections Law Art. 58: continuation of minor rules after turning 18 during correction

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 58: if a minor subject turns 18 during community correction, the relevant provisions on minor community correction continue to apply.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`, namespace `CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 58 (continuation of minor rules) | Turns 18 during community correction ∧ continues applying minor rules → Article 58 satisfied. | `art58_continuation_iff`, `art58_continuation_negated_iff`, `art58_continuation_edges` |
| Article 58 (age threshold, Nat model) | Age ≥ 18 established; age < 18 negated (edges 17/18). | `art58_eighteen_age_threshold_iff`, `art58_eighteen_age_threshold_negated_iff`, `art58_eighteen_age_threshold_edges` |

**Outside this module.** The calculation of “turning 18 during community correction” and the specific “relevant provisions on minor community correction” — all determined by external norms or facts; “turning 18” is checked by a Nat age-threshold model (edges 17/18).

**Scope note.** Article 58 is a two-way conjunction, with an additional Nat age-threshold model. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation.lean --check-downstream` (11 candidates: 11 valid, 0 invalid; killed 11/11, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第058条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-age-eighteen-continuation.json`](../../../../data/semantic_coverage/community-corrections-age-eighteen-continuation.json).
