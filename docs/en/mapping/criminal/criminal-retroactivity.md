## Criminal Law Art. 12: retroactivity (old law with lighter-new-law exception)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 12: for acts committed after the founding of the PRC and before this Law takes effect, if the law at the time did not deem them crimes, the law at the time applies; if the law at the time deemed them crimes and they are prosecutable under Section 8 of Chapter IV of the General Part of this Law, criminal responsibility is pursued under the law at the time, but if this Law does not deem them crimes or imposes a lighter punishment, this Law applies. Legally effective judgments made before this Law takes effect under the law at the time remain valid.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime` · namespace `CnLaw.Semantics.CriminalRetroactivity`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 12 para. 1 sentence 1 (old law not crime) | Act after founding and before effective date ∧ old law did not deem it a crime → old law applies. | `art12_old_law_not_crime_iff`, `art12_old_law_not_crime_negated_iff`, `art12_old_law_not_crime_edges` |
| Article 12 para. 1 sentence 2 (old law with lighter-new-law exception) | Act after founding and before effective date ∧ old law deemed it crime ∧ prosecutable under Chapter IV Section 8 ∧ new law deems not crime or lighter → new law applies; otherwise → old law applies; the tiers are exclusive. | `art12_old_law_crime_tiers_iff`, `art12_old_law_crime_tiers_negated_iff`, `art12_old_law_crime_tiers_exclusive`, `art12_old_law_crime_tiers_edges` |
| Article 12 para. 2 (final judgments remain valid) | Legally effective judgment made before effective date under then-applicable law → remains valid. | `art12_effective_judgment_iff`, `art12_effective_judgment_negated_iff`, `art12_effective_judgment_edges` |

**Outside this module.** The assessment of “the law at the time”, “prosecutable under Section 8 of Chapter IV”, “lighter punishment” and “legally effective judgment” — all determined by external norms or facts.

**Scope note.** Sentence 1 of para. 1 is a two-way conjunction; sentence 2 has two tiers by whether the new law deems not crime or lighter (new law/old law, mutually exclusive); para. 2 is a single-condition rule. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第012条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retroactivity.json`](../../../../data/semantic_coverage/criminal-retroactivity.json).
