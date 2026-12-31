## Criminal Law Art. 289: gathering a crowd to smash and loot

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 289: gathering a crowd to “smash and loot”, causing disability or death: convicted and punished under Articles 234 and 232. Destroying or seizing public or private property: in addition to ordering restitution, the ringleaders shall be convicted and punished under Article 263.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime` · namespace `CnLaw.Semantics.CriminalSmashingAndLooting`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 289 sentence 1 (injury or death) | Gathers a crowd to smash and loot ∧ causes disability or death → convicted and punished under Articles 234 and 232. | `art289_injury_referral_iff`, `art289_injury_referral_negated_iff`, `art289_injury_referral_edges` |
| Article 289 sentence 2 (destroying or seizing property) | Gathers a crowd to smash and loot ∧ destroys or seizes public or private property ∧ ringleader → punished under Article 263 in addition to restitution. | `art289_property_referral_iff`, `art289_property_referral_negated_iff`, `art289_property_referral_edges` |

**Outside this module.** The assessment of “gathering a crowd to smash and loot”, “causing disability or death”, “destroying or seizing public or private property” and “ringleader”; the elements and penalties of Articles 234, 232 and 263 — all determined by external norms or facts.

**Scope note.** Sentence 1 is a two-way conjunction referring to Articles 234 and 232; sentence 2 is a three-way conjunction referring to Article 263. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第289条.md`; national coverage entries are in [`data/semantic_coverage/criminal-smashing-and-looting.json`](../../../../data/semantic_coverage/criminal-smashing-and-looting.json).
