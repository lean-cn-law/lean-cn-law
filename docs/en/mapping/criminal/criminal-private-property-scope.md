## Criminal Law Art. 92: scope of property privately owned by citizens

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 92: “property privately owned by citizens” as used in this Law means: (1) citizens' lawful income, savings, houses and other means of livelihood; (2) means of production lawfully owned by individuals or households; (3) lawful property of self-employed persons and private enterprises; (4) shares, stocks, bonds and other property lawfully owned by individuals.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime` · namespace `CnLaw.Semantics.CriminalPrivatePropertyScope`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 92 (private property scope) | Belongs to one of items (1)–(4) → property privately owned by citizens. | `art92_private_property_iff`, `art92_private_property_negated_iff`, `art92_private_property_edges` |

**Outside this module.** The assessment of “lawful income, savings, houses and other means of livelihood”, “means of production lawfully owned by individuals or households”, “lawful property of self-employed persons and private enterprises” and “shares, stocks, bonds and other property lawfully owned by individuals”; factual determinations of ownership; the Article 91 scope of public property — all determined by external norms or facts.

**Scope note.** The scope in Article 92 is a four-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrivatePropertyScopeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrivatePropertyScopeCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第092条.md`; national coverage entries are in [`data/semantic_coverage/criminal-private-property-scope.json`](../../../../data/semantic_coverage/criminal-private-property-scope.json).
