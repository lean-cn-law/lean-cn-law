## Criminal Law Art. 91: scope of public property

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 91: “public property” as used in this Law means: (1) property owned by the State; (2) property owned collectively by the working people; (3) property donated for poverty alleviation and other public welfare undertakings, or special funds. Private property managed, used or transported by State organs, State-owned companies, enterprises, collective enterprises or people's organizations is treated as public property.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime` · namespace `CnLaw.Semantics.CriminalPublicPropertyDefinition`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 91 para. 1 (scope) | State-owned property ∨ collectively owned property ∨ property donated for poverty alleviation and other public welfare undertakings or special funds → public property. | `art91_public_property_iff`, `art91_public_property_negated_iff`, `art91_public_property_edges` |
| Article 91 para. 2 (deemed public property) | Private property ∧ managed, used or transported by State organs, State-owned companies, enterprises, collective enterprises or people's organizations → treated as public property. | `art91_deemed_public_property_iff`, `art91_deemed_public_property_negated_iff`, `art91_deemed_public_property_edges` |

**Outside this module.** The assessment of “property owned by the State”, “property owned collectively by the working people”, “property donated for poverty alleviation and other public welfare undertakings or special funds” and “managed, used or transported”; factual determinations of ownership; the Article 92 scope of private property — all determined by external norms or facts.

**Scope note.** Paragraph 1 public property is a three-way alternative (or); paragraph 2 “treated as public property” is a two-way conjunction (“private property ∧ managed, used or transported”). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第091条.md`; national coverage entries are in [`data/semantic_coverage/criminal-public-property-definition.json`](../../../../data/semantic_coverage/criminal-public-property-definition.json).
