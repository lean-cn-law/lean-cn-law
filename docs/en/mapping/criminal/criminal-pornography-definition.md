## Criminal Law Art. 367: definition and exclusions of obscene articles

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 367: “obscene articles” means lewd books, films, video tapes, audio tapes, pictures and other obscene articles that specifically depict sexual conduct or blatantly promote pornography. Scientific works concerning human physiology or medical knowledge are not obscene articles. Literary or artistic works of artistic value that contain pornographic content are not deemed obscene articles.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime` · namespace `CnLaw.Semantics.CriminalPornographyDefinition`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 367 para. 1 (definition) | Specifically depicts sexual conduct or blatantly promotes pornography ∧ lewd books, films, tapes, pictures or other obscene articles → obscene article. | `art367_paragraph_one_definition_iff`, `art367_paragraph_one_definition_negated_iff`, `art367_paragraph_one_definition_edges` |
| Article 367 para. 2 (scientific works exclusion) | Concerns human physiology or medicine ∧ scientific work → not an obscene article. | `art367_paragraph_two_exemption_iff`, `art367_paragraph_two_exemption_negated_iff`, `art367_paragraph_two_exemption_edges` |
| Article 367 para. 3 (artistic works exclusion) | Literary or artistic work ∧ artistic value ∧ contains pornographic content → not deemed an obscene article. | `art367_paragraph_three_exemption_iff`, `art367_paragraph_three_exemption_negated_iff`, `art367_paragraph_three_exemption_edges` |

**Outside this module.** The assessment of “specifically depicts sexual conduct or blatantly promotes pornography”, “lewd books, films, tapes, pictures or other obscene articles”, “scientific works concerning human physiology or medical knowledge” and “literary or artistic works of artistic value”; the elements and penalties of Articles 363 to 366 — all determined by external norms or facts.

**Scope note.** The para. 1 definition is a two-way conjunction; the para. 2 and para. 3 exclusions are two-way and three-way conjunctions respectively. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PornographyDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PornographyDefinitionCrime.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第367条.md`; national coverage entries are in [`data/semantic_coverage/criminal-pornography-definition.json`](../../../../data/semantic_coverage/criminal-pornography-definition.json).
