## Heroes and Martyrs Protection Law Art. 7: Memorial Facilities and Legal Protection of the People's Heroes Monument

Article 7 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides for State establishment/protection of memorial facilities, the symbolic and permanent memorial status of the People's Heroes Monument, and legal protection of the Monument and its name, inscription, reliefs, graphics and signs.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7(1) (memorial facilities) | State establishes/protects facilities ∧ commemorates heroes/martyrs → paragraph 1 holds. | `art7_memorial_facilities_iff`, `art7_memorial_facilities_negated_iff`, `art7_memorial_facilities_edges` |
| Art. 7(2) (Monument status) | Symbol of national spirit ∧ permanent memorial facility → paragraph 2 holds. | `art7_monument_status_iff`, `art7_monument_status_negated_iff`, `art7_monument_status_edges` |
| Art. 7(3) (legal protection) | Monument and its name, inscription, reliefs, graphics, signs protected by law → paragraph 3 holds. | `art7_monument_legal_protection_iff`, `art7_monument_legal_protection_negated_iff`, `art7_monument_legal_protection_edges` |

**Not included.** Specific findings on memorial facilities, symbolic status and scope of legal protection are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PeopleHeroesMonumentProtection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PeopleHeroesMonumentProtection.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-monument-protection.json`](../../../../data/semantic_coverage/heroes-martyrs-monument-protection.json).
