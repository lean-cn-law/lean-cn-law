## Heroes and Martyrs Protection Law Art. 14: Overseas Burial Tomb Sweeping and Cooperation on Remains, Relics and Historical Materials

Article 14 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides for overseas diplomatic/consular missions organising tomb sweeping per local conditions where heroes/martyrs are buried abroad, and State cooperation to search/collect remains, relics and historical materials and strengthen repair/protection of overseas memorial facilities.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 14(1) (overseas sweeping) | Not buried abroad ∨ missions organise sweeping per local conditions → paragraph 1 holds. | `art14_overseas_tomb_sweeping_iff`, `art14_overseas_tomb_sweeping_negated_iff`, `art14_overseas_tomb_sweeping_edges` |
| Art. 14(2) (international cooperation) | Search/collect remains/relics/materials through cooperation ∧ strengthen repair/protection of overseas facilities → paragraph 2 holds. | `art14_overseas_cooperation_iff`, `art14_overseas_cooperation_negated_iff`, `art14_overseas_cooperation_edges` |

**Not included.** Specific findings on overseas burial, mission sweeping, remains/relics/materials and repair/protection are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OverseasBurialAndCooperation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OverseasBurialAndCooperation.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第014条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-overseas-burial-cooperation.json`](../../../../data/semantic_coverage/heroes-martyrs-overseas-burial-cooperation.json).
