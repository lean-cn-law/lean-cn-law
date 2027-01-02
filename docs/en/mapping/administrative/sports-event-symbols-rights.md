## Sports Law Art. 52: protection of sports event symbols and restrictions on collecting/disseminating on-site information

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 52: the names, emblems, flags, mascots and other symbols of sports events held within China are protected in accordance with relevant state provisions; without permission from event organizers and other relevant rights holders, no one may collect or disseminate on-site pictures, audio, video and other information of sports events for profit.

Module `CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`, namespace `CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 52(1) | Event names, emblems, flags, mascots and other symbols protected per state rules → Article 52 satisfied. | `art52_sports_event_symbols_rights_iff`, `art52_sports_event_symbols_rights_negated_iff`, `art52_sports_event_symbols_rights_edges` |
| Article 52(2) (supporting) | No for-profit collection/dissemination of on-site pictures, audio/video without permission from organizers and rights holders; article and paragraph pinned by theorem. | `art52_sports_event_symbols_rights_iff`, `art52_supporting_provision` |

**Outside this module.** The assessment of symbol protection rules and restrictions on collecting/disseminating on-site information — all determined by external norms or facts.

**Scope note.** Article 52 is a two-way conjunction; “shall not” is modelled as absence of unauthorised for-profit collection/dissemination. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第052条.md`; national coverage entries are in [`data/semantic_coverage/sports-event-symbols-rights.json`](../../../../data/semantic_coverage/sports-event-symbols-rights.json).
