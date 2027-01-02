## Notary Law Art. 1: legislative purpose

The Notary Law of the PRC (`cn_04_047`, amended 2017-09-01, effective 2018-01-01), Article 1: this Law is enacted to regulate notarization activities, safeguard notary institutions and notaries in performing their duties according to law, prevent disputes, and protect the lawful rights and interests of natural persons, legal persons and other organizations.

Module `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`, namespace `CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`. Distinct from the existing `LawyersAndNotarization` / `Notarization` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Regulate notarization activities ∧ safeguard notary institutions/notaries in duties ∧ prevent disputes ∧ protect lawful rights and interests → Article 1 purpose satisfied. | `art1_notarization_purpose_iff`, `art1_notarization_purpose_negated_iff`, `art1_notarization_purpose_edges` |

**Outside this module.** The assessment of the four purposes — all determined by external norms or facts.

**Scope note.** Article 1 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.NotarizationPurpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; killed 13/13, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_047/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/notarization-purpose.json`](../../../../data/semantic_coverage/notarization-purpose.json).
