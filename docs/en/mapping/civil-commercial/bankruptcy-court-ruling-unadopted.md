## Enterprise Bankruptcy Law Art. 65: court ruling on matters not adopted by the creditors' meeting

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 65: matters listed in Article 61(1)(8) and (9) that are not adopted by vote of the creditors' meeting are ruled on by the people's court; matters listed in Article 61(1)(10) that remain unadopted after a second vote are ruled on by the people's court; the court may announce such rulings at the creditors' meeting or otherwise notify creditors.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters`, namespace `CnLaw.Semantics.Bankruptcy.CourtRulingOnUnadoptedMatters`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 65(1) | Items 8/9 matters failed vote ∧ court rules → Article 65(1) satisfied. | `art65_unadopted_items89_iff`, `art65_unadopted_items89_negated_iff`, `art65_unadopted_items89_edges` |
| Article 65(2) | Item 10 matters failed second vote ∧ court rules → Article 65(2) satisfied. | `art65_unadopted_item10_iff`, `art65_unadopted_item10_negated_iff`, `art65_unadopted_item10_edges` |
| Article 65(3) | Ruling under preceding paragraphs ∧ announced at meeting or creditors separately notified → Article 65(3) satisfied. | `art65_ruling_notice_iff`, `art65_ruling_notice_negated_iff`, `art65_ruling_notice_edges` |

**Outside this module.** The assessment of relevant matters, failed votes, court rulings and announcement/notification methods — all determined by external norms or facts.

**Scope note.** Article 65 is verified in three paragraphs, each a two-way conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 65; national coverage entries are in [`data/semantic_coverage/bankruptcy-court-ruling-unadopted.json`](../../../../data/semantic_coverage/bankruptcy-court-ruling-unadopted.json).
