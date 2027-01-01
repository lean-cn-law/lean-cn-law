## Enterprise Bankruptcy Law Art. 64: adoption, revocation request and binding effect of creditors' meeting resolutions

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 64: resolutions of the creditors' meeting are adopted by a majority of the creditors with voting rights present and representing at least one half of the total unsecured claims, unless this Law otherwise provides; a creditor who considers a resolution to violate the law and harm its interests may, within 15 days of the resolution, request the people's court to revoke it and order the meeting to re-decide according to law; resolutions are binding on all creditors.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects`, namespace `CnLaw.Semantics.Bankruptcy.CreditorsMeetingResolutionEffects`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 64(1) | Passed by majority of voting creditors present ∧ represented claims at least half of total unsecured claims → Article 64(1) satisfied. | `art64_resolution_adoption_iff`, `art64_resolution_adoption_negated_iff`, `art64_resolution_adoption_edges` |
| Article 64(2) | Believes resolution illegal and harmful ∧ requests revocation within 15 days ∧ court revokes and orders re-decision → Article 64(2) satisfied. | `art64_resolution_revocation_iff`, `art64_resolution_revocation_negated_iff`, `art64_resolution_revocation_edges` |
| Article 64(3) | Resolution binding on all creditors → Article 64(3) satisfied. | `art64_binding_effect_iff`, `art64_binding_effect_negated_iff`, `art64_binding_effect_edges` |

**Outside this module.** The assessment of majority, claim proportion, illegality/harm claims, 15-day period, revocation/re-decision and binding effect — all determined by external norms or facts; the “unless this Law otherwise provides” exception is outside this model.

**Scope note.** Article 64 is verified in three paragraphs; the main models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 64; national coverage entries are in [`data/semantic_coverage/bankruptcy-creditors-resolution-effects.json`](../../../../data/semantic_coverage/bankruptcy-creditors-resolution-effects.json).
