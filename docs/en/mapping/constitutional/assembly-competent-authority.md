## Assembly Law Art. 6: Determination of the Competent Authority

Article 6 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) designates the competent authority for assemblies, processions and demonstrations and the common superior public security organ where a procession or demonstration route crosses districts or counties.

Module `CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`, namespace `CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 6 general case (local organ) | Held within jurisdiction of city/county public security bureau or urban branch ∧ that organ is the competent authority → general case holds. | `art6_local_authority_iff`, `art6_local_authority_negated_iff`, `art6_local_authority_edges` |
| Art. 6 cross-district case (common superior) | Procession or demonstration route crosses two or more districts or counties ∧ common superior public security organ is competent authority → cross-district case holds. | `art6_superior_authority_iff`, `art6_superior_authority_negated_iff`, `art6_superior_authority_edges` |

**Not included.** Specific findings on the locality, route districts/counties and common superior organ are left to external facts or authoritative interpretation.

**Usage note.** The clauses are modeled separately and share the complete quotation of Art. 6. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第006条.md`; national coverage registration is in [`data/semantic_coverage/assembly-competent-authority.json`](../../../../data/semantic_coverage/assembly-competent-authority.json).
