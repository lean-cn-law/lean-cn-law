## Assembly Law Art. 2: Scope, Definitions and Exclusions

Article 2 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) sets out in five paragraphs the territorial scope, definitions of assembly, procession and demonstration, and excluded activities.

Module `CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`, namespace `CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2(1) (territorial scope) | Within PRC territory ∧ holds assembly, procession or demonstration → this Law applies. | `art2_territorial_scope_iff`, `art2_territorial_scope_negated_iff`, `art2_territorial_scope_edges` |
| Art. 2(2) (assembly definition) | Gathers in open-air public place ∧ expresses opinions or wishes → assembly definition holds. | `art2_assembly_definition_iff`, `art2_assembly_definition_negated_iff`, `art2_assembly_definition_edges` |
| Art. 2(3) (procession definition) | Marches in order on public roads or open-air public places ∧ expresses common wishes → procession definition holds. | `art2_procession_definition_iff`, `art2_procession_definition_negated_iff`, `art2_procession_definition_edges` |
| Art. 2(4) (demonstration definition) | In open-air public places or public roads by assembly, procession, sit-in or similar ∧ expresses demands, protests, support or solidarity → demonstration definition holds. | `art2_demonstration_definition_iff`, `art2_demonstration_definition_negated_iff`, `art2_demonstration_definition_edges` |
| Art. 2(5) (exclusions) | Entertainment or sports, normal religious, or traditional folk custom activity → this Law does not apply. | `art2_excluded_activities_iff`, `art2_excluded_activities_negated_iff`, `art2_excluded_activities_edges` |

**Not included.** Specific findings on nature of activities, territory, places, expression of wishes and "normal" or "traditional" in exclusions are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/assembly-scope-definitions.json`](../../../../data/semantic_coverage/assembly-scope-definitions.json).
