## Metrology Law Art. 5: State Council metrology department establishes benchmark instruments

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 5: the metrology administrative department of the State Council is responsible for establishing various metrology benchmark instruments as the supreme basis for unifying national measurement values.

Module `CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`, namespace `CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 5 (benchmark instruments) | State Council metrology department ∧ establishes benchmark instruments ∧ serves as supreme basis for unifying national values → Article 5 satisfied. | `art5_benchmark_instruments_authority_iff`, `art5_benchmark_instruments_authority_negated_iff`, `art5_benchmark_instruments_authority_edges` |

**Outside this module.** The assessment of the responsible department, establishment of benchmark instruments and supreme basis status — all determined by external norms or facts.

**Scope note.** Article 5 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第005条.md`; national coverage entries are in [`data/semantic_coverage/metrology-benchmark-authority.json`](../../../../data/semantic_coverage/metrology-benchmark-authority.json).
