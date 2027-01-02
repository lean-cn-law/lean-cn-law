## Metrology Law Art. 2: scope of application and duty of compliance

[Article 2 of the Metrology Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_53e03a5515914e73a65e2f370907271e.html) (`cn_05_005`, amended 2018-10-26) requires compliance with the Law when any listed activity takes place within the territory of the PRC.

Module `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`, namespace `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (scope) | The five inputs are location and four groups of activity. The duty arises within the PRC if any one group applies. | `art2_application_scope_compliance_iff`, `art2_application_scope_compliance_negated_iff`, `art2_application_scope_compliance_edges` |

The four groups are setting up a measurement standard of the highest order (计量基准器具), setting up another measurement standard (计量标准器具), carrying out metrological verification, and manufacturing, repairing, selling or using a measuring instrument. Any one of those last four acts suffices for the last group. That group is ruled out only when all four acts are ruled out.

A location outside the PRC or the absence of every listed activity rules out the trigger under Article 2. All remaining cases are undetermined unless both the location and at least one activity are confirmed. The output concerns the duty. It does not say whether the person complied.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/metrology-scope-compliance.json`](../../../../data/semantic_coverage/metrology-scope-compliance.json).
