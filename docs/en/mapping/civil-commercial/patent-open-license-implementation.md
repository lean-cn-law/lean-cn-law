## Patent Law Art. 51: Implementation of Open Licences, Annual Fee Reduction and Licence-Type Restrictions

[Patent Law of the PRC, Article 51](https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html) (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation` · namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Art. 51(1) | Derive acquisition from willingness, written notice and payment as announced. | `art51_paragraph1_iff`, `art51_paragraph1_negated_iff`, `art51_paragraph1_edges`, `art51_paragraph1_acquisition` |
| Art. 51(2) | Check annual fee relief during implementation. | `art51_paragraph2_iff`, `art51_paragraph2_negated_iff`, `art51_paragraph2_edges` |
| Art. 51(3), first clause | Check authority to grant an ordinary licence after fee negotiations. | `art51_paragraph3_ordinary_iff`, `art51_paragraph3_ordinary_negated_iff`, `art51_paragraph3_ordinary_edges` |
| Art. 51(3), proviso | An affirmative result identifies a prohibited exclusive or sole grant on the same patent. | `art51_paragraph3_iff`, `art51_paragraph3_negated_iff`, `art51_paragraph3_edges` |

Paragraph 1 concerns the same party and the same patent under an open licence. Its inputs are willingness to implement the patent, written notice to the patentee and payment using the published method and rate. Together they establish acquisition under this paragraph. No additional confirmation or prior finding of acquisition is required. A missing element defeats this route alone. That outcome implies neither wrongdoing nor exclusion of other licences. If no element is disproved but at least one is uncertain, acquisition remains undetermined.

Paragraph 2 checks compliance with annual fee relief. Paragraph 3 asks separately whether the negotiated ordinary licence route is available and whether a grant falls within the prohibition. Negotiations impose no duty to grant and do not lift the restrictions on exclusive or sole licences. Evidence is supplied externally. The model determines neither the amount of relief nor contract validity.

[`data/semantic_coverage/patent-open-license-implementation.json`](../../../../data/semantic_coverage/patent-open-license-implementation.json).
