# Implementation of open licences, annual fee reduction and licence-type restrictions: Patent Law Art. 51

[中文](../../../topics/civil-commercial/patent-open-license-implementation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean) · [Mapping shard](../../mapping/civil-commercial/patent-open-license-implementation.md)

[Patent Law of the PRC, Article 51](https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html) (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).

## Rule and limits

Paragraph 1 concerns the same party and the same patent under an open licence. Its inputs are willingness to implement the patent, written notice to the patentee and payment using the published method and rate. Together they establish acquisition under this paragraph. No additional confirmation or prior finding of acquisition is required. A missing element defeats this route alone. That outcome implies neither wrongdoing nor exclusion of other licences. If no element is disproved but at least one is uncertain, acquisition remains undetermined.

Paragraph 2 checks compliance with annual fee relief. Paragraph 3 asks separately whether the negotiated ordinary licence route is available and whether a grant falls within the prohibition. Negotiations impose no duty to grant and do not lift the restrictions on exclusive or sole licences. Evidence is supplied externally. The model determines neither the amount of relief nor contract validity.

## Examples and boundaries

- A firm comparing options without notice or payment has not triggered acquisition. Lack of willingness also defeats this route.
- A willing party that has notified the patentee in writing and paid as announced acquires the licence even without a separate confirmation. Uncertain payment alone leaves acquisition pending.
- Confirmed absence of required annual fee relief during implementation fails paragraph 2. Outside that period, the condition passes without proving actual relief.
- After negotiating the fee with the licensee, a patentee implementing the open licence may grant an ordinary licence. An exclusive or sole grant for the same patent falls within the prohibition.

## Verification

`lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`
