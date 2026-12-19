# Life-sentence reduction and parole procedure/probation period: boundaries of Criminal Law Arts. 80 and 82–84

[中文](../../../topics/criminal/criminal-parole-procedure.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/Sentencing/ParoleProcedure.lean) · [Mapping](../../mapping/criminal/criminal-parole-procedure.md)

From what date does the fixed-term sentence substituted for life imprisonment run? What statutory procedure must parole follow? How long is the parole probation period for fixed-term and life imprisonment, and from what date does it run? What duties apply after parole is granted? This topic decomposes Articles 80 and 82–84 into checkable start dates, procedural steps, period values and four supervision duties, linking to the substantive conditions in Articles 78, 79 and 81 and revocation in Articles 85–86.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 80 and 82–84.
- `CommutationParole` covers the substantive commutation/parole conditions and minimum served terms in Articles 78, 79 and 81; `Recidivism` and related topics cover Articles 85–86 periods; this topic does not duplicate them.
- Not covered: substantive commutation conditions (Article 78), substantive parole conditions (Article 81), revocation (Articles 85–86); recommending organ, intermediate-or-higher court jurisdiction, panel composition and hearing method; calculation of the unserved term; specific supervision rules, leave/move approval procedure, consequences of breach and individual discretion.

## Boundaries proved by the model

- **Life-sentence reduction start (Article 80)**: the fixed-term sentence substituted for life imprisonment runs from the date of the commutation ruling; the recorded start date must equal that date.
- **Parole procedure (Article 82)**: follows the Article 79 procedure—executing organ submits a recommendation to an intermediate or higher court, which forms a collegial panel and rules; no parole without statutory procedure.
- **Parole probation period (Article 83(1))**: the unserved portion of the fixed-term sentence, or ten years (120 months) for life imprisonment. If the unserved portion has not yet been ascertained, keep it pending rather than substituting zero or an arbitrary number.
- **Start of probation period (Article 83(2))**: runs from the date of parole.
- **Duties during parole (Article 84)**: comply with laws and regulations and accept supervision; report activities as required by the supervising organ; observe meeting rules; obtain approval before leaving the city/county or moving. All four must be observed.

## Examples and boundaries

- Life imprisonment reduced to fixed term with commutation ruling on day 100: recording day 100 is compliant; day 101 is not.
- Recommendation, submission to an intermediate or higher court, collegial panel hearing and ruling all present: statutory procedure holds; any missing: no parole.
- 30 months of fixed term unserved: parole probation is 30 months; life imprisonment: 120 months; recorded start date must equal the parole date.
- Unserved fixed-term months not yet ascertained: keep pending and do not substitute 0 months; apply 30 months only after 30 months is ascertained.
- All four Article 84 duties observed: compliant; leaving the city/county without approval: non-compliant.

## Questions for legal review

1. **Scope of Article 82's reference to Article 79 procedure**: Article 79 was written for commutation; how do “true repentance or meritorious service” and the commutation recommendation translate into a parole recommendation and Article 81's substantive parole conditions?
2. **Calculation of the Article 83 probation period**: how to deduct pre-trial custody from the “unserved fixed-term sentence” and calculate the term after commutation; how the ten-year life-parole period interacts with subsequent commutation.
3. **Article 84 duties and revocation**: how the four duties interact with community correction and revocation under Article 86; scope of leave/move approval and consequences of breach.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 80 and 82–84 on given facts; rulings, recommendations, hearings, execution, dates and compliance are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.Sentencing.ParoleProcedure` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/ParoleProcedure.lean --check-downstream` kills 16/16 exhaustive mutants (0 survived).
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-parole-procedure.json`](../../../../data/semantic_coverage/criminal-parole-procedure.json).
