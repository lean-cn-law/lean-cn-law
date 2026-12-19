## Administrative Reconsideration Law Articles 20 and 21: the three-layer filing period and its two ceilings (`CnLaw/Semantics/Administrative/Reconsideration/ApplicationPeriod.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, national skeleton `cn_04_036`, revised 1 September 2023, effective 1 January 2024):

- Article 20(1): an application must be filed within **60 days** of knowing or being deemed to know the administrative act; a longer period set by law is excepted.
- Article 20(3): where the agency did not disclose the right to apply, the reviewing agency and the filing period, the period runs from knowledge of those matters, but **no longer than one year from knowledge of the content of the act**.
- Article 21: applications concerning real estate are not accepted more than twenty years after the act was **made**; other applications, more than five years after it was made.

The module checks text and arithmetic only. It does not decide whether a party actually knew, whether disclosure was made, whether an obstacle exists, or what a longer statutory period provides.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Article 20(1): 60 days from knowledge of the act | `ordinaryDeadline`, `art20p1Model` | — |
| Article 21: twenty or five years from the making of the act | `absoluteDeadline`, `art21Model` | — |
| Different start points: later knowledge shifts the ordinary period but not the absolute ceiling | `ordinaryDeadline` | `starts_differ` |
| Article 20(3): start moves to knowledge of the right, capped at one year from knowledge of the content | `undisclosedDeadline`, `art20p3Model` | — |
| The one-year cap binds once knowledge of the right comes more than 305 days after knowledge of the content | `undisclosedDeadline` | `cap_binds` |
| The 60-day period binds within 305 days | `undisclosedDeadline` | `sixty_binds` |
| Boundary: both expire on day 305, the cap binds on day 306 | `undisclosedDeadline` | `cap_boundary_witness` |
| Without disclosure the last day never exceeds one year from knowledge of the content | `undisclosedDeadline` | `undisclosed_never_beyond_one_year` |
| Three layers take the earliest: ordinary period, undisclosed cap and absolute ceiling | `lastDay`, `lastDayModel` | — |
| With disclosure the one-year cap drops out | `lastDay` | `disclosed_ignores_cap` |
| A very early act and very late knowledge let Article 21 close the application | `lastDay` | `absolute_can_bind` |
| The last day never exceeds the absolute ceiling, the 60-day period when disclosed, or the cap when undisclosed | `lastDay` | `last_day_le_absolute`, `disclosed_last_day_le_sixty`, `undisclosed_last_day_le_cap` |
| Layered witness: content known on day 0, right on day 100, no real estate, no disclosure, last day 160 | `lastDay` | `layered_witness` |

**How the two ceilings interact**: the one-year cap runs from knowledge of the content; the five- or twenty-year ceiling runs from the making of the act.
Later knowledge moves the ordinary period and the one-year cap, but not the absolute ceiling. Once knowledge comes more than five years after the act (non-real-estate), Article 21 closes the application before the one-year cap would.
The text does not say whether Article 21 still applies in that case; the module proves only the arithmetic relation and takes no interpretive position, nor does it label the gap a defect, an interpretive blank or deliberate silence.

**Model boundary**: dates are integer day numbers on one time base; years are approximated as 365 days (annotated at each declaration), with no calendar conversion, no working-day rules, no suspension or interruption.

## Overlap and coverage

- `Reconsideration/ReconsiderationSummary.lean` covers Articles 36, 53–55, 62, 88 and 90 (summary procedure, panel size, deadlines); the other Reconsideration modules cover correction, fines, hearings, agreements and enforcement. None covers the filing period.
- `Findings/AdminRegsZ3Discoveries.lean` proves a hierarchy clash between 15-day periods in administrative regulations and the 60 days of Article 20(1); it uses only the 60-day figure and does not reach the one-year cap or Article 21.
- `data/semantic_coverage` previously registered only Article 78 of this law; this topic adds Articles 20 and 21.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Reconsideration/ApplicationPeriod.lean
python scripts/semantic_coverage.py --law-id cn_04_036
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
