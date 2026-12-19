## Military Facilities Protection Law Article 36(2): no total time limit on re-consultation rounds (`CnLaw/Semantics/Administrative/MilitaryFacilities/ConsultationTimeline.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, Military Facilities Protection Law, national skeleton `cn_04_016`, in force 1 August 2021), Article 36:

- Paragraph 1: planning and projects that may affect the protection of military facilities require written consultation of the relevant military organ.
- Paragraph 2: the approving department reviews whether consultation occurred; missing consultation must be supplemented; **where a change to the project during approval may affect the protection of military facilities, the military organ must be consulted again**.
- Paragraph 3: the military organ replies in writing within thirty days of receiving the request; where it must consult a superior organ or conduct survey, measurement or testing, the reply may be extended, but usually not beyond ninety days.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Paragraph 3: each round allows at least thirty days | `minRoundDays`, `minRoundModel` | — |
| Paragraph 2: one initial round, one supplement round if consultation was missed, one more for each change during approval, with no limit on the number of changes | `ReconsultTrace`, `rounds`, `roundsModel` | — |
| A supplement round counts the same as an initial round | `rounds` | `supplement_equals_initial` |
| The number of rounds strictly increases with the number of content changes | `rounds` | `rounds_strict_mono` |
| With a fixed positive number of days per round, more rounds strictly increase total time | `totalDays` | `totalDays_strict_mono` |
| With at least thirty days per round, total time is at least thirty times the number of rounds | `totalDays`, `minRoundDays` | `total_ge_thirty_per_round` |
| For any total cap there is a number of rounds exceeding it: the text sets no total limit | `totalDays`, `rounds` | `no_total_cap` |
| Three rounds of thirty days reach ninety days, exactly the single-round "usual" cap; four exceed it | `totalDays` | `three_rounds_reach_single_cap` |

**Structure**: paragraph 2 ties re-consultation to a change of content but limits neither the number of changes nor any total time for the approval. Paragraph 3 constrains only a single round; the thirty-day base, the ninety-day "usual" cap and the external exception for going beyond ninety days all apply per round. The result is a limit per round and no total limit across rounds: three rounds of thirty days reach ninety, exactly the single-round cap, and four already exceed it. The topic checks this time structure only; it does not judge whether repeated changes are reasonable in a given case and does not characterise defence-security re-review as a defect.

**Model boundary**: each round is counted at no fewer than thirty days, ignoring extensions and exceptions; dates are integer day numbers on one time base, with no calendar conversion.

## Overlap and coverage

- Open pull request #2019 (`MilitaryFacilities/ProtectionAndApprovals.lean`) already covers Article 36(2)–(3): the thirty-day base, the ninety-day "usual" cap, the external exception for exceeding ninety days (`art36ReplyDeadlineDays`, `art36ReplyTimely`) and the approval gate (`art36ApprovalGateStatus`), including the 30/31 and 90/91 day boundaries. This topic does not repeat them and adds only the uncovered point: no total limit across rounds.
- The unified defect ledger has no entry on Article 36 multi-round timing.
- `data/semantic_coverage` gains Article 36 here; combined with #2019 the article is fully covered.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/MilitaryFacilities/ConsultationTimeline.lean
python scripts/semantic_coverage.py --law-id cn_04_016
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
