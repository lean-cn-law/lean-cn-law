# Norm–Semantics advisory verification

See [Discussion #1023](https://github.com/lean-cn-law/lean-cn-law/discussions/1023#discussioncomment-20342865)
and [#1641](https://github.com/lean-cn-law/lean-cn-law/issues/1641).

```sh
lake build CnLawNormVerify
python3 -B scripts/norm_verify_advisory.py
```

This is an opt-in pilot, not a required CI check. Neither Semantics nor
CnLawNational imports this target. It demonstrates explicit edition and
paragraph bindings for the current fixtures, not automatic historical version
identification. Lookup returns candidates, not an assertion of equivalence.

- **Kernel:** retain existing applicability, exception, conflict and
  three-valued factual semantics. The legal calendar is not implemented here.
- **Semantics.Shared:** expose typed bound/basis or residual information.
  The basis is supplied by a reviewed adapter. Unknown membership stays unknown.
- **NormVerify:** join the two layers by position, report unmatched or
  incomparable cases, and check witnesses on agreed bases.
- **Python:** the M3.4 scanner and this pilot share exact numeral conversion and
  boundary vocabulary. The Python bridge only proposes evidence on explicit
  source spans; Lean checks the typed comparison, not the parsing semantics.
  The shared `parse_at` parses the selected slice as supplied. The NormVerify
  entry point rejects a selection that drops an adjacent negation; this does
  not change M3.4 scanning or attempt to interpret wider sentence context.

The fixtures cover Civil Code 192 (two prohibitions at one position), Civil Code
194 (calendar months versus an explicit 180-day approximation; a separately
reviewable residual), Constitution 34 (source candidate without a manually
paired theorem), and a synthetic day-10 strict/inclusive counterexample.
No global pairing table, model call, required status check, or legal defect
finding is introduced.

## Cross-provision regression

`CnLawNormVerify.CrossProvision` links Civil Code 188(1), 188(2), and 195(1)
to the existing `CivilTimeLimits.timely_demand_restarts` theorem. The
reviewed scope covers the ordinary three-year period and its knowledge-date
origin, the twenty-year ceiling, and interruption by a timely holder demand.
It separately records that special periods, court-granted extensions, and other
grounds for interruption are not proved by this theorem. The fixture checks
candidate retrieval and a concrete capped restart with a synthetic calendar;
it does not rank the extracted rules or claim to cover either article in full.

## Acceptance matrix, revision 2

The baseline is `bdfecb13`; revision 2 adds the Art. 74 checks from `4921fa90`. Run `lake build CnLawNormVerify` to check all Lean fixtures below. Lean checks execute at build time. The table names individual declarations so a reviewer can change the input and rebuild the affected module. A passed witness establishes only the fields and cases named. The [version-by-chapter inventory](../corpus/constitution-history/COVERAGE.md) separately records historical text availability and substantive Constitution coverage.

| Family | Edition and position | Model and runnable comparison | Result and outstanding evidence |
|---|---|---|---|
| Source and edition | Constitution 2018-03-11, 62(7), and authentic 2004-03-14 counterpart | Personnel fixtures, `quoteTrial`; generic `lookup` and `Lookup.decode` | Passed for this substitution. Keeping the structured action but replacing the quote with the older text preserves action agreement and fails quote agreement. The four enacted texts and five intermediate reconstructions have different provenance. Historical Norm sets for those reconstructions are unavailable here. |
| Logic and provenance | Constitution 2018-03-11, 61 path 1, 60 extraordinary vote and 74 path 1 | `extraordinaryGround`, Congress fixtures `compareSessionGrounds` and `extensionEvidence` | Passed for both orders of the two OR operands, a same-count AND mutation and missing/extra operands. Evaluated all four valuations. Partial for the Art. 60 vote because its quotation supplies missing structured information. For 74 path 1, DeputyProtection fixtures `agrees` and `neitherRoute` compare both phases and all nine pairs of permission evidence. Reversing conditions and a De Morgan rewrite agree; a wrong granting body, lost phase restriction or reversed polarity diverges. Missing condition/quotation gives no projection. Its positive structured permission phrases alone do not establish the negative scope. Other exception structures remain untested. |
| Enumerations | Same edition, 59 path 1 and 62(10–16) | Congress `compositionAgrees`; Legislative fixtures `Listed.completeQuotes`; substantive `otherPower` | Passed for reviewed unit permutations, missing members, repeated candidate records, a missing/extra Art. 62 quote and an externally assessed residual. This does not decide arbitrary segmentation or whether an unreviewed term denotes a residual. |
| Actor and authority | Same edition, 62(4–9), 63(1–6), 67(1,4), 89(18); Legislation Law 2023-03-13, 105 path 1 | Personnel `project`; ConstitutionAuthority `identifiedPowers`; OrganizationAuthority `compareActors` | Passed for reviewed nominator, decision, removal, office lists and the distinction between actor identity and route evidence. Partial for applicability across sources; the synthetic authorization in RepresentationEvidence is bounded to its reviewed inputs. |
| Quantities and time | Constitution 2018-03-11, 60 and 64; Civil Code 2020-05-28, 194 | Congress `advanceMonths`, Legislative fixtures `vote`, Pilot `art194p2` | Partial. Reviewed inclusive and strict vote thresholds use the specified denominator; structured and quote-only inputs differ. Calendar-unit substitution, trigger changes, leap dates and working-day rules require separate evidence in each applicable comparison. |
| Consequences and terminology | Civil Code 2020-05-28, 192 paths 1 and 2; Constitution 2018-03-11, 65 path 6 | Pilot `afterExpiry` and `barDefense_not_certified_by_outcome_alone`; StandingCommitteeTerm `minorityAllocationCompliance` and fixture `allocationDuty` | Partial. Mutating the committee allocation duty to a prohibition disagrees on kind; replacing its open quantity by one seat yields no supported projection. Cross-law definitions, scoped aliases and complete effect comparisons remain unimplemented in this matrix. |
| Interpretation | Constitution 2018-03-11, 59 path 1; Electoral Law 2020-10-18, 18 | RepresentationEvidence `floorOnReviewedDay`, `meetsFloor`, `diverge` and `bindingChoices` | Passed for a conditional statutory floor and missing facts on the reviewed day. Overall appropriateness is unresolved. Opposing readings and selection by a separately supplied authority are synthetic controls. No conflict of actual legal interpretations is claimed. |

Independent reproduction of a checkpoint should report the exact revision, changed input, expected and observed verdict, and whether the tested aspect was the source binding, quotation, structured comparison or factual conclusion.
