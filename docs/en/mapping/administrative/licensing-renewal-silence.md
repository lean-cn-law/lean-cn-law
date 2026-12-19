## Administrative Licensing Law Art. 50(2) and Art. 70(1): effect of deemed renewal and its interaction with cancellation (`CnLaw/Semantics/Administrative/Licensing/RenewalSilence.lean`)

Corpus source (`lexifina/china-law@8cfb75cf`, national skeleton `cn_04_043`, as amended 2019-04-23):

- Art. 50(2): the agency "shall decide whether to grant renewal before the licence expires; **if no decision is made within that period, renewal is deemed granted**".
- Art. 70(1): where "the licence expires without renewal", the agency shall carry out cancellation.

The module connects the two provisions. It does not decide whether renewal should have been granted in any case, and does not cover the 30-day application window in Art. 50(1), which already has a proof (`licensing_art50_short_permit_deadline_before_grant`).

| Provision / purpose | Lean symbols | Theorems |
|---|---|---|
| Art. 50(2): failure to decide and an express grant have the same effect; an express refusal does not | `Decision`, `deemedGranted`, `art50p2Model` | `deemed_iff` |
| Art. 70(1): cancellation requires both expiry and non-renewal | `cancellationDue`, `art70p1Model` | — |
| Link 1: after a deemed renewal, the Art. 70(1) condition does not hold | `deemedGranted`, `cancellationDue` | `deemed_grant_blocks_cancellation` |
| Link 2: once expired, only an express refusal falls under Art. 70(1) | `deemedGranted`, `cancellationDue` | `cancellation_iff_refused`, `refusal_triggers_cancellation` |
| Period after a deemed renewal: the text states none; two candidate readings are stated side by side ("continue the remaining term" vs "recompute the original term") | `continuedExpiryRemainder`, `continuedExpiryFullTerm` | `period_readings_disagree`, `period_readings_witness`, `period_readings_disagree_on_used` |
| Both period candidates are marked `unverified` and do not enter the current rule set | `remainderCandidate`, `fullTermCandidate`, `periodCandidatesModel` | `period_candidates_pending` |

**Why "deemed granted" is not the end of the analysis**: the paragraph settles whether the licence continues, but not until when.
Continuing the remaining term and recomputing the original term give different expiry dates once a positive number of days has been used
(example: original expiry day 100, original term 30 days, 20 days used — 110 versus 130).
This is not an arithmetic defect but an unstated computation rule; the module states both readings and does not choose.

**Scope boundaries**: `decided` and `granted` in `Decision` are externally verified facts about whether a decision was made before expiry and what it was;
`deemedGranted` expresses only the statutory fiction. The module does not decide whether a missed deadline creates separate procedural liability, whether a new certificate must be issued, and does not touch Art. 8 compensation or the other five items of Art. 70.
It does not characterise the phenomenon as `legislativeDefect`, `interpretiveGap` or `constructiveLeave`; that is left to legal review.

## Duplication and coverage

- `Licensing/Intake.lean` covers Art. 32(1) and Art. 82 (application intake and supplementation deadlines); it does not overlap Arts. 50 and 70.
- `Licensing/LicenseRevocation.lean` and `LicenseWithdrawal.lean` cover Art. 69 revocation and Art. 8 withdrawal; neither touches the renewal fiction or the cancellation link.
- `NationalAudit/Administrative.lean`'s `licensing_art50_short_permit_deadline_before_grant` (lead `e9757eca06f3`) proves only that the Art. 50(1) 30-day application deadline can fall before the grant date when validity is under 30 days; that is a different proposition from the Art. 50(2) fiction and the Art. 70 cancellation.
- No other ledger entry targets Art. 50(2) or Art. 70(1).
- `data/semantic_coverage/baseline.json` previously registered only Art. 32 of this Law; this topic adds Arts. 50 and 70.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Licensing/RenewalSilence.lean
python scripts/semantic_coverage.py --law-id cn_04_043
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
