## Administrative Compulsion Law Art. 18(9) and Art. 24(1): the delivery deadlock when the party is absent (`CnLaw/Semantics/Administrative/Enforcement/SeizureDelivery.lean`)

Corpus source (`lexifina/china-law@8cfb75cf`, national skeleton `cn_04_057`, in force 2012-01-01):

- Art. 18(4): "notify the party to be present";
- Art. 18(8): "the on-site record shall be signed or sealed by the party and the enforcement officers; if the party refuses, that fact shall be noted in the record";
- Art. 18(9): "if the party is not present, invite a witness, and the witness and the enforcement officers shall sign or seal the on-site record";
- Art. 24(1): the agency "shall follow the procedure in Art. 18, prepare and **deliver on the spot** the seizure/attachment decision and inventory";
- Art. 24(3): "the inventory is made in duplicate, kept respectively by the party and the agency".

Art. 18(9) expressly presupposes that the party may be absent; Art. 24(1) and (3) name the party as the recipient and require the party to keep one copy.
This module verifies only that seam. It does not decide whether a seizure should have been made, whether a witness was qualified, whether the record is truthful, and does not cover the Art. 25 time limit or the Art. 28 release.

| Provision / purpose | Lean symbols | Theorems |
|---|---|---|
| Art. 18(4), (7), (8), (9): when present, check the party's signature or a noted refusal; when absent, check the witness's presence and signature; the branches are exclusive | `Attendance`, `attendances`, `attendancesMapping`, `Scene`, `art18Compliant` | `art18_absent_witness`, `art18_present_signed_or_noted` |
| Literal reading of Art. 24(1), (3): the recipient is the party, so presence is a precondition; one copy each | `literalComplete`, `literalModel` | `absent_literal_deadlock`, `no_absent_literal_completion` |
| Systematic reading: Art. 24(1) requires the Art. 18 procedure, so delivery follows the absence route in Art. 18(9) — receipt by the witness or leaving at the premises, with the party's copy retained by the agency | `systematicComplete`, `systematicModel`, `witnessScene` | `witness_scene_completes` |
| The literal reading is not vacuously unsatisfiable: when the party is present there is a scene meeting both Art. 18 and the literal Art. 24 conditions | `literalComplete` | `literal_satisfiable_when_present` |
| The two readings disagree on the same domain (party absent and Art. 18 compliant) and agree when the party is present | `DisagreeOn`, `literalComplete`, `systematicComplete` | `readings_disagree_on_absence`, `readings_agree_when_present` |
| Candidate fix: removing the party-only restriction on the recipient and letting the agency retain the party's copy lets the absence case complete | `systematicComplete` | `patch_removes_deadlock` |
| Both candidate readings (literal, systematic) are marked `unverified` and do not enter the current rule set | `literalCandidate`, `systematicCandidate`, `deliveryCandidatesModel` | `candidates_pending` |

**Why general service rules do not close the gap**: Art. 38 of this Law provides direct service, with the Civil Procedure Law as fallback, only for the **compulsory enforcement** demand notice and enforcement decision.
Art. 24 says "deliver on the spot", and Art. 31 uses a different formulation for freezing decisions ("deliver to the party within three days"), so the legislature distinguished "on the spot" from "within a period".
The text of this Law sets no substitute service or leaving-at-premises rule for the seizure decision.

**Scope boundaries**: `deliveredToParty` in `Scene` records only whether the recipient was the party in person, and `copiesToParty`/`copiesToAgency` only record how many copies each side kept.
"Receipt by the witness" and "leaving at the premises" are not statutory wording; they appear only in `systematicModel`'s `conclusion` and `scopeNote` as a candidate systematic reading, and do not stand in for current law.
`literalModel` records an explicit `assumptions` entry that "deliver to the party" requires the party to be present to receive, so a reviewer can test that premise.
The module does not characterise the phenomenon as `legislativeDefect`, `interpretiveGap` or `constructiveLeave`; that is left to legal review.

## Duplication and coverage

- Ledger entries `7f8dabcd0186` and `924d7395c5c3` are two machine descriptions of the same lead (Administrative Compulsion Law Arts. 18 and 24, both `has_lean_proof: false`). This module is the first formalisation of that lead.
- The three existing modules under `CnLaw/Semantics/Administrative/Enforcement/` cover Arts. 19–20 (emergency on-the-spot measures), Arts. 39–40 (suspension) and Arts. 50–52, 69 (substitute performance); none covers the Art. 18/24 delivery procedure.
- Ledger entry `2735073bec5c` (Art. 65(2), "causing transfer") is a different issue and is not touched here.
- The `AdministrativePenalty/*` modules cover the Administrative Penalty Law; this module covers the Administrative Compulsion Law.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/Enforcement/SeizureDelivery.lean
python scripts/semantic_coverage.py --law-id cn_04_057
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
