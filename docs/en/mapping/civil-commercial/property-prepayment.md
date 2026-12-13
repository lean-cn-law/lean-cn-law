## Refund of prepaid property service fees after termination

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyPrepayment`
- Namespace: `CnLaw.Semantics.PropertyPrepayment`
- Law ID: `property_service_interp`
- Covered provision: Article 3

### 1. Authority and temporal scope

Article 3 of the Supreme People's Court Interpretation on
Several Issues Concerning the Application of Law in the Trial
of Property Service Disputes.

- Amending decision: Fa Shi [2020] No. 17.
- Revised version date: 2020-12-23.
- Effective date of the revised version: 2021-01-01.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/282621.html
- Repository corpus: `corpus/property_service_interp.md`.

Former Article 9 of the 2009 interpretation was amended and
renumbered as Article 3 in the 2020 revision.
This module models only the revised provision. Article 5 refers to
the initial effective date of 1 October 2009. Applicable law and
retrial exclusions must be assessed separately.
[Revised court text](https://www.smfyw.gov.cn/UpFiles/file/20220830/P020220830080431585937.pdf)

Associated primary legislation:
Civil Code of the People's Republic of China,
adopted on 2020-05-28 and effective from 2021-01-01.

Official sources:

- https://www.court.gov.cn/zixun/xiangqing/233181.html
- https://ipc.court.gov.cn/zh-cn/news/view-371.html

Article 944 concerns payment and collection of property fees.
Article 948 concerns continuation for an indefinite term.
Article 949 concerns exit, handover and the resulting fee bar.
Article 950 concerns continued services before takeover.

Effective termination, the Article 949 fee bar and preliminary
Article 950 fee eligibility are externally established inputs.
Expiry alone does not establish termination under Article 948.
Under Article 944, personal non-use does not establish non-performance.
Split periods with different service facts. Leave disputed performance
unresolved pending review. The model does not assess service quality.

### 2. S1: termination, advance payment and refund request

Neutral questions:

Have the contractual rights and obligations terminated?
Has the owner requested a refund?
Were fees actually received in advance for the disputed period?
Were the corresponding property services actually provided?

Model inputs:

- `Context.ended`: established termination.
- `Context.ownerClaim`: established owner's refund request.
- `Segment.advanceFen`: established advance allocated to the segment.
- `Segment.provided`: established actual service performance.

`Option Bool` distinguishes established truth, established
falsity and unresolved evidence.

`Option Nat` distinguishes an established amount from an
unresolved amount.

`some 0` means that no positive refund follows under the
selected route. It does not reject all other legal remedies.

`none` means unresolved evidence or invalid interval/accounting
input, rather than a final adverse judgment.

Scenario matrix:

| Terminated | Owner claim | Advance (fen) | Service | Literal result |
|---|---|---:|---|---:|
| Yes | Yes | 6000 | No | 6000 |
| No | Yes | 6000 | No | 0 |
| Yes | Yes | 0 | No | 0 |
| Yes | Yes | 1 | No | 1 |
| Yes | No | 6000 | No | 0 |
| Yes | Yes | 6000 | Yes | 0 |
| Unknown | Yes | 6000 | No | Review |
| Yes | Unknown | 6000 | No | Review |
| Yes | Yes | Unknown | No | Review |
| Yes | Yes | 6000 | Unknown | Review |

Scenarios involving a positive refund assume established
interval boundaries.

Representative theorem: `art3_unserved_refund`.

The theorem covers every positive integer-fen advance and
every established segment satisfying its premises, rather
than merely the illustrative 6000-fen amount.

Single-variable counterexamples:

1. Change termination alone from established to false.
2. Change the received advance alone to zero.
3. Change actual non-performance alone to performance.
4. Replace an established material fact with unknown evidence.

Alternative legal routes:

Non-performance before termination may support performance,
breach, termination or other restitution remedies.
Failure of the Article 3 route does not exclude those remedies.

### 3. S2: service-period partition and statutory consistency

Neutral questions:

Which periods does the advance cover?
Was service actually performed in each period?
Was post-termination service a lawful transition, or was
the former provider subject to the Article 949 fee bar?

Intervals are represented as half-open intervals `[startDay, endDay)`.

- An interval ending at termination belongs to the earlier period.
- An interval starting at termination belongs to the later period.
- A crossing interval requires partition.
- Empty and reversed intervals are invalid.
- Aggregation requires nonempty adjacent intervals and reconciliation
  of their allocated advance amounts.

Synthetic accounting example:

| Interval | Allocated advance (fen) | Service | Refund (fen) |
|---|---:|---|---:|
| [0,10) | 4000 | Yes | 0 |
| [10,20) | 6000 | No | 6000 |
| Total | 10000 | Separate assessment | 6000 |

The 4000-fen and 6000-fen amounts are externally established.
They are not derived from duration or an invented daily rate.

Article 949/950 interface:

- `bar949`: established Article 949 fee prohibition.
- `eligible950`: externally supplied preliminary Article 950 eligibility.
- `netTransitionEligibility`: eligibility after applying the fee bar.

An established Article 949 prohibition overrides preliminary
Article 950 eligibility.

Unresolved evidence of the fee bar does not establish
compliant handover.

In an ordinary lawful transition, with actual performance,
no Article 949 bar and established preliminary eligibility,
termination alone produces no positive refund under either
refund interpretation.

### 4. Interpretive questions reserved for review

#### 4.1 Actual performance with an Article 949 fee bar

Neutral question:

Where the former provider violated its exit or handover duties
but actually provided services during a prepaid period,
must the allocated advance be returned?

Interpretation A: literal Article 3 route.

`literalRefund` awards the established advance corresponding
to a period of non-performance.

Actual performance does not directly produce a positive
refund under this provision.

Interpretation B: systematic Article 3/949 route.

`integratedRefund` extends the effect of an established
Article 949 fee prohibition to advances already received,
so that advance payment cannot circumvent the prohibition.

This is an unverified interpretive candidate.
Article 949 expressly bars a payment claim; it does not
expressly establish this restitution cause of action.

Single-variable disagreement witness:

| Input | Lawful transition | Handover violation |
|---|---:|---:|
| Advance (fen) | 6000 | 6000 |
| Actual performance | Yes | Yes |
| Article 949 bar | No | Yes |
| Preliminary Article 950 eligibility | Yes | Yes |
| Net transition eligibility | Yes | No |
| Literal refund (fen) | 0 | 0 |
| Systematic refund (fen) | 0 | 6000 |

Theorem: `art949_prepaid_served_disagreement`.

Classification: candidate `interpretiveGap`, pending legal
review. It is not a confirmed legislative defect.

#### 4.2 Earlier unserved periods

Article 3 requires termination before the refund route
applies, but does not expressly delimit all refundable
service periods to dates after termination.

Interpretation A: an earlier unserved period can also be
examined when a refund is requested after termination.

Interpretation B: Article 3 directly addresses prospective
settlement, while earlier non-performance requires separate
review of breach and restitution rules.

`literalEarlierCandidate` and `prospectiveEarlierCandidate`
represent these alternatives.

`prospectiveRefund` returns an unresolved outcome for an
earlier unserved period. It does not reject every possible
refund for that period.

Theorem: `earlier_unserved_scope_disagreement`.

Both open interpretive questions use the shared
`CnLaw.Interpretation.Candidate` metadata framework.

All four candidates are marked `unverified` for these disputed questions.
The authority of the underlying text is unaffected. Each `DisagreeOn`
witness tests whether the route itself establishes a positive refund.
For the earlier period the narrow route leaves the claim open, so the
difference concerns direct support rather than a denial of relief.

### 5. Public theorem mapping

All names below belong to
`CnLaw.Semantics.PropertyPrepayment`.

| Theorem | Subject |
|---|---|
| `phase_before` | Nonempty interval ending by termination |
| `phase_after` | Nonempty interval starting at or after termination |
| `phase_crossing` | Crossing interval requires partition |
| `phase_invalid` | Empty or reversed interval |
| `art3_not_terminated` | No Article 3 refund before termination |
| `art3_missing_termination` | Unresolved termination evidence |
| `art3_no_owner_claim` | No owner's refund request |
| `art3_missing_owner_claim` | Unresolved request evidence |
| `art3_no_advance` | No positive refund without advance |
| `run_known` | Common evaluation under established inputs |
| `art3_unserved_refund` | Refund of any positive unserved advance |
| `art3_missing_advance` | Unknown advance amount |
| `art3_missing_service` | Unknown actual performance |
| `art3_missing_termination_day` | Missing temporal boundary |
| `art3_served_no_literal_refund` | No direct literal refund for served period |
| `art949_bar_prevails` | Priority of Article 949 fee bar |
| `art950_no_bar_preserves_input` | External eligibility preserved without bar |
| `transition_missing_bar` | Unknown bar does not establish compliance |
| `art950_normal_transition_no_refund` | No automatic refund in lawful transition |
| `art949_prepaid_served_disagreement` | Competing refund interpretations |
| `art3_unserved_independent_of_949` | Non-performance refund independent of bar |
| `art949_missing_bar_requires_review` | Review when performance is known but bar is not |
| `earlier_unserved_scope_disagreement` | Competing temporal-scope interpretations |
| `post_refund_witness` | Common post-termination facts, zero versus 6000 fen |
| `earlier_refund_witness` | Common earlier facts, 4000 fen versus unresolved |
| `combine_known` | Exact addition of known amounts |
| `combine_missing_left` | Missing first amount propagates |
| `combine_missing_right` | Missing second amount propagates |
| `split_reconciled` | Valid partition and payment reconciliation |
| `split_invalid_partition` | Invalid partition rejected |
| `split_unreconciled` | Unreconciled allocation rejected |

### 6. Published-case calibration

Supreme People's Court typical property service contract
dispute cases, published on 2025-12-08:

https://www.court.gov.cn/zixun/xiangqing/483521.html

Case 3, a property company v. He, calibrates the Article 949
bar against claims for post-termination property service fees.

It does not adjudicate a claim for a refund of advances
corresponding to an unserved period.

Second batch of Supreme People's Court typical property
dispute cases, published on 2026-12-04:

https://www.court.gov.cn/zixun/xiangqing/519391.html

Case 1 concerns unauthorized fee increases and refunds under
Article 2 of the interpretation, not Article 3.

Neither example supplies a direct Article 3 refund claim for replay.

No undisclosed advance amount or service interval is inferred
from the reported judgment. No synthetic fixture is presented
as a judgment replay.

### 7. Coverage boundaries

`CoOwnerTerminatePropertyMgmt`
covers Articles 946 and 949 and expressly excludes settlement
of Article 3 prepaid fees.

`PropertyFeeCollection` covers ordinary Article 944 collection.

This module does not register duplicate Civil Code coverage,
reimplement Article 950 eligibility, invent daily rates,
calculate damages, or decide termination procedure,
limitation periods, fee reductions or set-off.
