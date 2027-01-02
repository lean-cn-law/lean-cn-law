## Maritime Law — contracts of carriage of goods by sea: carrier's period of responsibility, dual-track limits, and aggregate cap

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoCarriage`.

This batch lands `MaritimeCargoCarriage.lean`, covering the first three sections of Chapter IV
(Articles 43 to 72, 30 articles). Sections 4 to 8 (transport documents, electronic records,
delivery, modification and rescission, multimodal transport) belong to `MaritimeCargoDocuments`.
The module has 70 theorems and reuses `sdrToRmbFen` and `periodElapsed`
from `MaritimeCore` without rebuilding conversion or period algebra.

### Article 57: dual-track limit and the breakpoint

Paragraph 1 writes the limit as two tracks: 666.67 units of account per package (or other
freight unit), or 2 units of account per kilogram of gross weight, whichever is higher. Units
of account are recorded as integers in hundredths of a unit (0.01 SDR): `centiSdrPerPiece = 66667`,
`centiSdrPerKg = 200`; `pieceTrack = 66667 × pieces`, `weightTrack = 200 × grossKg`, and
`cargoLimit = max (pieceTrack) (weightTrack)`.

`cargo_limit_is_max_of_two_tracks` and `cargo_limit_is_one_of_two_tracks` (the limit is exactly
one of the two tracks, never a compromise), with `cargo_limit_monotone_pieces` and
`cargo_limit_monotone_weight`, give the structure. `cargo_limit_rmb_monotone` connects the
conversion to Article 306 (reusing `sdrToRmbFen`, then dividing by 100 and truncating to fen).

**Breakpoint**: `cargo_limit_scales_with_pieces` factors out the piece count: with n pieces of
d kg each, `cargoLimit n (n*d) = n × cargoLimitPerPiece d` (auxiliary lemma `max_mul_right`).

- `density_cutoff_piece_wins`: `d ≤ 333` implies `cargoLimitPerPiece d = 66667`;
- `density_cutoff_weight_wins`: `334 ≤ d` implies `cargoLimitPerPiece d = 200 × d`;
- `density_breakpoint_exact`: `cargoLimitPerPiece 333 = 66667`, `cargoLimitPerPiece 334 = 66800`,
  and the value strictly increases.

Solving `200·d = 66667` gives d = 333.335; on integer kilograms the breakpoint falls between
333 and 334 — 333 kg per piece or less makes the per-piece track higher, 334 kg or more makes
the per-kilogram track higher, independent of the number of pieces.

**Container piece count (paragraph 2)**: `containerPieces declaredInBill declaredPieces` takes
the declared count when declared (`container_declared_pieces_counted`) and 1 otherwise
(`container_undeclared_is_one_piece`). `container_declaration_sensitivity` is a discrete
counterexample: one container of 500 pieces × 10 kg (5000 kg) yields `max(66667, 1000000) =
1000000` when undeclared but `max(33333500, 1000000) = 33333500` when declared — a 33-fold
difference. Paragraph 3 is reflected by `undeclared_container_plus_appliance_two_units`: when
the count is undeclared and the appliance is not provided by the carrier, the goods count as
one piece and the appliance itself as another, two in total.

**Proviso**: `declaredValueOverride` models the declared nature and value displacing the
statutory limit (`declared_value_overrides_limit`, `no_declaration_uses_default_limit`).

### Article 65: aggregate ceiling and the order of composition

Article 65 states only a ceiling: the total compensation claimed against the carrier, the
actual carrier and their servants or agents may not exceed the limit of Article 57 or 58. It is
a cap on the claimants' side and coexists with the joint liability of Article 64 on the
liability-bearer side. Two orders of composition are modelled side by side:

- `totalCapLast` (statutory reading): each claimant is first limited to `min c cap`, then the
  aggregate is capped: `min cap (Σ min c cap)`;
- `totalCapFirst` (comparison reading): the aggregate claim is first capped to
  `min cap claims.sum`, and then each claimant takes `min` with that capped amount.

`total_cap_last_respects_cap` (A ≤ cap) and `total_cap_last_le_cap_first` (A ≤ B) give the
general relation; `cap_order_matters` gives the strict counterexample: with limit L > 0 and two
claimants claiming L each, A = L and B = 2L — **only A satisfies the Article 65 ceiling**. The
auxiliary lemmas `min_step`, `mem_le_sum`, `first_cap_map_eq` and `cap_first_eq` close the
simplification of B.

**Interpretive gap**: Article 65 does not say how the ceiling is allocated among several
claimants (no pro-rata rule). `splitWithinCap` splits the cap arbitrarily to the first
claimant; `cap_does_not_determine_allocation` proves that (0, cap) and (cap, 0), which both
respect the ceiling, are different allocations — the provision does not determine a unique
allocation. Registered as an `interpretiveGap`, not a legislative defect. Article 66 is carried
by `recourse_does_not_raise_external_cap`: internal recourse does not change the external cap.

### Article 47: period of responsibility, and the exemption structure of Article 52

`Packing` splits containerised and non-containerised carriage; `liabilityPeriod` gives the
endpoints: containerised "receipt → delivery" (`container_period_from_receipt_to_delivery`),
non-containerised "loading → discharge" (`noncontainer_period_from_loading_to_discharge`).
`inLiabilityPeriod` tests membership (both endpoints inclusive). Discrete counterexample
`period_depends_on_packing`: with receipt 0, loading 10, delivery 20, discharge 30, the time
point 5 before loading is inside the containerised period and outside the non-containerised
one. Paragraph 2 is `periodWithAgreement`: an agreement may extend the non-containerised period
to "receipt → delivery" (`agreement_expands_noncontainer`).

The twelve exemptions of Article 52(1) are enumerated by `ExemptCause`, listed in `exemptCauses`,
and `exemption_list_has_twelve` proves there are exactly twelve. Paragraph 2: `exemptIn` applies
all twelve to international carriage and removes items 1 and 2 for domestic carriage
(`nautical_fault_and_fire_exempt_abroad_only`); the other ten apply to both
(`remaining_ten_causes_exempt_in_both`). Paragraph 3: `burdenOnCarrier` places the burden on
the carrier except for fire (`carrier_bears_burden_except_fire`, `fire_burden_not_on_carrier`).

**Is the exemption list closed?** `twelfthCatchall` models item 12 as a general no-fault clause
("other causes not due to the fault of ..."), with `twelfth_catchall_requires_no_fault`. The
text contains no open catch-all of the "other causes provided by laws and administrative
regulations" kind — the list is closed in number (twelve items) and half-open in substance
through the no-fault standard. Item 1 (nautical fault) lists only the fault of servants and
contains no proviso for the carrier's own fault, while item 2 (fire) has one.
`only_fire_has_carrier_fault_exception` proves this asymmetry;
`fire_exemption_lost_on_carrier_fault` gives the consequence when the fire stems from the
carrier's own fault.

Articles 48 to 51 are carried by `dueDiligenceRequired` (domestic voyage duty),
`deviationExcused` (reasonable deviation), `delayEstablished` (explicit deadline
internationally, reasonable period domestically), and `deemedLost` (the 60-day deemed loss,
reusing `periodElapsed`). Article 53's double proof for live animals
(`live_animal_exemption_requires_both_proofs`), Article 54's three channels for deck carriage
and the bill-of-lading requirement (`deck_carriage_lawful_iff`,
`deck_exemption_requires_lawful_deck_carriage`,
`deck_agreement_without_bill_not_against_good_faith`), Article 55's mixed causes
(`mixed_cause_limited_to_liable_share`), and Article 56's actual value and saved costs
(`actual_value_two_valued`, `indemnity_never_exceeds_actual_value`) are all in the module.

Articles 59 to 66 are carried by `chapterDefenceApplies` (contract or tort, party or non-party),
`servantDefence` (within the scope of employment), `limitAvailable` / `compensationWithLimit`
(Article 60 strips the limit, with the strict counterexample
`liability_limit_stripping_changes_outcome`), `segmentExemptionEnforceable` (segment exemption
requires the bill of lading), `chapterDutyApplies` (applies to the actual carrier),
`specialAgreementBindsActualCarrier` (written consent), and `jointLiability`. Articles 67 to 72
cover the shipper's duties: `shipperDeliveryDuty`, `shipperMisstatementLiable`,
`dangerNoticeComplete`, `dangerDisposalRight`, `consentedCargoStillDisposable`,
`gaSharingSurvivesDangerDisposal`, `freightOwedByConsignee`, and `shipperLiableForCarrierLoss`.

### Key theorem index

| Section | Theorems |
|---|---|
| Article 57: dual-track limit and the breakpoint | `cargo_limit_is_max_of_two_tracks`, `cargo_limit_is_one_of_two_tracks`, `cargo_limit_monotone_pieces`, `cargo_limit_monotone_weight`, `cargo_limit_rmb_monotone`, `cargo_limit_scales_with_pieces`, `max_mul_right`, `density_cutoff_piece_wins`, `density_cutoff_weight_wins`, `density_breakpoint_exact`, `container_declared_pieces_counted`, `container_undeclared_is_one_piece`, `container_declaration_sensitivity`, `undeclared_container_plus_appliance_two_units`, `declared_value_overrides_limit`, `no_declaration_uses_default_limit` |
| Article 65: aggregate ceiling and the order of composition | `total_cap_last_respects_cap`, `total_cap_last_le_cap_first`, `cap_order_matters`, `min_step`, `mem_le_sum`, `first_cap_map_eq`, `cap_first_eq`, `cap_does_not_determine_allocation`, `recourse_does_not_raise_external_cap` |
| Article 47: period of responsibility, and the exemption structure of Article 52 | `container_period_from_receipt_to_delivery`, `noncontainer_period_from_loading_to_discharge`, `period_depends_on_packing`, `agreement_expands_noncontainer`, `exemption_list_has_twelve`, `nautical_fault_and_fire_exempt_abroad_only`, `remaining_ten_causes_exempt_in_both`, `carrier_bears_burden_except_fire`, `fire_burden_not_on_carrier`, `twelfth_catchall_requires_no_fault`, `only_fire_has_carrier_fault_exception`, `fire_exemption_lost_on_carrier_fault`, `live_animal_exemption_requires_both_proofs`, `deck_carriage_lawful_iff`, `deck_exemption_requires_lawful_deck_carriage`, `deck_agreement_without_bill_not_against_good_faith`, `mixed_cause_limited_to_liable_share`, `actual_value_two_valued`, `indemnity_never_exceeds_actual_value`, `liability_limit_stripping_changes_outcome` |

### Legal sources and model registration

| Module | Source id | Edition | Registered articles | Theorems |
|---|---|---|---|---|
| `MaritimeCargoCarriage.lean` | `maritime_law` | 2025-10-28 | Articles 43 to 72 (30 articles) | 70 |

The primary source is Article 57 (`statuteText`); the other 29 articles are registered in
`supporting` (`statuteText43` to `statuteText72`, verbatim from `corpus/maritime_law.md`).
`moduleJudgments` registers 59 substantive judgments, and the model value of `statuteModel` is
that tuple, so sources and judgments close over one dependency closure.

### What is not modelled

The behavioural standards of Articles 48 to 50 ("due diligence", "properly and carefully",
"reasonable") do not enter the quantitative model and are external facts. Limitation of
liability, maritime liens and ship liens, transfer of bills of lading, electronic records,
delivery procedures, and multimodal segment liability belong to other modules
(`MaritimeLiabilityLimitation`, `MaritimeShipSecurity`, `MaritimeCargoDocuments`, etc.). The
missing allocation rule of Article 65 is registered as an interpretive gap to be filled by a
judicial or administrative interpretation.
