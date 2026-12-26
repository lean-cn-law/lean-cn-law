## Maritime Law — carriage of goods by sea: transport documents, delivery, rescission, and multimodal transport

Module `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments`, namespace `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCargoDocuments`.

This batch lands `MaritimeCargoDocuments.lean`, covering sections 4 to 8 of Chapter IV
(Articles 73 to 104, 32 articles, including the electronic transport records section).
The module has 136 theorems and reuses `MaritimeCore.periodElapsed` (delivery notice
windows and the auction period for liened goods) and `MaritimeCargoCarriage.cargoLimit`
(the Chapter's dual-track limit when the multimodal segment cannot be determined).

### Transport documents (Articles 73 to 81)

**Article 73** — the issuance duty `billIssueDuty` requires the carrier to have received or
loaded the goods and the shipper to have requested the bill
(`bill_issue_requires_request_and_receipt_or_loading`). `BillSigner` has three cases
(carrier, authorised person, master); `signerBindsCarrier` is true for all
(`all_bill_signers_bind_carrier`), and `master_signature_equals_carrier_signature` treats
the master's signature as the carrier's.

**Article 74** — `billItems` lists eleven items and `bill_items_are_eleven` proves
`billItems.length = 11`. Item (8) is added only for multimodal bills:
`requiredBillItemCount true = 11` and `requiredBillItemCount false = 10`
(`multimodal_bill_has_eleven_required_items`, `general_bill_has_ten_required_items`).
Paragraph 2 severs omissions from the nature of the bill: `billNatureOk` looks only at
whether Article 44(7)'s definition is met, and `bill_valid_even_when_items_missing` shows
a bill with missing items remains valid while `bill_invalid_when_definition_not_met` shows
completeness cannot cure a failure of the definition. **Conclusion: the enumeration is
closed at eleven items (ten for an ordinary bill) but open as to validity — an omission
does not affect the nature of the bill.**

**Article 75** — `annotatedStage`: a received-for-shipment bill annotated with the vessel
name and loading date is deemed a shipped bill (`annotated_received_bill_is_shipped_bill`,
`unannotated_received_bill_stays_received`).

**Articles 76 to 78** — reservations and evidence: `reservationGrounds` has four grounds
(`reservation_grounds_are_four`). `contraryEvidenceAdmitted` is
"lawful reservation or non-good-faith third party"; a bare bill blocks contrary evidence
against a good-faith third party
(`bare_bill_blocks_contrary_evidence_against_good_faith_third_party`) while a lawful
reservation unlocks it (`reservation_admits_contrary_evidence_against_good_faith_third_party`).
Article 77: `apparentConditionDeemedGood` deems the apparent condition good absent an
annotation (`no_apparent_annotation_deems_goods_good`). Article 78: `billIsPrimaFacie`
makes an unreserved bill prima facie evidence (`unreserved_bill_is_prima_facie`).

**Article 79** — `relationSource`: where a bill is issued, the carrier's rights and duties
against the consignee and bill holder follow the bill
(`bill_governs_relations_when_issued`); where no bill is issued, the chapter applies
(`chapter_governs_relations_when_no_bill`). Paragraph 2: `loadingChargeOwedByConsignee` is
true only when the bill expressly so states
(`consignee_loading_charge_not_owed_without_bill_statement`).

**Articles 80 and 81** — transfer: `transferMode` distinguishes a straight bill (not
transferable), an order bill (transferable by endorsement), and a bearer bill (transferable
without endorsement) (`straight_bill_not_transferable`, `order_bill_transfer_by_endorsement`,
`bearer_bill_transfer_without_endorsement`); `billTransferable` mirrors this and
`otherTransportDocumentTransferable = false` records Article 81's non-transferability of
other documents.

### Electronic transport records (Articles 82 to 86)

Article 82: `electronicRecordValid` shows electronic form alone does not negate validity
(`electronic_form_alone_does_not_negate_validity`; validity depends only on statutory
conditions). Article 83: `eRecordUseAllowed` requires consensus
(`e_record_use_requires_consensus`). Article 84: `eRecordRequirements` has four requirements
(`e_record_has_four_requirements`) and `eRecordMeetsRequirements` is their conjunction
(`e_record_requirements_are_conjunctive`). Article 85: `negotiableExtraRequirements`
requires transferability information, a transfer procedure, and reliable control
(`negotiable_record_needs_three_extras`). Article 86: `conversionAllowed` requires the
consensus of carrier, shipper, and document holder plus explanatory information and
consistent content (`conversion_requires_consensus_annotation_and_consistency`);
`conversionPreservesRights` and `originalInvalidAfterConversion` capture invariance of
rights and invalidation of the original.

### Delivery (Articles 87 to 95)

**Article 87** — `deliveryChannels` has five cases (`delivery_channels_are_five`);
`deliveryChannelFor` maps straight, order, and bearer bills to the named consignee, the
endorsee, and the holder, with a blank-endorsed order bill also going to the holder (four
`*_delivered_to_*` theorems).

**Article 88** — notice period: reuse of `periodElapsed`. `inNoticeWindow delivery span day`
covers days 1 to `span` after delivery; `noticeWindowElapsed delivery span day` is
`periodElapsed (delivery+1) span day`; `notice_in_window_iff` proves "inside the window iff
after delivery and not yet elapsed". `noticeSpan` is 7 days for non-container goods and 15
days for container goods; `container_notice_window_covers_noncontainer` shows the 15-day
window contains the 7-day window; boundary theorems (`notice_first_day_is_after_delivery`,
`notice_seventh_day_is_in_time`, `notice_eighth_day_is_late`,
`container_notice_fifteenth_day_in_time`, `container_notice_sixteenth_day_is_late`,
`delivery_day_itself_is_not_in_notice_window`) verify the endpoints. Paragraph 1:
`deliveryPrimaFacie` deems the goods delivered as described and sound absent written notice.
Paragraph 3: `writtenNoticeRequired` waives notice after a joint inspection or survey
(`joint_inspection_excuses_written_notice`).

**Article 89** — economic loss from delay: `delayLossNoticeInTime` reuses the same window
with 60 days (`delay_notice_sixtieth_day_is_in_time`,
`delay_notice_sixtyfirst_day_is_late`); `delayLiability` makes notice within 60 days a
precondition of liability.

**Articles 90 and 91** — inspection: `inspectionCostBearer` has the requesting party pay
first (`inspection_fee_paid_by_requester`); `inspectionRecourse` allows recovery from the
liable party; `facilitationDuty` imposes mutual facilitation.

**Article 92** — notice equivalence: `noticeEffective` is true for notice to either the
carrier or the actual carrier (`notice_to_actual_carrier_equals_notice_to_carrier`,
`either_carrier_notice_is_effective`).

**Article 93** — undelivered goods: `unclaimedCostBearer` chooses the shipper where nobody
claims the goods and the consignee where the consignee has exercised its rights but delays
or refuses delivery (two theorems).

**Article 94** — lien: `lienAllowed` requires unpaid charges and no adequate security;
`freightLienAllowed` adds the freight-prepaid exception (no lien for unpaid freight when
the document states prepaid, unless the consignee is the shipper), with
`prepaid_freight_blocks_lien_when_consignee_not_shipper` and
`prepaid_freight_lien_exception_when_consignee_is_shipper`; a prepaid statement does not
block a lien for other charges.

**Article 95** — auction and proceeds: `lienAuctionEligible` is true when 60 days have
elapsed from the day after arrival with no claim, or the goods are perishable, or costs may
exceed value; four boundary/early-auction theorems fix the cases. The three distribution
functions `proceedsToCreditors`, `proceedsToShipper`, and `shortfallFromShipper` satisfy
`proceeds_split_conserves_auction_total`; the insufficient, surplus, and recourse cases are
`shipper_receives_nothing_when_proceeds_insufficient`,
`shipper_receives_residual_after_creditors`, and
`carrier_shortfall_equal_claims_minus_proceeds`; `unclaimedSurplusToState` approximates one
year by 12 months for escheat.

### Modification and rescission (Articles 96 to 99)

**Article 96** — `shipperInstructions` lists four requests
(`shipper_has_four_instruction_rights`); `instructionAllowed` requires the liability period
and compensation of the carrier; `carrierRefusalGrounds` has three grounds
(`carrier_has_three_refusal_grounds`); `carrierMayRefuse` requires anticipated loss and
missing security together (`anticipated_loss_without_missing_security_is_not_refusal`),
while missing documents also permit refusal (`missing_transport_document_permits_refusal`);
`refusalNoticeRequired` gives immediate notice.

**Article 97** — pre-departure shipper rescission: `shipperRescissionCharge` is half the
freight plus loading/unloading and related costs when the goods are loaded;
`rescissionCharge` lets an agreed amount prevail. `shipperHalfFreight` models "half" by
integer division; `odd_freight_half_leaves_one_unit_unspecified` exposes an
**interpretive gap**: the Article does not say how to round half of an odd number of fen.

**Article 98** — mutual rescission on no-fault impossibility: `mutualRescissionRight`,
`freightRefunded` (refund of paid freight), `mutualRescissionNoCompensation` (no damages
between the parties), and `documentReturnDuty` (return of issued transport documents).

**Article 99** — substituted discharge: `dischargeFulfilsContract` treats discharge at the
agreed port or, on no-fault impossibility, at a nearby safe port as performance
(`nearby_safe_port_discharge_deemed_performance`).

### Multimodal transport (Articles 100 to 104)

**Article 100** — `multimodalContract` requires sea carriage plus another mode
(`multimodal_contract_requires_sea_and_another_mode`, `sea_plus_road_is_multimodal`,
`sea_alone_is_not_multimodal`, `land_only_is_not_multimodal`); `multimodalOperator`
requires contracting in one's own name. **Article 101** — `multimodalPeriod` (receipt to
delivery) has the same endpoints as the container liability period in
`MaritimeCargoCarriage` (`multimodal_period_equals_container_window`) and covers the
non-container loading-to-discharge window (`multimodal_period_covers_noncontainer_window`).
**Article 102** — `operatorWholeRouteLiability` keeps external whole-route responsibility
while internal allocation binds only the segment carriers
(`internal_segment_agreement_does_not_alter_operator_liability`,
`internal_allocation_is_distinct_from_external_liability`).

**Articles 103 and 104: assembling segment limits.** `Segment` enumerates sea, road, rail,
and air; `SegmentLaw` carries each segment law's `cap` and `timeBar` (values are external
facts); `operativeCap` selects the segment law's cap when the segment is known and the
Chapter's `cargoLimit` dual-track limit when it is unknown; `operativeTimeBar` is analogous;
`multimodalRecovery = min loss applicableCap`. Theorems come in three layers:

1. Selection: `known_segment_uses_segment_law_cap`, `unknown_segment_uses_chapter_cap`,
   `unknown_segment_uses_chapter_dual_track_limit` (back to
   `max (66667 × pieces) (200 × gross kg)`), `known_segment_uses_segment_law_time_bar`,
   `unknown_segment_uses_chapter_time_bar`.
2. Allocation: `segment_cap_binds_when_below_loss`,
   `full_recovery_when_loss_within_segment_cap`, `recovery_never_exceeds_loss`,
   `recovery_never_exceeds_applicable_cap`, `unknown_segment_recovery_uses_chapter_limit`.
3. **Same goods, different segments, different limits**:
   `same_loss_different_segment_recovery` uses an example segment law (sea cap 2, road cap
   5) and the same loss 4 to obtain 2 versus 4; `unknown_segment_cap_may_fall_below_segment_cap`
   and `unknown_segment_cap_may_exceed_segment_cap` prove the Chapter fallback can be lower
   than a large segment cap and higher than a small one — there is no monotonic relation
   between the fallback and the segment limits.

**Another interpretive gap**: `consignee_refusal_shortfall_allocations_overlap` (Articles
93(2) and 95(2)) shows that where the consignee has exercised its rights but delays or
refuses delivery and auction proceeds fall short, Article 93 puts costs and risks on the
consignee while Article 95 directs the shortfall claim to the shipper; the text does not
specify which prevails. Recorded as an `interpretiveGap`, not a legislative defect.

### Key theorem index

| Section | Theorems |
|---|---|
| Transport documents (Articles 73 to 81) | `bill_issue_requires_request_and_receipt_or_loading`, `all_bill_signers_bind_carrier`, `master_signature_equals_carrier_signature`, `bill_items_are_eleven`, `multimodal_bill_has_eleven_required_items`, `general_bill_has_ten_required_items`, `bill_valid_even_when_items_missing`, `bill_invalid_when_definition_not_met`, `annotated_received_bill_is_shipped_bill`, `unannotated_received_bill_stays_received`, `reservation_grounds_are_four`, `bare_bill_blocks_contrary_evidence_against_good_faith_third_party`, `reservation_admits_contrary_evidence_against_good_faith_third_party`, `no_apparent_annotation_deems_goods_good`, `unreserved_bill_is_prima_facie`, `bill_governs_relations_when_issued`, `chapter_governs_relations_when_no_bill`, `consignee_loading_charge_not_owed_without_bill_statement`, `straight_bill_not_transferable`, `order_bill_transfer_by_endorsement`, `bearer_bill_transfer_without_endorsement` |
| Electronic transport records (Articles 82 to 86) | `electronic_form_alone_does_not_negate_validity`, `e_record_use_requires_consensus`, `e_record_has_four_requirements`, `e_record_requirements_are_conjunctive`, `negotiable_record_needs_three_extras`, `conversion_requires_consensus_annotation_and_consistency` |
| Delivery (Articles 87 to 95) | `delivery_channels_are_five`, `notice_in_window_iff`, `container_notice_window_covers_noncontainer`, `notice_first_day_is_after_delivery`, `notice_seventh_day_is_in_time`, `notice_eighth_day_is_late`, `container_notice_fifteenth_day_in_time`, `container_notice_sixteenth_day_is_late`, `delivery_day_itself_is_not_in_notice_window`, `joint_inspection_excuses_written_notice`, `delay_notice_sixtieth_day_is_in_time`, `delay_notice_sixtyfirst_day_is_late`, `inspection_fee_paid_by_requester`, `notice_to_actual_carrier_equals_notice_to_carrier`, `either_carrier_notice_is_effective`, `prepaid_freight_blocks_lien_when_consignee_not_shipper`, `prepaid_freight_lien_exception_when_consignee_is_shipper`, `proceeds_split_conserves_auction_total`, `shipper_receives_nothing_when_proceeds_insufficient`, `shipper_receives_residual_after_creditors`, `carrier_shortfall_equal_claims_minus_proceeds` |
| Modification and rescission (Articles 96 to 99) | `shipper_has_four_instruction_rights`, `carrier_has_three_refusal_grounds`, `anticipated_loss_without_missing_security_is_not_refusal`, `missing_transport_document_permits_refusal`, `odd_freight_half_leaves_one_unit_unspecified`, `nearby_safe_port_discharge_deemed_performance` |
| Multimodal transport (Articles 100 to 104) | `multimodal_contract_requires_sea_and_another_mode`, `sea_plus_road_is_multimodal`, `sea_alone_is_not_multimodal`, `land_only_is_not_multimodal`, `multimodal_period_equals_container_window`, `multimodal_period_covers_noncontainer_window`, `internal_segment_agreement_does_not_alter_operator_liability`, `internal_allocation_is_distinct_from_external_liability`, `known_segment_uses_segment_law_cap`, `unknown_segment_uses_chapter_cap`, `unknown_segment_uses_chapter_dual_track_limit`, `known_segment_uses_segment_law_time_bar`, `unknown_segment_uses_chapter_time_bar`, `segment_cap_binds_when_below_loss`, `full_recovery_when_loss_within_segment_cap`, `recovery_never_exceeds_loss`, `recovery_never_exceeds_applicable_cap`, `unknown_segment_recovery_uses_chapter_limit`, `same_loss_different_segment_recovery`, `unknown_segment_cap_may_fall_below_segment_cap`, `unknown_segment_cap_may_exceed_segment_cap`, `consignee_refusal_shortfall_allocations_overlap` |

### Sources and model registration

| Module | Source id | Edition | Articles modelled | Theorems |
|---|---|---|---|---:|
| `MaritimeCargoDocuments.lean` | `maritime_law` | 2025-10-28 | Articles 73 to 104 (32 articles) | 136 |

The primary source is Article 103 (`statuteText`); the other 31 articles are registered as
`supporting` (`statuteText73` to `statuteText102`, `statuteText104`, verbatim from
`corpus/maritime_law.md`). `moduleJudgments` registers 71 substantive judgments,
and the value of `statuteModel` is that tuple, closing sources and judgments in the same
dependency closure.

### Not modelled

Behavioural standards ("reasonable", "timely", "objective conditions", "perishable") and
factual findings remain external facts. The numeric segment limits and time bars are inputs
through `SegmentLaw`; `exampleLaw` and `largeLaw` only illustrate structural differences and
do not assert legal values.
