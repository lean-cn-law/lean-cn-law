## Securities Law: information disclosure — quality, reports, major events and liability (`CnLaw/Semantics/CivilCommercial/Securities/SecuritiesDisclosure.lean`)

Module `CnLaw.Semantics.CivilCommercial.Securities.SecuritiesDisclosure`, namespace `CnLaw.Semantics.SecuritiesDisclosure`.

Source: `corpus/securities_law.md`, Articles 78–87 (second amendment of 2019-12-28, in force 2020-03-01). The module checks disclosure quality, reporting deadlines, major-event thresholds, written confirmations, disclosure channels and liability structures from Boolean or integer facts.

For Article 82(4), the trigger is the disjunction “unable to guarantee truthfulness, accuracy or completeness, or has an objection.” Before calling `objectionDisclosed` or `directDisclosureApplicationAllowed`, construct the shared fact with `unableToGuaranteeOrObjection unableToGuarantee hasObjection`. Both inability alone and objection alone therefore trigger the paragraph; neither fact triggers neither result. `art82p4_trigger_groups` checks all three trigger groups under issuer refusal and normal disclosure.

| Provision | Executable definitions | Theorems and boundary examples |
|---|---|---|
| Art. 78(2): truthful, accurate, complete, concise, clear and understandable disclosure | `DisclosureQuality`, `disclosureQualityOk` | `disclosureQualityOk_iff`, `disclosureQuality_false_record` |
| Art. 78(3): simultaneous domestic disclosure for dual domestic/foreign offerings or trading | `simultaneousDomesticDisclosure` | `simultaneousDomesticDisclosure_iff` |
| Art. 79: four-month annual report, two-month interim report and annual audit | `annualReportTimely`, `interimReportTimely`, `annualReportAudited` | `annualReportTimely_iff`, `annual_report_4_month_boundary`, `interimReportTimely_iff`, `interim_report_2_month_boundary`, `annualReportAudited_iff` |
| Art. 80: major-event reporting and asset/director-supervisor change thresholds | `temporaryReportRequired`, `majorAssetTransaction`, `majorAssetEncumbrance`, `directorChangeDisclosureThreshold`, `controllerNotifyDuty` | `temporaryReportRequired_iff`, `majorAssetTransaction_iff`, `majorAsset_30_percent_boundary`, `majorAssetEncumbrance_iff`, `directorChangeDisclosureThreshold_iff`, `directorChange_zero_supervisors_no_change_false`, `directorChangeDisclosureThreshold_boundaries`, `directorChange_supervisor_branch_zero_false`, `controllerNotifyDuty_iff` |
| Arts. 80, 81: statutory major-event enumerations | `art80EventNames`, `art81EventNames` | `art80EventCount`, `art81EventCount` |
| Art. 81: corporate-bond major events and 20%/10% net-asset thresholds | `borrowingOrGuaranteeThreshold`, `waiverThreshold`, `majorLossThreshold`, `bondMajorEventReportRequired` | `borrowingOrGuaranteeThreshold_iff`, `borrowing_20_percent_boundary`, `waiverThreshold_iff`, `majorLossThreshold_iff`, `majorLoss_10_percent_boundary`, `bondMajorEventReportRequired_iff` |
| Art. 82(1), (2): written confirmations and supervisory-board/supervisor signatures | `confirmationSigned`, `boardAndSupervisorConfirm` | `confirmationSigned_iff`, `boardAndSupervisorConfirm_iff` |
| Art. 82(4): inability or objection triggers the opinion procedure; issuer refusal permits a direct application | `unableToGuaranteeOrObjection`, `objectionDisclosed`, `directDisclosureApplicationAllowed` | `unableToGuaranteeOrObjection_iff`, `objectionDisclosed_iff`, `directDisclosureApplicationAllowed_iff`, `art82p4_trigger_groups` |
| Art. 83: equal disclosure to all investors and no advance leak | `equalAccessDisclosure`, `advanceRecipientConfidential` | `equalAccessDisclosure_iff`, `advanceRecipientConfidential_iff` |
| Art. 84: voluntary-disclosure limits, public-commitment disclosure and commitment-breach liability | `voluntaryDisclosurePermitted`, `publicCommitmentDisclosed`, `commitmentBreachLiability` | `voluntaryDisclosurePermitted_iff`, `publicCommitmentDisclosed_iff`, `commitmentBreachLiability_iff` |
| Art. 85: disclosure violation, loss, no-fault defence and liable-party enumeration | `disclosureViolation`, `jointDisclosureLiability`, `DisclosureLiableParty`, `disclosureLiabilityAttaches`, `disclosureLiableParties` | `disclosureViolation_iff`, `jointDisclosureLiability_iff`, `no_fault_defence`, `disclosureLiabilityAttaches_total`, `disclosureLiablePartyCount`, `disclosureLiablePartyComplete` |
| Art. 86: venue website, qualified media and two placement locations | `disclosureChannelLawful` | `disclosureChannelLawful_iff`, `missing_channel_fails` |
| Art. 87: securities-venue disclosure supervision | `exchangeDisclosureSupervision` | `exchangeDisclosureSupervision_iff` |

The models decide only the listed condition combinations. Office holding, document category, evidence, scope, sufficiency of reasons, fault, causation and damages remain external findings.
