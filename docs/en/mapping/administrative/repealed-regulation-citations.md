## Five in-force administrative regulations still cite repealed regulations

The administrative-regulation scanner decides whether a cited regulation is repealed from the
`repealed_on` field of the repeal registry. In the pinned mirror, 80 of 99 repealed regulations have
that field empty, so they are silently skipped. This topic verifies five provisions whose **citing text
is still in force while the cited regulation has been wholly repealed**.

New module `CnLaw.Semantics.Administrative.RepealedReference.CitedRepealedRegulations`,
namespace `CnLaw.Semantics.RepealedRegulationCitations`. Pinned corpus `lexifina/china-law@8cfb75cf`,
as-of date 2026-12-12.

| Citing provision (in force) | Cited repealed regulation | Repeal basis |
| --- | --- | --- |
| Urban Collective Enterprises Regulation art. 20 | Enterprise Legal Person Registration Regulation | Market Entity Registration Regulation art. 55 (2022-03-01) |
| WEEE Recovery Regulation art. 22 | Company Registration Regulation | Market Entity Registration Regulation art. 55 (2022-03-01) |
| Rule-Making Procedure Regulation art. 34 | Regulation Filing Regulation | Regulation Filing Review Regulation art. 26 (2024-11-01) |
| Financial Institution Revocation Regulation art. 34 | Measures for Banning Illegal Financial Institutions and Activities | Prevention of Illegal Fundraising Regulation art. 40 (2021-05-01) |
| Medical Malpractice Regulation art. 60(2) | Family Planning Technical Services Regulation | State Council repeal decision of 2021-09-09 |

Proofs: `collectiveEnterprise_art20_cites_repealed`, `weee_art22_cites_repealed`,
`ruleMaking_art34_cites_repealed`, `financialRevocation_art34_cites_repealed`,
`medicalMalpractice_art60_cites_repealed`, combined in `all_five_cite_repealed`;
`five_distinct_repealed_targets` shows the five citations land on five distinct regulations;
`all_five_were_valid_when_enacted` shows each citation pointed to a regulation in force at enactment.

**Difference from the renumbering topic**: no article number moved here. The failure comes from the
cited regulation being repealed as a whole, so there is no "point to another article of the same law"
fix; only redirection to the successor regulation or amendment by the issuing authority.

The model checks only two facts: the citing provision is in force, and the cited regulation was repealed
by the as-of date. It does not decide which successor regulation applies to a case, and does not
characterise the defect.

## Duplication and coverage

`results/admin_regs/faults.jsonl` holds 57 `refToInactive` entries but **none of these five**:
`build_repealed_registry` accepts only repeal entries with a non-empty `repealed_on`, while these five
regulations have both `repealed_on` and `repealed_by` empty in
`corpus/catalog/admin_regulations_lock.json` (`reconciliation_reason` is `mirror_repeal_confirmed`).
This is not a one-off: only 19 of 99 repealed administrative regulations carry a repeal date.

The existing `cross-reference-renumber` and `company-law-art146-citation` topics cover article
renumbering, which is a different failure mode.
