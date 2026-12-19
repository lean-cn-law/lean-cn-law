# Enterprise Income Tax Law, Articles 38-53 · Special Tax Adjustment and Collection: Semantic Mapping

- Law: Enterprise Income Tax Law of the PRC (`cn_05_040`).
- Edition: adopted 2007-03-16; first amended 2017-02-24; second amended 2018-12-29 (Presidential Order No. 23), current text effective 2018-12-29, 60 articles total.
- Mapped articles: 38-53 (Chapter V Withholding at Source, Chapter VI Special Tax Adjustment, Chapter VII Tax Collection Administration).
- Semantic module: `CnLaw.Semantics.Economic.CorporateIncomeTax.SpecialTaxAdjustmentAndCollection`.
- Coverage shard: `data/semantic_coverage/enterprise-income-tax-special-adjustment-collection.json`.
- Source status: the former tax-authority policy-library link and gov.cn / NPC old text links redirected to portal home pages this round; no citable online full text was obtained. Quotations follow the repository's fixed mirror `CnLawNational.N.Economic.S040` verbatim (also the CI baseline). Fadada Richee MCP was not detected and remains unavailable; no case-number recognition tool was used.
- Three-valued semantics: reuses `CnLaw.Organization.FactStatus` strong Kleene semantics (negated dominates and, established dominates or, not preserves undetermined); out-of-scope returns undetermined, never encoded as barred or permitted.

## Articles and Theorems

### Article 38
- `designatedWithholder_established_iff` — The authority to designate a withholding agent holds iff a non-resident enterprise's PRC-source construction or service income has been established.
- `designatedWithholder_negated_blocks` — Absent PRC-source income, the designation authority does not arise.
- `designatedWithholder_undetermined_stays` — When PRC-source income is undetermined, the designation authority stays undetermined.

### Article 39
- `recoveryLevy_established_iff` — The authority to recover tax from other income payers holds iff the taxpayer's failure to pay has been established.
- `recoveryLevy_negated_blocks` — Where the taxpayer has paid lawfully, the recovery authority does not arise.

### Article 40
- `withheldTaxRemittance_established_iff` — The duty to remit withheld tax within seven days and file the report holds iff both remittance and filing are established.
- `withheldTaxRemittance_negated_if_any` — Negation of either remittance or filing means the duty is not fully performed.
- `withheldTaxRemittance_undetermined_if_any` — Undetermined remittance keeps the result undetermined; established remittance makes the result follow filing.

### Article 41
- `armLengthAdjustment_established_iff` — The arm's-length adjustment authority holds iff non-arm's-length dealing and reduced taxable amount are both established.
- `armLengthAdjustment_negated_if_any` — Negation of either trigger fact defeats the adjustment authority.
- `armLengthAdjustment_undetermined_if_any` — Undetermined non-arm's-length dealing keeps the result undetermined; if established, the result follows the reduction fact.
- `costSharing_established_iff` — The duty to share joint costs on arm's-length terms holds iff joint costs arose and were shared properly.
- `costSharing_negated_if_any` — Negation of either conjunct defeats the cost-sharing duty.

### Article 42
- `advancePricingArrangement_established_iff` — An advance pricing arrangement is reached iff the enterprise proposed it and it was confirmed through consultation.
- `advancePricingArrangement_negated_if_any` — Negation of proposal or confirmation means no arrangement is reached.

### Article 43
- `relatedPartyReport_established_iff` — The duty to attach the annual related-party report holds iff an annual return is filed and related-party dealings exist.
- `relatedPartyReport_negated_if_any` — Negation of either conjunct defeats the attachment duty.
- `investigationCooperation_established_iff` — The duty to provide materials in a related-party investigation holds iff an investigation is underway and the entity is within the covered scope.
- `investigationCooperation_negated_if_any` — Negation of either conjunct defeats the cooperation duty.

### Article 44
- `taxAssessment_established_if_refusal` — Refusal to provide related-party materials triggers the tax assessment authority.
- `taxAssessment_established_if_false` — Providing false related-party materials triggers the assessment authority.
- `taxAssessment_established_if_incomplete` — Providing incomplete related-party materials triggers the assessment authority.
- `taxAssessment_negated_only_all` — Only when refusal, false and incomplete are all negated is the assessment authority not triggered.

### Article 45
- `cfcIncomeInclusion_established_iff` — CFC income is included in current revenue iff control, low effective tax, non-distribution without reasonable business need, and attributability are all established.
- `cfcIncomeInclusion_negated_if_any` — Negation of any conjunct excludes the income from inclusion.
- `cfcIncomeInclusion_undetermined_if_any` — Undetermined control keeps income inclusion undetermined.

### Article 46
- `thinCapInterestDeductionBarred_established_iff` — The bar on deducting thin-capitalization interest holds iff the debt-to-equity ratio exceeds the prescribed standard.
- `thinCapInterestDeductionBarred_negated_and_scope` — Below the standard the bar does not arise; an undetermined ratio stays undetermined, the prohibition is never inverted.

### Article 47
- `generalAntiAvoidance_established_iff` — The general anti-avoidance adjustment authority holds iff the arrangement lacks reasonable commercial purpose and reduces the taxable amount.
- `generalAntiAvoidance_negated_if_any` — Negation of either conjunct defeats the adjustment authority.

### Article 48
- `backTaxAndInterest_established_iff` — The back-tax duty holds iff an adjustment was made and back tax is due; interest content is referred to State Council rules and is not fabricated.
- `backTaxAndInterest_negated_if_any` — Negation of adjustment or back-tax need defeats the back-tax duty.

### Article 49
- `collectionLawReference_undetermined` — The provision referring collection matters to the Tax Collection Administration Law always returns undetermined and does not fabricate the referred law.

### Article 50
- `residentTaxLocation_established_iff` — The resident-enterprise tax-location rule applies iff registration is in PRC or the actual management place is in PRC (disjunctive).
- `residentTaxLocation_negated_only_all` — The tax-location rule does not apply only when both registration and actual management place are negated.
- `residentTaxLocation_established_if_any` — The tax-location rule applies when either registration or actual management place is established.
- `consolidatedPayment_established_iff` — The duty to consolidate tax payment arises when a non-corporate establishment exists in PRC.

### Article 51
- `nonresidentTaxLocation_established_iff` — A non-resident deriving Article 3 paragraph 2 income uses the location of its institution or place as tax location.
- `nonresidentConsolidation_established_iff` — Consolidation by a main non-resident establishment holds iff two or more establishments, qualification, and the enterprise's election are all established.
- `nonresidentWithholderLocation_established_iff` — A non-resident deriving Article 3 paragraph 3 income uses the withholding agent's location as tax location.

### Article 52
- `consolidationBarred_established_iff` — The bar on inter-enterprise consolidated payment holds iff an inter-enterprise consolidation case exists and no State Council exception applies.
- `consolidationBarred_negated_with_exception` — With a State Council exception, the bar on inter-enterprise consolidated payment does not apply.

### Article 53
- `taxYearCalendar_established_iff` — The calendar tax year (1 Jan to 31 Dec) applies iff the matter falls under this article's calendar-year rule.
- `shortTaxYear_established_iff` — Using the actual operating period as a tax year holds iff business commenced or ceased mid-year and the period is under twelve months.
- `shortTaxYear_negated_if_any` — Negation of either conjunct defeats the short-tax-year treatment.
- `liquidationTaxYear_established_iff` — Using the liquidation period as a tax year holds iff the enterprise is in lawful liquidation.
- `liquidationTaxYear_undetermined_stays` — When liquidation is undetermined, the liquidation tax year stays undetermined.
