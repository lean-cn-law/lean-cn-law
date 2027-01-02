## Soil and Water Conservation Law: Project Duties and Legal Liability (Articles 25–28, 32, 48, 49, 52–57)

**Checked date**: 2026-12-29 · **Pinned mirror**: `lexifina/china-law@8cfb75cfc5` (`cn_07_009`, revised 2010-12-25, effective 2011-03-01)

Modules:
- [`CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean`](../../../../CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean) (namespace `CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects`)
- [`CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean`](../../../../CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean) (namespace `CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability`)

National coverage shard: [`data/semantic_coverage/soil-water-conservation.json`](../../../../data/semantic_coverage/soil-water-conservation.json) (13 articles, 38 theorems; Article 51 is already registered to `CnLaw.Findings.NationalAudit.Ecological` in `data/semantic_coverage/findings.json` and is not duplicated here; Articles 20, 23, and 37 are registered in the sibling `SlopeCultivation` module via `data/semantic_coverage/slope-cultivation.json` with zero article overlap).

### 1. Production and Construction Project Duties (Chapters III–IV)

| Article | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Art. 25(1) | Projects in mountainous, hilly, sandy, or designated erosion-prone areas that may cause soil and water loss require preparing and submitting a conservation plan; either premise negated excludes the duty, and missing evidence with no negated premise yields undetermined. | `schemeRequired_established_iff`, `schemeRequired_negated_iff` |
| Art. 25(3) | After plan approval, major changes in location/scale or major modifications to conservation measures require re-approval from the original approving authority. | `majorChangeReapproval_established_iff`, `majorChangeReapproval_negated_iff` |
| Art. 26 | Projects required to have a plan may not commence construction if the plan is unprepared or unapproved. | `commencementBar_established_iff`, `commencementBar_negated_iff` |
| Art. 27 | Projects required to have a plan may not be commissioned for production or use if conservation facilities are unaccepted or fail acceptance. | `commissioningBar_established_iff`, `commissioningBar_negated_iff` |
| Art. 28 | Two separate outputs: (1) required plan plus discharged spoil triggers the comprehensive-utilization duty; (2) only when utilization is impossible and disposal is necessary does the designated-site duty trigger. | `wasteDisposal_utilize_iff`, `wasteDisposal_designatedSite_iff`, `wasteDisposal_components_separate` |
| Art. 32(1)–(2) | Two separate outputs: (1) causing soil and water loss triggers remediation; (2) erosion-prone location plus damage to facilities/vegetation that cannot be restored to original function separately triggers the compensation fee duty. | `restorationAndFee_restore_iff`, `restorationAndFee_fee_iff`, `restorationAndFee_mixed_witness` |

### 2. Legal Liability (Chapter VI, excluding registered Article 51)

All monetary quantities use exact integer fen (1 yuan = 100 fen); areas use nonnegative integer square meters; volumes use nonnegative integer cubic meters; overdue durations use nonnegative integer days. Missing measurements return undetermined rather than defaulting to zero.

| Article | Statutory band, procedural gate and cross-article contrast | Proofs |
| --- | --- | --- |
| Art. 48 | Excavation/sand/stone extraction in collapse, landslide or debris-flow zones: 1,000–10,000 yuan for individuals and 20,000–200,000 yuan for units (inclusive; unit band is exactly 20× individual band). | `art48FineAdmissible_iff`, `art48_unit_is_twenty_times_individual`, `art48_tight_boundaries` |
| Art. 49 | Prohibited steep-slope or protection-belt cultivation/development: up to 2 yuan/m² for individuals and up to 10 yuan/m² for units (inclusive; discretionary "may" wording). | `art49FineAdmissible_iff`, `art49_tight_boundaries` |
| Art. 52 | Logging in forest zones without required conservation measures triggers corrective orders; resulting soil and water loss carries a fine of 2–10 yuan/m² of affected area (inclusive). | `art52Sanction_order_iff`, `art52Sanction_fine_iff`, `art52_witnesses` |
| Art. 53 | Any of the three plan-approval violations triggers stop-and-rectify orders; a fine of 50,000–500,000 yuan (inclusive) applies only upon overdue failure to complete procedures. | `art53Sanction_order_iff`, `art53Sanction_fine_iff`, `art53_vs_art54_overdue_asymmetry` |
| Art. 54 | Commissioning before acceptance or after failed acceptance triggers immediate stop-use orders and a 50,000–500,000 yuan fine (inclusive) with no overdue-rectification prerequisite. | `art54Sanction_order_iff`, `art54Sanction_fine_iff`, `art53_vs_art54_overdue_asymmetry` |
| Art. 55 | Dumping spoil outside designated sites carries a fine of 10–20 yuan/m³ (inclusive); substitute cleanup applies only after overdue failure to clear. | `art55Sanction_fine_iff`, `art55Sanction_substitute_iff`, `art55_witnesses` |
| Art. 56 | Causing soil and water loss without remediation triggers a deadline order; substitute remediation applies only after overdue failure to remediate. | `art56Sanction_order_iff`, `art56Sanction_substitute_iff`, `art56_witnesses` |
| Art. 57 | Refusal to pay the compensation fee triggers a payment order; overdue non-payment adds literal daily 0.05% (5/10,000) late fees via exact cross-multiplication and allows a fine up to 3× the fee due. Literal late fees exceed principal strictly after 2,000 overdue days (equal at day 2,000). | `art57Sanction_order_iff`, `art57Sanction_lateFee_iff`, `art57Sanction_fine_iff`, `art57_witnesses`, `art57_literal_late_fee_exceeds_principal_iff` |

### 3. Scope Notes and Items Pending Legal Review

- **Outside scope**: Delegation to draft a plan when unable (Art. 25(1) sentence 2), ministerial rulemaking authorization (Art. 25(4)), financial accounting rules (Art. 32(3)), confiscation of illegal gains (Art. 48), personnel sanctions (Art. 53), substitute-execution cost recovery calculation (Arts. 55–56), and provincial implementing standards or penalty discretion matrices.
- **Cross-article and cross-statute notes (not labeled as legislative defects; pending legal review)**:
  1. Articles 53 and 54 share the 50,000–500,000 yuan fine band, yet Article 53 requires overdue failure to rectify while Article 54 authorizes immediate fining;
  2. Article 57's literal 0.05%/day late fee exceeds principal beyond 2,000 days; its interaction with the later Administrative Compulsion Law (effective 2012-01-01) Article 45(2) cap (surcharges/late fees may not exceed principal) awaits legal review.
- **NormVerify projection vs deep decision models**: To satisfy full-article coverage under the existing `cn_07_009` complete-text registration (`scripts/norm_verify_registrations/cn_07_009.json`), both modules include 25 `SlopeCultivation`-style `@[norm_projection]` triplets (17 in `ProductionProjects`, 8 in `Liability`) plus 8 clause-prefix/item coverage anchors (5 in `ProductionProjects`, 3 in `Liability`) verified via `CnLaw/Generated/Ecology/S009/NormVerify.lean`. Items outside the deep decision/arithmetic models (delegated drafting in Art. 25(1), Art. 25(2)/(4), accounting in Art. 32(3), confiscation in Art. 48, personnel sanctions in Art. 53, and cost recovery in Arts. 55–56) are covered as verbatim norm-projection anchors only.
- **Strong Kleene three-valued logic**: Conjunction returns negated immediately whenever any input is negated, and undetermined when no input is negated and at least one input is undetermined; disjunction returns established immediately whenever any input is established, and undetermined when no input is established and at least one input is undetermined.

### 4. Verification Commands

```sh
lake build CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability CnLaw.Generated.Ecology.S009.NormVerify
python scripts/check_semantics_conformance.py --base origin/main
python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/SoilAndWaterConservation/ProductionProjects.lean --max-mutants-per-module 0 --fail-on-survived
python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/SoilAndWaterConservation/Liability.lean --max-mutants-per-module 0 --fail-on-survived
```
