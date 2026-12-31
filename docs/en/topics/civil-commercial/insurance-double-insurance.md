# Double insurance qualification and allocation: Insurance Law Art. 56

[中文](../../../topics/civil-commercial/insurance-double-insurance.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/DoubleInsurance.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-law-disjoint.md)

Article 56 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) defines double insurance (paragraph 4), caps aggregate indemnity and provides proportional allocation by sum insured (paragraph 2), and provides for the policyholder's notice duty (paragraph 1) and proportional refund of excess premium (paragraph 3). The existing `CnLaw.Semantics.DoubleInsurance` model covers paragraphs 2 and 4; this PR only registers that model in the coverage ledger.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- Existing `DoubleInsurance.lean` (`CnLaw.Semantics.DoubleInsurance`); no model code is modified.
- The model covers Art. 56(2) (aggregate indemnity not exceeding the insurance value; allocation by effective sums insured) and Art. 56(4) (definition of double insurance). Paragraph 1 notice and paragraph 3 proportional premium refund are handled separately.

## Boundary checked by the model

- **Art. 56(2)**: aggregate indemnity across insurers may not exceed the insured value; absent another agreement, each insurer bears liability in proportion to its sum insured over the total sum insured, with amounts in fen and exact fractional numerators.
- **Art. 56(4)**: definition boundaries for same subject matter, same insurable interest, same insured event, two or more insurers and total sum insured exceeding the insured value.

## Coverage registration

- New shard `data/semantic_coverage/insurance-double-insurance.json` registers:
  - `CnLaw.Semantics.DoubleInsurance.insurer_share`: each insurer's numerator under the shared denominator.
  - `CnLaw.Semantics.DoubleInsurance.statutory_conserves`: statutory allocations sum to the assessed indemnity and stay within the insured value.
  - `CnLaw.Semantics.DoubleInsurance.definition_boundaries`: qualification boundaries.
- After registration the Insurance Law's unregistered articles are only Arts. 22–31 (submitted via open PRs #5076–#5085).

## Questions for legal review

1. **Art. 56(1) notice and paragraph 3 premium refund**: to be modeled separately.
2. **Rounding of proportional amounts**: the model keeps exact fractions; monetary rounding awaits specific rules.

## Scope and validation

- This PR only registers existing module theorems in the coverage shard; no Lean module is added or modified.
- `python scripts/semantic_coverage.py --uncovered-articles --law-id cn_03_010 --json`: Art. 56 is no longer unregistered; only Arts. 22–31 remain (covered by open PRs).
- `python scripts/verify_all.py --stage topic --base origin/main`: passed.
- `python scripts/verify_all.py --stage checks --base origin/main`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: no added or modified Semantics modules.
