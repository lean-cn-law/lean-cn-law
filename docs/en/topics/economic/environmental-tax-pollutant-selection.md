# Ranking by pollution equivalent quantity and item count adjustment: Environmental Protection Tax Law Art. 9

[中文](../../../topics/economic/environmental-tax-pollutant-selection.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean) · [Mapping shard](../../mapping/economic/environmental-tax-pollutant-selection.md)

Article 9 has three paragraphs covering taxation of the top three air pollutants, top five/top three water pollutants by class, and conditions and procedure for provincial increases in item counts.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on ranking, equivalent quantities, available counts, decisions and filings.

## Boundary checked by the model

- **Art. 9 para. 1**: ranking ∧ taxed count = `min 3` available count.
- **Art. 9 para. 2**: ranking ∧ Class I count = `min 5` available ∧ other class count = `min 3` available.
- **Art. 9 para. 3**: increasing item count requires special need ∧ decision by same-level people's congress standing committee ∧ filing with NPC Standing Committee and State Council.

## Examples and boundaries

- Para. 1: 4 available, 3 taxed holds; 4 available, 4 taxed negated; 2 available, 1 taxed negated; ranking negated yields negation.
- Para. 2: Class I 6 available, 5 taxed holds; 6 taxed negated; other class 4 available, 4 taxed negated; other class 2 taxed negated.
- Para. 3: no increase is treated as not triggered and holds; increase with all three conditions holds; any condition negated yields negation.

## Questions for legal review

1. **Whether all items are taxed when fewer than three/five exist**: modelled by `min`; authoritative interpretation may be needed.
2. **"Class I and other water pollutants"**: correspondence with the attached Taxable Pollutants and Equivalent Values Table.
3. **"May increase" in para. 3**: upper limit and scope of authorization.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 9 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxPollutantSelection.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
