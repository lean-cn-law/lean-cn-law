## People's Armed Police Law Article 45: a proceeds-only fine base applied to four kinds of conduct (`CnLaw/Semantics/Administrative/ArmedPolice/ProceedsBasedFine.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, People's Armed Police Law, national skeleton `cn_04_053`, in force 21 June 2020):

> Whoever illegally manufactures, buys or sells, possesses or uses the exclusive insignia, police equipment, certificates or seals of the People's Armed Police is detained for up to fifteen days or warned by the public security organ, **and may in addition be fined between one and five times the illegal proceeds**.

The module checks text and arithmetic only. It does not decide whether illegal proceeds exist in a given case, how they are computed, or how the discretionary "may in addition" is exercised. `0` means proceeds established as nil; an unascertained figure is not an input here.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Article 45: fine range from one to five times the proceeds | `fineRange`, `art45Model` | `lower_bound_is_proceeds`, `upper_is_five_times` |
| With no proceeds the range collapses to zero to zero | `fineRange` | `no_proceeds_no_fine` |
| The range is a single point exactly when proceeds are zero; one yuan already gives a real range | `fineRange` | `degenerate_iff_zero`, `one_yuan_witness` |
| No absolute fine ceiling; the range grows linearly with proceeds | `fineRange` | `no_absolute_ceiling`, `range_monotone` |
| All four kinds of conduct share one base; possession and use produce no proceeds | `fineRangeFor`, `conductModel` | `non_producing_conduct_never_fined` |
| Manufacture and sale track the base | `fineRangeFor` | `producing_conduct_fined` |
| Under one penalty clause the two conduct types differ by an order of magnitude | `fineRangeFor` | `conduct_split` |

**Structure**: the article places manufacture, sale, possession and use under one penalty clause, yet the only fine base is illegal proceeds. Manufacture and sale usually generate proceeds, so the range is `[proceeds, 5 × proceeds]`; possession and use generate none, so the range collapses to `[0, 0]`, the fine limb yields nothing, and for those two kinds the clause leaves only detention of up to fifteen days or a warning. At the same time there is no absolute ceiling, so the fine for sale-type conduct grows without bound while the primary penalty does not move with proceeds.

**Model boundary**: amounts are in yuan as natural numbers. `conductModel` takes the conduct type as established externally; the article does not draw the line between manufacture/sale and possession/use in a concrete case.

## Overlap and coverage

- `data/semantic_coverage` previously registered no article of the People's Armed Police Law (51 articles); this topic adds Article 45 and raises the national law count from 289 to 290.
- The unified defect ledger has no entry for this law, and no open pull request covers it.
- `AdministrativePenalty/UnboundedDiscretionaryFine.lean` (PR #2646) concerns fines for which the text states no range at all; here the range collapses to zero because the base does, a different structure.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/ArmedPolice/ProceedsBasedFine.lean
python scripts/semantic_coverage.py --law-id cn_04_053
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
