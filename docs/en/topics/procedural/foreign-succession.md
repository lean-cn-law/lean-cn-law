# Divided assets, will form and effect in foreign-related succession: Foreign-Related Civil Relations Law Arts. 19, 20, 31–35

[中文](../../../topics/procedural/foreign-succession.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/ForeignRelated/Succession.lean) · [Mapping shard](../../mapping/procedural/foreign-succession.md)

Articles 19, 20 and 31–35 of the PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, adopted 2010-10-28, effective 2011-04-01) set out choice-of-law rules for nationality and habitual residence connecting factors, intestate succession, will form and effect, administration of estates and attribution of heirless estates. The corresponding module is `CnLaw.Semantics.ForeignSuccession`.

## Source and scope

- PRC Law on the Application of Laws to Foreign-Related Civil Relations (`cn_03_022`, effective 2011-04-01).
- This page is added with the coverage registration; the model code is unchanged.
- Not included: substantive validity of wills, shares of estates, final choice of law in a case, and application of judicial interpretations.

## Boundary checked by the model

- **Arts. 19, 20**: choice between nationality and habitual residence connecting factors; pending and unclear findings are distinguished, and the current residence cannot prove habitual residence in a nationality State.
- **Arts. 31, 34, 35**: intestate succession selects movable/immovable law separately; estate administration uses situs; heirless estate attribution uses situs at death.
- **Arts. 32, 33**: candidates for will effect are habitual residence and nationality law at both relevant times; will form also permits the law of the place of the act.
- **Form assessment**: any compliant link establishes form; with no compliant link and an unresolved link, review is needed; only when all are resolved and non-compliant is there no match.

## Questions for legal review

1. **"Habitual residence"**: test and multiple habitual residences.
2. **"Nationality State with closest connection"**: method and proof.
3. **Distinction between will form and effect**: boundary between the law of the place of act and effect candidates.

## Scope and validation

- This PR only registers existing module theorems in the coverage shard `data/semantic_coverage/foreign-succession.json`, reducing the law's unregistered articles from 8 to 2 (Arts. 1 and 52).
- `python scripts/semantic_coverage.py --uncovered-articles --law-id cn_03_022 --json`: only Arts. 1 and 52 remain unregistered.
- `python scripts/verify_all.py --stage topic --base origin/main`: passed.
- `python scripts/verify_all.py --stage checks --base origin/main`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: no added or modified Semantics modules.
