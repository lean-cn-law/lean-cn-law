# Refusing or evading call-up or military training in wartime; refusing or evading military service in wartime: elements and fixed-term bounds under Criminal Law Art. 376

[中文](../../../topics/criminal/criminal-war-time-draft-evasion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean) · [Mapping](../../mapping/criminal/criminal-war-time-draft-evasion.md)

Article 376 of the Criminal Law has two paragraphs: paragraph 1 — reserve personnel refusing or evading call-up or military training in wartime, if the circumstances are serious: up to three years or criminal detention. Paragraph 2 — a citizen refusing or evading military service in wartime, if the circumstances are serious: up to two years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 376; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter (including Article 371 on military zones and Article 373 on inciting desertion); no duplication.
- Not covered: the assessment of “reserve personnel”, “wartime”, “call-up”, “military training”, “military service” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 376 para. 1 (elements)**: reserve personnel ∧ refuses or evades call-up or military training in wartime ∧ serious circumstances → elements established.
- **Article 376 para. 1 fixed-term bounds**: up to three years = 6–36 months.
- **Article 376 para. 2 (elements)**: citizen ∧ refuses or evades military service in wartime ∧ serious circumstances → elements established.
- **Article 376 para. 2 fixed-term bounds**: up to two years = 6–24 months.

## Examples and boundaries

- Both paragraphs are three-way conjunctions: any element negated → negated; no element negated and at least one undetermined → undetermined; all established → established.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 6–24 tier, 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **Status.** Check `isReservePersonnel` against [Article 2 of the Reservists Law](https://tyjrswj.beijing.gov.cn/fwzl/yjyf/202301/t20230103_2889927.html). Citizenship alone does not establish reserve status. Paragraph 2 uses `isCitizen`.
2. **Wartime.** Both conduct inputs include wartime. Article 451 refers to its own chapter. Its application across chapters needs separate review. When wartime is unresolved and the remaining conduct facts hold, the corresponding input is `.undetermined`.
3. **Conduct.** For `refusesOrEvadesCallUpOrTrainingInWartime`, compare the training and call-up records with [Articles 26, 32 and 36 of the Reservists Law](https://tyjrswj.beijing.gov.cn/fwzl/yjyf/202301/t20230103_2889927.html). For `refusesOrEvadesMilitaryServiceInWartime`, check the service obligation and conduct. [Article 57 of the Military Service Law](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220711_8506827.html) distinguishes registration, induction, training and call-up. A registration issue alone does not establish either input.
4. **Serious circumstances.** Assess `seriousCircumstances` separately for each paragraph. When status and conduct are established, the output is `.undetermined` if seriousness is undetermined and `.negated` if seriousness is negated. The model supplies no threshold.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 376 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeDraftEvasionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` is checked in CI.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean --check-downstream` generated 46 candidates. The local run selected 24 deterministically under the default cap. All 24 were valid and killed.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
