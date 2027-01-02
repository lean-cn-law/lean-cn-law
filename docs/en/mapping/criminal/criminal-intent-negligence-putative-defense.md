# Formalization Mapping: Criminal Law Arts. 14–15 (Intent, Negligence & Putative Defense)

- **Module Path**: `CnLaw/Semantics/Criminal/GeneralProvisions/IntentAndNegligence.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.IntentAndNegligence`
- **Primary Source**: Criminal Law of the PRC (`cn_08_001`, effective 2024-03-01), Arts. 14–15
- **Non-Overlap Note**: Intentionally excludes Art. 13 (open PR #4742) and Art. 16 force majeure/accident (open PR #4741).

## I. Rule and Theorem Mapping

| Articles | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Art. 14 | `art14IntentionalCrime`, `art14ClassifyIntent`, `art14_intent_iff_and_kinds` | Identifies intent over the same statutory harmful result and distinguishes direct and indirect intent; checks the total predicate first so `(U,F,F)` returns `some .notIntent`, while `(T,U,T)` keeps intent established with undetermined subtype (`none`) |
| Art. 15(1)–(2) | `art15NegligenceConduct`, `art15NegligenceCriminalLiability`, `art15_negligence_and_statutory_gate_iff` | Inadvertent and overconfident negligence over an attributable statutory result; excludes that negligence liability path when no applicable statutory negligence provision exists (keeps `N=T, P=U` undetermined; does not rule out other offenses or civil/administrative liability) |
| Putative Defense | `putativeDefenseIntentNegationLiability`, `putativeDefenseStrictCulpabilityLiability`, `putative_defense_disagree_and_unavoidable_converge` | Conditional contrast on a single consummated result offense involving mistaken justifying factual premises (assumed facts sufficient to justify, remaining elements satisfied): witnesses divergence at `(A=T, H=T, P=F)`; both yield `false` when `A=F` or `(T,F,F)`; `(T,T,T)` yields `true` on both sides yet differs in liability nature (negligence vs intent) |

## II. Scope & Three-Valued Semantics Statement

- This module formalizes the statutory text of Arts. 14–15 and contrasts conditional logical consequences of two doctrinal paths on putative self-defense without taking a unilateral legislative stance. Under German `StGB §17`, an avoidable mistake of law permits discretionary mitigation rather than automatic exemption.
- Boolean `false` means the model does not support liability for that offense under the stated assumptions, not a blanket acquittal.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
