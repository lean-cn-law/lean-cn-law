## Criminal Law Art. 264 × Art. 270: Sealed-Container Possession Doctrines and Sentencing Inversion (#2803)

**Checked date**: 2026-12-24 · **Pinned mirror**: `lexifina/china-law@8cfb75cfc5` (`cn_08_001` effective `2024-03-01`) · **Related issue**: [lean-cn-law#2803](https://github.com/lean-cn-law/lean-cn-law/issues/2803)

Module `CnLaw.Findings.CriminalSealedContainerInversion` · File [`CnLaw/Findings/CriminalSealedContainerInversion.lean`](../../../../CnLaw/Findings/CriminalSealedContainerInversion.lean) · Namespace `CnLaw.Findings.CriminalSealedContainerInversion`.

This module lives under `CnLaw/Findings/` (independent findings and counterexamples) and does not collide with the open `PropertyOffences/` PR in `CnLaw/Semantics/Criminal/` or `data/semantic_coverage/`.

### 1. Sources and Effective Scope

| Instrument | Citation & Edition | Verification Basis |
| --- | --- | --- |
| Criminal Law of the PRC (`cn_08_001`) | Art. 264, Art. 270(1) & (3), Art. 45 (amended 2023-12-29, effective 2024-03-01) | Checked verbatim against `CnLawNational/N/Criminal/S001/Part001.lean` and `Part005.lean` |
| SPC & SPP Interpretation on Theft Criminal Cases (`法释〔2013〕8号`) | Art. 1(1) (adopted 2013-03-08, promulgated 2013-04-02, effective 2013-04-04) | Checked against SPC published text; tagged `.pending "spp_spc_theft_interp_2013"` in `SourceText` |
| Ordinary embezzlement (Art. 270) amount thresholds | No unified national SPC numeric threshold interpretation | Parameterized as `EmbezzlementThresholds` (`0 < largeFen < hugeFen`) without fabricating statutory figures; occupational embezzlement (Art. 271, `法释〔2026〕6号`) is a distinct offence outside scope |

### 2. Core Theorem Mapping

| Topic | Conditions, conclusions and limits | Theorems |
| --- | --- | --- |
| Strict separation of provincial theft tiers | `法释〔2013〕8号` Art. 1 ranges (1,000–3,000 / 30,000–100,000 / 300,000–500,000 yuan, in integer fen) enforce `0 < largeFen < hugeFen < extraHugeFen`. | `theftThresholds_strictly_ordered` |
| Three-valued factual gates and prosecution trigger | Strong Kleene conjunction characterizes `.established`, `.negated`, and `.undetermined` for both Art. 270 whole-container embezzlement and Art. 264 contents extraction (returning `.undetermined` when no premise is negated and at least one premise is undetermined, and `.negated` immediately when any premise is negated). Art. 270 requires private complaint (para. 3); Art. 264 is public prosecution. | `art270WholeQualification_established_iff`, `art270WholeQualification_negated_iff`, `art270WholeQualification_undetermined_iff`, `art264ContentsQualification_established_iff`, `art264ContentsQualification_negated_iff`, `art264ContentsQualification_undetermined_iff`, `prosecutionProceeds_exact`, `strongKleene_mixed_witness` |
| Art. 270 sentencing ceiling | Across all amounts, Art. 270 fixed-term imprisonment never exceeds 60 months (5 years), excludes life imprisonment, and requires private complaint once above threshold. | `embezzlement_always_capped_at_60_months` |
| #2803 300,000-yuan witness | For any non-negative container value with contents of 300,000 yuan (`30,000,000` fen), under sample thresholds `tt = (1000, 30000, 300000)` yuan and `et = (10000, 100000)` yuan: the distinction doctrine (whole-embezzlement variant) scores whole-container taking as Art. 270 huge tier (24–60 months, no life, complaint required) and contents-only extraction as Art. 264 extra-huge tier (120+ months up to life, public prosecution). | `issue2803_witness_300k_inversion` |
| Universal inversion (`contentsFen ≥ tt.hugeFen`) | For every valid `tt`, valid `et`, non-negative container value, and `contentsFen ≥ tt.hugeFen`, the distinction variant gives strictly lower maximum penalty for taking the whole container than extracting contents, and flips prosecution from public to private once the whole meets the embezzlement threshold. | `distinction_universal_inversion_at_huge_or_above` |
| Extra-huge floor doubling | For `contentsFen ≥ tt.extraHugeFen`, whole-container maximum (≤ 60 months) is at most half the contents-only minimum (120 months), with life imprisonment available only for contents-only extraction. | `distinction_severe_floor_doubling_at_extraHuge` |
| Large-tier inversion | For `tt.largeFen ≤ contentsFen < tt.hugeFen` and total value below the embezzlement huge threshold, whole-container ceiling (≤ 24 months) is strictly below the contents-only theft ceiling (36 months). | `distinction_large_tier_inversion` |
| Uniform-rule elimination | Under either `wholeBailorPossession` (all Art. 264) or `wholeBaileePossession` (all Art. 270), whole-container taking is never lighter than contents-only extraction in ceiling, floor, life-imprisonment exposure, or prosecution mode (when both constitute offences). | `wholeBailor_no_inversion`, `wholeBailee_no_inversion` |
| Multi-doctrine disagreement and dual non-robustness | All three doctrines are registered via `CnLaw.Kernel.Interpretation` as `doctrinalOpinion` / `admissibleOpen`: the distinction variant disagrees with both uniform doctrines on `validScenario`; the two uniform doctrines are equivalent on the inversion predicate; neither "inversion occurs" nor "no inversion ever occurs" holds as a `RobustPropertyOn` across all three admissible doctrines. | `disagree_distinction_vs_wholeBailor`, `disagree_distinction_vs_wholeBailee`, `wholeBailor_and_wholeBailee_agree_no_inversion`, `inversion_not_robust_across_doctrines`, `no_inversion_not_robust_across_doctrines` |

### 3. Scope Notes and Items Pending Legal Review

- **No single doctrinal answer assumed**: Rather than declaring an unconditional `legislativeDefect`, the dual non-robustness theorems formalize Issue #2803 as a **doctrine-conditional inversion**, leaving legal classification (`interpretiveGap` vs `legislativeDefect`) to legal reviewers and maintainers.
- **Units and boundaries**: All amounts are exact integers in fen (1 yuan = 100 fen) and prison terms are exact integer months; negative amounts lie outside `validScenario` and map to `.belowThreshold`. `fixedTermMaxMonths = none` faithfully reflects that Art. 264 states "10 years or more, or life imprisonment" without spelling a fixed numeric cap inside Art. 264 itself (general cap sits in Art. 45).
- **Outside scope**: Non-amount theft pathways (repeated theft, burglary, armed theft, pickpocketing), attempt/surrender adjustments, occupational embezzlement (Art. 271), destruction of property (Art. 275), local internal thresholds for Art. 270, and the sub-variant of the distinction doctrine that treats taking the whole sealed container as Art. 264 theft (outcome-equivalent to `wholeBailorPossession`).
- **Pending legal review**:
  1. Which possession doctrine Chinese courts predominantly apply to whole-container refusal vs opening-and-extraction, and whether any authoritative guidance rules out one candidate branch;
  2. Concurrence boundaries with Art. 271 and Art. 253 for postal/courier or employment-based sealed custody;
  3. Whether clarification should unify both modes under Art. 264 or under Art. 270 (together with a unified threshold standard for ordinary embezzlement).

### 4. Verification

- `lake build CnLaw.Findings.CriminalSealedContainerInversion`: passed (0 errors, 0 warnings, Lean 4.36.0).
- `#print axioms`: all 25 public theorems depend only on subsets of `{propext, Classical.choice, Quot.sound}`; zero `sorryAx`, zero `native_decide`, zero custom axioms.
- Because the module sits under `CnLaw/Findings/`, it is outside `CnLaw/Semantics/` mutation-check targeting; `python scripts/preflight_pr.py --base origin/main` results are recorded in the PR / delivery summary.
