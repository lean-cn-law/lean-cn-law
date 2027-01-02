# Hainan FTP Non-Customs Area Three-Tier Anti-Drug Bridge Mapping

- **Module path**: `CnLaw/Semantics/Administrative/HainanFtp/AntiDrugThreeTierBridge.lean`
- **Namespace**: `CnLaw.Semantics.Administrative.HainanFtp.AntiDrugThreeTierBridge`
- **Reused modules**: `HainanFtp.{AntiDrug, SanwuVessels}`, `DrugControl.{Definitions, Precursors, Treatment}`, `Criminal.GeneralProvisions.NarcoticsOffences`

## 1. Core Bridge Chains and Theorem Mapping

| Bridge Chain | Models and Theorems | Verified Conclusion and Boundary |
| :--- | :--- | :--- |
| 1 mg trafficking vs. possession gap & temp-control isolation | `venueAndSubstanceThreeTierRoute`, `non_customs_one_mg_gap_and_temp_control_isolation` | Couples `inspectionAgencyAuthorized` across non-customs areas, open ports, second-line ports, and sea areas; calls `evalArt347UniversalLiability` (1 mg smuggling/trafficking/transport/manufacture refers to Art. 347) and `evalArt348Disposition` (heroin `< 10,000 mg` stays administrative, `≥ 10,000 mg` triggers Art. 348); isolates provincial temporary-monitoring substances under Criminal Law Art. 357; ordinary unlisted substances return `.noAntiDrugViolation` |
| Logistics enterprises & Sanwu vessel dual track | `carrierNarcoticsDualTrack`, `carrier_and_sanwu_narcotics_dual_track` | Bridges Hainan Art. 53 logistics enterprises (RMB 200k–500k), Sanwu vessel Art. 2, and Criminal Law Art. 347; no knowledge stays administrative, knowing ≥ 1 mg refers to Art. 347, undetermined mens rea stays `.undeterminedMensRea` |
| Precursor chemical three-tier loop | `precursorThreeTierRoute`, `precursor_three_tier_and_art347_accomplice_jump` | Hainan Art. 25 identically bridges Drug Control Law Art. 2(2) and links Drug Control Law Art. 21 `Precursors.regimes`; prioritizes three-valued Criminal Law Art. 350(2) knowledge of drug manufacture (jumps to Art. 347 accomplice when established, stays `.undeterminedOutcome` when undetermined); otherwise ephedrine 999 g stays administrative and 1,000 g enters Art. 350(1) (excluding halved-threshold aggravators) |
| 3-year non-criminal administrative control alignment | `nonCriminalThreeYearControlCheck`, `three_year_admin_control_and_drug_control_bridge` | Separates Art. 44 rehabilitation order term (`rehabTermMonths ≤ 36`) from Arts. 47/48 elapsed months post-release (`monthsSinceRelease`), propagates three-valued `released`, and distinguishes fixed 36-month community detoxification (Drug Control Law Art. 33) from up-to-36-month community rehabilitation (Hainan Art. 44) |

## 2. Scope Declaration

- Adds no duplicate national coverage shard and does not replace case-specific substance testing, purity appraisal, or mens rea fact finding.
