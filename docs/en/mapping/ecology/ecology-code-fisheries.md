---

## Fisheries resource conservation, protected zones and capture operations

Ecology Code of the People’s Republic of China · cn_07_001 · adopted 2026 · effective 2026-08-15 · text anchor `lexifina/china-law@8cfb75cfc5`

Module `CnLaw.Semantics.Ecology.EcologicalCode.FisheriesResources` · namespace `CnLaw.Semantics.Ecology.EcologicalCode.FisheriesResources`

This topic models only determinable prohibitions, duties and exceptions in Articles 794–801. Quotations are taken verbatim from the anchored edition; factual status distinguishes established, negated and undetermined. An undetermined fact supports neither a finding of breach nor a finding of legality.

| Article | Conditions, limits and exceptions | Proofs |
| --- | --- | --- |
| 796.2 | Fishing inside an aquatic germplasm resource protection zone without approval from a provincial-or-above fisheries authority triggers the prohibition; approval by a lower-level authority does not satisfy it. If zone, fishing or approval is undetermined, the result remains undetermined. | `zoneFishing_iff` |
| 796.3 | “Unlawfully occupies or destroys”: unlawfulness is an independent element. Occupation or destruction plus the absence of a lawful basis triggers the clause; a lawful basis excludes it even where occupation or destruction is established. This is not an absolute prohibition. | `zoneEncroachment_iff` |
| 797.3 | Release into open waters, an object that is an aquatic alien species, hybrid or other aquatic organism under the open “etc.”, and nonconformity with ecological requirements must all hold. “Alien species” conforming to ecological requirements is not prohibited by this clause. | `nonconformingRelease_iff` |
| 797.4 | Where construction in important fishery waters seriously affects fishery resources, the construction unit must lawfully build a fish passage **or** take other fishery-resource protection measures. Either means complies; only failure of both breaches the duty. Further construction categories and “serious impact” remain externally determined. | `mitigationBreach_iff` |
| 799.3 | With a valid capture licence, check operation type, place, time limit, gear quantity, catch limit and any further licence condition covered by “etc.”; any breach triggers the duty. Whether fishing without a licence falls under this sentence admits two legitimate readings, below. | `licenseCompliance_iff`, `licenseReadings_diverge` |
| 799.4 | Catching fry of important economic value or protected egg-bearing parents is prohibited. The exception requires a statutory need (research, aquaculture, passage over a dam, stock enhancement or other special need), approval by a provincial-or-above fisheries authority, and fishing in the designated area and period within the quota. Exception elements are conjunctive: one negated element restores the general prohibition; only undetermined evidence stays undetermined. Incidental capture must be released promptly; failure is assessed separately. | `protectedCatch_iff` |
| 801.1 | Violating closed-area rules and closed-period rules are alternatives; either triggers the prohibition. Fishing activity and vessel navigation or anchoring are separate duties. | `closureBreach_iff` |
| 801.2 | For a vessel violating the preceding paragraph, providing fuel, water, ice and similar services (open “etc.”) is prohibited once the predicate violation is established. Freezing, transhipping, transporting, purchasing, processing or selling its catch additionally requires that the catch was illegally caught. | `closureSupport_iff` |
| 801.3 | Destructive methods, manufacturing, selling and using banned gear are four independent prohibitions. Using a net smaller than the minimum mesh size is prohibited; equal or larger mesh is allowed, no net is outside the clause, and missing measurements remain undetermined. The juvenile proportion “must not exceed” the prescribed ratio; exact cross-multiplication shows exceeding breaches while equality is allowed. | `destructivePractice_iff`, `meshRule_iff`, `juvenileRule_iff` |

### Interpretive divergence on fishing without a licence under Article 799(3)

`licenseComplianceLiteral` reads the second sentence as presupposing a valid licence, so unlicensed fishing is not determined under that sentence and stays undetermined. `licenseComplianceStrict` reads unlicensed fishing as necessarily unable to comply with licence terms, thus triggering the sentence. The readings agree where a licence is established and diverge where it is negated; the main model `licenseCompliance` remains undetermined in the latter case. Neither reading has been confirmed by an independent authoritative interpretation; the topic does not choose one and records this as an `interpretiveGap` pending legal review, not a presumed legislative defect.

### Clauses not modeled as substantive duties here

- Articles 794, 795 and 800 primarily set policy, agency responsibilities, minimum water levels and consultation for underwater works and are not converted into determinate prohibitions or duties here.
- Article 798(1) expressly refers to the Fisheries Law for aquaculture certificates; this topic does not decide the referred law’s substance. Article 798(3) discharge standards and “scientific density and scale” involve open standards left to external determination.
- Open standards such as “higher economic value”, “serious impact”, “does not conform to ecological requirements”, “banned gear”, “minimum mesh size” and “prescribed proportion” enter the models as externally determined facts; no threshold or catalogue is invented here.
- This topic does not model penalties, enforcement authorities or procedure. No independent legal review has been completed and CI passage is not claimed. Independent extraction comparison and legal review remain pending.
