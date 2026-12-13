---

## Obstruction of Property Services and Corresponding Civil Remedies (PropertyObstruction)

### 1. Authority, Version and Scope

- Law identifier: `property_service_interp`
- Provision: Article 1.
- Instrument: SPC Interpretation on Several Issues Concerning
  the Application of Law in Property Service Disputes.
- Original interpretation adopted on 2009-04-20
  and effective from 2009-10-01.
- Amendment adopted on 2020-12-23,
  promulgated on 2020-12-29,
  and effective from 2021-01-01.
- Amendment instrument: Fa Shi [2020] No. 17.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/282621.html
- Baseline corpus: `corpus/property_service_interp.md`
- Primary legislation: Civil Code, Articles 179, 937, 939 and 942,
  adopted on 2020-05-28 and effective from 2021-01-01.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Supplementary authority: Civil Code Article 1167,
  considered only for the boundary of preventive remedies.
- Source verification date: 2026-12-13.

Article 1 requires judicial support for corresponding civil
remedies sought by a property service provider against an owner
whose violation of a property service contract, laws, regulations
or management covenants obstructs property services and management.

This is an explanatory English rendering, not an official translation.

The module implements only Article 1 of the amended interpretation.
It does not conflate this provision with Article 1 of the original
2009 interpretation concerning contractual binding effect.

Lean module:
`CnLaw.Semantics.CivilCommercial.Contracts.PropertyObstruction`

Theorem namespace:
`CnLaw.Semantics.PropertyObstruction`

### 2. S1: Violation and Actual Obstruction

**Neutral review question:**

Where an owner violates a binding property service contract,
laws, regulations or management covenants without actually
obstructing property services and management, are all
conditions for the remedies under Article 1 established?

#### Model

The common requirements are:

1. Applicability of the amended interpretation and the Civil Code.
2. Relevant standing as a property service provider.
3. Owner status of the actor.
4. At least one applicable ground of violation.
5. Actual obstruction arising from the same conduct.

The contractual route requires a binding contractual obligation.
Independent grounds of legal or regulatory violation are
evaluated separately.

Provider standing is not made conditional on complete
performance of every service obligation.

#### Positive and Negative Examples

| Scenario | Violation | Actual obstruction | Common requirements |
|---|---|---|---|
| S1-A | Established | Established | yes |
| S1-B | Established | Affirmatively absent | no |
| S1-C | Established | Insufficient evidence | unknown |
| S1-D | Absent | Established | no |
| S1-E | Only a non-binding contractual term | Established | no |

S1-A, S1-B and S1-C differ only in the actual-obstruction input.

S1-D changes only the contractual-breach input while retaining
the obstruction and excluding other grounds of violation.

#### Other Reasonable Interpretations

Actual obstruction need not amount to financial loss or
a physical barrier. An established disruption of management
order may also qualify, subject to legal and factual assessment.

The model does not require complete interruption of services,
nor does it equate every violation with actual obstruction.

Dangerous conduct that has not yet caused actual obstruction
may engage other Civil Code provisions. This module does not
deny claims under independent legal grounds.

#### Universal Theorems

- `art1_gate_iff`
- `art1_no_obstruction`
- `art1_no_violation`
- `art1_obstruction_evidence_missing`
- `art1_legal_route_independent`
- `art1_unbinding_contract_insufficient`

### 3. S2: Individual Remedies and Correspondence

**Neutral review question:**

Once actual obstruction is established, should each requested
remedy be assessed separately against the conduct, continuing
condition and relevant consequences?

#### Model

Each individual remedy is evaluated using:

- The common requirements of Article 1.
- Whether that remedy is requested.
- Whether the particular request corresponds to the conduct
  and its consequences.
- The facts relevant to that remedy.

| Remedy | Relevant facts |
|---|---|
| Cessation of infringement | Continuing infringement; the preventive candidate also considers concrete recurrence |
| Removal of obstruction | A remaining obstacle requiring removal |
| Restoration of the original condition | An altered condition and appropriateness of restoration |

Correspondence and appropriateness are externally assessed
legal facts, not newly invented fixed statutory thresholds.

Civil Code Article 179 permits remedies to be applied
individually or cumulatively. This module evaluates each
remedy separately, without treating them as mutually exclusive
or inferring all remedies from the availability of one.

#### Single-Variable Counterexamples

Assuming common requirements, requests and correspondence
are established:

| Changed fact | Cessation (strict reading) | Removal | Restoration |
|---|---|---|---|
| Baseline | yes | yes | yes |
| Infringement has ceased | no | yes | yes |
| Persistent obstacle is absent | yes | no | yes |
| Restoration is inappropriate | yes | yes | no |

For an individual remedy:

- Remedy not requested: no.
- Correspondence affirmatively absent: no.
- Correspondence evidence missing while other conditions
  are established: unknown.
- Remedy-specific evidence missing while other conditions
  are established: unknown.

The outputs concern the substantive claim under the
modelled provision. They do not replace procedural law,
evidentiary burdens or independent legal grounds.

#### Other Reasonable Interpretations

Where infringement has ceased but a concrete risk of
recurrence remains:

- Strict cessation reading: the continuing-conduct
  condition for cessation is not established.
- Preventive reading: preventive relief may be supported
  when read together with Civil Code Articles 179 and 1167.

Both candidates retain the common requirement of actual
obstruction that has already occurred.

The model does not derive a preventive claim under Article 1
where actual obstruction has never occurred.

Whether relief should be granted under Article 1 itself,
or under an independent claim such as elimination of danger,
requires legal review.

Disagreement witness:

| Fact | Status |
|---|---|
| Common requirements | yes |
| Continuing infringement | no |
| Concrete recurrence | yes |
| Request and correspondence | yes |
| Strict reading | no |
| Preventive reading | yes |

Both candidates are marked `unverified` and excluded from
the set of confirmed current interpretations.

Review classification: an unresolved interpretive boundary,
potentially an interpretiveGap or constructiveLeave.
No legislativeDefect is asserted.

[Legal review](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339810547)

#### Universal and Disagreement Theorems

- `art1_support_iff`
- `art1_stop_strict_iff`
- `art1_stop_preventive_iff`
- `art1_remove_iff`
- `art1_restore_iff`
- `art1_support_no_obstruction`
- `art1_unrequested_remedy`
- `art1_noncorresponding_remedy`
- `art1_correspondence_evidence_missing`
- `art1_remedy_evidence_missing`
- `art1_remove_policy_invariant`
- `art1_restore_policy_invariant`
- `art1_stop_interpretation_disagreement`
- `art1_candidates_not_current`

### 4. Consistency with Civil Code Article 942

**Neutral review question:**

Does the provider's statutory duty to take timely and reasonable
measures to restrain unlawful conduct necessarily establish
a civil remedy against an owner under Article 1?

Article 942(2) and Article 1 perform different functions:

- Article 942(2): relevant unlawful conduct within the
  service area triggers restraint, reporting and assistance duties.
- Article 1: a corresponding civil remedy is supported against
  an owner whose violation actually obstructs property services
  and management.

Article 942(2) does not require the actor to be an owner,
or require actual obstruction or loss to have occurred.

Conversely, an owner may breach a binding contractual
obligation and actually obstruct property services without
necessarily committing a legal or regulatory violation
of the type covered by Article 942(2).

Reasonable restraint is evaluated independently of performance
of reporting and assistance duties.

Reasonable restraint does not establish performance of all
duties, nor confer administrative coercive or demolition powers.

Article 942 is not separately registered as newly covered
by this module. It serves only as a cross-provision check.

#### Theorems

- `art942_scope_iff`
- `art942_restraint_iff`
- `art942_performance_iff`
- `art942_without_art1_obstruction`
- `art942_report_evidence_missing`
- `art1_does_not_imply_art942`

### 5. Calibration Against Official Typical Cases

#### Second Batch of Typical Property Dispute Cases

Supreme People's Court, published on 2026-12-04.

https://www.court.gov.cn/zixun/xiangqing/519391.html

Case 3: Luo and Chen v. a property service company,
dispute concerning removal of interference.

The case concerns unlawful construction by owners,
reporting by the provider and reasonable restraint measures.
Under Civil Code Article 942(2), the court held that
the measures remained within reasonable and necessary limits
and rejected the owners' claims against the provider.

Calibration: reasonable restraint has a legal basis
and limits of reasonableness. Unlawful conduct does not
make every restraint measure lawful.

The claimant, direction of relief and operative legal basis
differ from those of Article 1 of the interpretation.

It is not a direct replay of an Article 1 claim for
cessation, removal or restoration.

Case 4 concerns obstruction of fire access and compensation.
It is relevant only to the independence of liability and
causation. Compensation proportions are not replayed.

#### Typical Property Service Contract Dispute Cases

Supreme People's Court, published on 2025-12-08.

https://www.court.gov.cn/zixun/xiangqing/483521.html

Case 1 concerns restrictions on access systems and lifts
as a means of collecting property service fees.

Calibration: the exercise of provider rights is subject
to legality and reasonableness.

Neither Article 1 nor Article 942 should be treated as
a general authorization for coercive self-help.

This is not a direct application of the Article 1 remedies.

#### Sample Conclusion

No direct adjudicated sample validating the three remedies
in this module was identified in the two specified sources.

Synthetic examples are not adjudicated facts.
Undisclosed facts, claims and judicial reasons are not invented.


### 6. Evidence States and Exclusions

`yes`: the modelled requirements are established.

`no`: at least one necessary condition is affirmatively absent.

`unknown`: no necessary condition is affirmatively absent,
but required evidence remains missing.

Excluded:

- Analogous application to tenants, borrowers and other
  property users under Article 4 of the interpretation.
- Charging and refund rules under Articles 2 and 3.
- Quantification of damages, allocation of compensation
  and joint and several liability.
- Administrative sanctions and coercive enforcement powers.
- Complete evidentiary burdens, procedural issues and
  temporal-law disputes.
