# Formalization Mapping: 2015 Four-Ministry Opinion on Domestic Violence Crimes (`Fa Fa [2015] No. 4`)

- **Module Path**: `CnLaw/Semantics/Criminal/GeneralProvisions/DomesticViolenceCriminalOpinion2015.lean`
- **Namespace**: `CnLaw.Semantics.Criminal.GeneralProvisions.DomesticViolenceCriminalOpinion2015`
- **Primary Source**: *Joint Opinion on Handling Domestic Violence Criminal Cases* (`Fa Fa [2015] No. 4`, issued 2015-03-02, 25 items, pending key `fafa_2015_4`)
- **Bridged Modules**: `AbuseOfFamilyMembersCrime` (Criminal Law Art. 260), `PersonalRightsAndSelfDefense` (Criminal Law Art. 20)

## I. Rule and Theorem Mapping

| Items | Core Models & Theorems | Legal Meaning & Verification Scope |
| :--- | :--- | :--- |
| Items 6, 9 | `art6DvTrackRouting`, `art9ProxyProsecutionAllowed`, `art6_art9_verified` | Criminal/administrative/civil track routing and tiered proxy prosecution (requiring complaint-only status on the coercion/threat branch) |
| Item 17 | `art17AbuseAggravatedCircumstances`, `art17AbuseVsIntentionalHarm`, `art17AbandonmentVsHomicide`, `art17_charge_boundaries_and_art260_bridge` | Bridges Art. 260 abuse thresholds and separates abuse vs. intentional injury/homicide and abandonment (general rule) vs. intentional homicide |
| Items 19–20 | `art19DvSelfDefenseBridge`, `art20LongTermDvMitigation`, `art19_art20_verified` | Bridges Art. 20 self-defense/excessive defense and models discretionary "relatively minor circumstances" requiring both non-especially-bad circumstances and non-especially-cruel means |
| Items 22–23 | `art22_23ProtectiveMeasuresAndGuardianshipRevocation`, `art22_23_verified` | Notice to revoke abusive guardian's status and criminal liability for violating protection orders (Item 21 restraining orders not modeled) |

## II. Scope & Three-Valued Semantics Statement

- Leaves open Anti-Domestic Violence Law PRs untouched and does not substitute for judicial fact-finding on cruelty, severity, or prior abuse history.
- In three-valued strong Kleene predicates, an undetermined input keeps the output undetermined only when it can still affect the result, rather than silently collapsing to negated (strong Kleene semantics is not a criminal standard of proof).
