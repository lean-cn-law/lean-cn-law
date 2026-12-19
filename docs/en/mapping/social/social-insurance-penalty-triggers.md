## Social Insurance Law: liability triggers, fine ranges and disposition routing

Social Insurance Law of the People's Republic of China · cn_06_020 · text as amended and in force 2018-12-29 (adopted 2010-10-28) · checked 2026-12-18

Module `CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers` · namespace `CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers`

| Article | Conditions and boundaries | Proofs |
| --- | --- |
| 84 | Failure to register triggers an order to correct; failure to correct when overdue additionally triggers both fines. | `article84_established`, `article84_gates`, `article84_characterization` |
| 84 | Employer fine of one to three times the amount payable, endpoints included; a non-positive base is undetermined. | `article84FineEmployer_established`, `article84FineEmployer_gates`, `article84FineEmployer_characterization` |
| 84 | Fine on responsible personnel of 500 to 3,000 yuan, endpoints included. | `article84FinePersonnel_established`, `article84FinePersonnel_gates`, `article84FinePersonnel_characterization` |
| 85 | Refusal to issue either a termination or a dissolution certificate triggers referral handling. | `article85_established`, `article85_gates`, `article85_characterization` |
| 87 | Any of the three means used by a statutory subject to obtain fund payments triggers return and a fine; service-institution status and practising qualification separately gate agreement termination and qualification revocation. | `article87_established`, `article87_gates`, `article87_characterization` |
| 87 | Fine of two to five times the amount obtained, endpoints included. | `article87Fine_established`, `article87Fine_gates`, `article87Fine_characterization` |
| 88 | Any of the three means used to obtain benefits triggers return and a fine. | `article88_established`, `article88_gates`, `article88_characterization` |
| 88 | Fine of two to five times the amount obtained, the same range as Article 87. | `article88Fine_established`, `article88Fine_gates`, `article88Fine_characterization` |
| 89 | Any listed act triggers correction and discipline, and loss additionally triggers compensation; the mirror text ends at the colon. | `article89_established`, `article89_gates`, `article89_characterization` |
| 90 | Unauthorised change of base or rate triggers recovery for under-collection and refund for over-collection, and discipline in either direction. | `article90_established`, `article90_gates`, `article90_characterization` |
| 91 | Any of the five acts triggers recovery and discipline, and illegal gains additionally trigger confiscation. | `article91_established`, `article91_gates`, `article91_characterization` |
| 92 | Leakage of either information category by any of the five subject categories triggers discipline, and loss additionally triggers compensation. | `article92_established`, `article92_gates`, `article92_characterization` |
| 93 | Any of the three acts by a state worker in management or supervision work triggers discipline. | `article93_established`, `article93_gates`, `article93_characterization` |
| 94 | Violation of this Law constituting a crime triggers criminal liability. | `article94_established`, `article94_gates`, `article94_characterization` |

Quoted text was checked verbatim against the repository's fixed mirror norm layer (CnLawNational.N.Social.S020); the Law has 98 articles in total. Only Article 41 was previously registered and is not re-proved; Article 86 on late or underpaid contributions already has an existing module and is outside this topic, as are Articles 95 to 97 on participation and land-acquisition arrangements and Article 98 on entry into force. The Article 89 quotation ends at a colon in the mirror, so the listed acts are a single external-fact input and their exhaustiveness is not encoded. Fines are integer fen with inclusive endpoints; a non-positive multiple base or a negative fine remains undetermined. Parallel subjects, acts and dispositions are independent inputs; disjunction uses strong Kleene semantics and undetermined values propagate only where they can affect the result. Pending legal review: assessment of the amount payable and correction under Article 84, the Labour Contract Law handling under Article 85, subject categories, the scope of "etc." and qualification-revocation procedure under Article 87, benefit-fraud determination under Article 88, exhaustiveness of the listed acts and compensation scope under Article 89, base and rate change determination and recovery or refund amounts under Article 90, irregular investment determination and confiscation scope under Article 91, information-leakage determination and compensation scope under Article 92, discipline grades under Article 93, and offences and penalties under Article 94.
