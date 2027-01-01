## People's Mediation Law Art. 33: Judicial Confirmation, Enforcement Application and Remedies After Invalidity Confirmation

[People’s Mediation Law of the PRC, Article 33](https://fgw.sh.gov.cn/cmsres/6c/6c41bbe31a934271a09e30984f4188ba/e75020c51dac6f453738d047d0120f01.pdf#page=6) (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01).

Module `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation` · namespace `CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Paragraph 1, application | Committee mediation, joint assessment of need, timely joint filing. | `art33_confirmation_application_iff`, `art33_confirmation_application_negated_iff`, `art33_confirmation_application_edges` |
| Paragraph 1, review | Qualifying application, timely court review and lawful determination. | `art33_court_review_iff`, `art33_court_review_negated_iff`, `art33_court_review_edges` |
| Paragraph 2 | Committee origin, validity and refusal or incomplete performance. | `art33_enforcement_application_iff`, `art33_enforcement_application_negated_iff`, `art33_enforcement_application_edges` |
| Paragraph 3 | Committee origin and invalidity, regardless of performance. | `art33_invalidity_remedies_iff`, `art33_invalidity_remedies_negated_iff`, `art33_invalidity_remedies_edges` |
| Paragraphs 2 and 3, terms | Validity and invalidity refer to their own paragraphs. Absence and uncertainty are evidence states. | `art33_finding_sources` |
| Paragraphs 2 and 3 | One finding cannot enable both routes simultaneously. | `art33_routes_exclusive` |

At each stage, check that the agreement arose from mediation by a people’s mediation committee. A private settlement lacks this basis under Article 33. Other procedures require separate analysis.

The parties may choose to apply. For an actual application, both must consider confirmation necessary and jointly apply to a people’s court within thirty days of effectiveness. The effective starting point and elapsed days are verified externally. The ordinary count leaves disputed commencement and special extensions outside scope. Court performance requires a qualifying application, timely review and a lawful determination of effect. Either a valid or an invalid finding can satisfy the last element.

Later options depend on the court’s finding for the same agreement. The filing date alone cannot supply that finding. After confirmation of validity, refusal or incomplete performance by one party permits the other to seek compulsory enforcement. After a finding of invalidity, the parties may amend or replace the agreement through people’s mediation or sue in court. Actual use of these options and the outcome are separate questions.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第033条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-judicial-confirmation.json`](../../../../data/semantic_coverage/people-mediation-judicial-confirmation.json).
