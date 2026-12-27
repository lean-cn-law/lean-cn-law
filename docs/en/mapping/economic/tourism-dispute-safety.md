# Safety duties and third-party harm in tourism disputes

Module `CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability`, namespace `CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability`.

The Supreme People's Court adopted its Provisions on Several Issues concerning the Application of Law in the Trial of Tourism Dispute Cases (Interpretation No. 13 of 2010) on 13 September 2010, effective 1 November 2010. The [2020 amendment and amended text](https://www.court.gov.cn/fabu/xiangqing/282621.html) (Interpretation No. 17 of 2020) was adopted on 23 December, published on 29 December, and effective 1 January 2021. This model fixes that edition and does not exhaustively determine later amendments, repeal, or temporal application. Its repository identity remains pending under `spc-fashi-2010-13`; it is not national-law coverage of the Tourism Law.

| Source | Model and result |
| --- | --- |
| Article 1(3) | `auxiliaryDefinition` separately checks a contract with the operator, assistance in performing its tourism contract, and actual provision of tourism services. The list of services is open-ended. |
| Article 7(1) | `directRule` separately takes the subject, breach of the safety duty, resulting harm, and the tourist's request, yielding the conditions for supporting that request. |
| Article 7(2) | `thirdPersonRule` separately yields third-person liability and support for a request for corresponding supplementary liability of the operator or auxiliary provider. Third-person status, causal harm, breach and request require independent assessment. |
| Article 7(1)–(2) | `combined` orders direct-request support, third-person liability, and supplementary-request support. `combined_established`, `combined_negated`, and `combined_pending` characterize the three states of each component. |

When the subject is an auxiliary provider, Article 1's definition and the specific facts must be assessed independently before supplying the subject input. Lack of a tourism contract with the tourist does not automatically make a person a third person; a procedural third party is not automatically a substantive tortfeasor. Given established third-person harm, the output for that person does not depend on breach of the safety duty; breach and a request can also support supplementary liability. Unknown facts remain unknown. Failure of these conditions does not establish immunity under other sources. The extent of corresponding supplementary liability, recourse, mixed causation, and interactions with other rules remain for legal assessment. These are conditional formal implications, not findings in an actual case.
