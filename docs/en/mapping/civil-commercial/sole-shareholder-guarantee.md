## A company’s guarantee for its sole shareholder and the separate claim of other creditors

Module `CnLaw.Findings.SoleShareholderGuarantee`, namespace `CnLaw.Findings.SoleShareholderGuarantee`.

[Audit item 27](../../../../reports/national_300_semantic_audit/03_civil_commercial.md#L352) raises an internal voting question. [Review of finding 7656e5a94321](https://github.com/lean-cn-law/lean-cn-law/issues/3882) proposes extending Article 10 of the [SPC Security Interpretation](https://www.court.gov.cn/fabu/xiangqing/282721.html) (Fa Shi [2020] No. 28, effective 1 January 2021) to ordinary single-shareholder joint stock companies. We compare ordinary guarantees governed by the [Company Law](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html) (2023 revision, effective 1 July 2024). Article 10 expressly names single-shareholder limited liability companies. The analogy awaits review.

| Facts | Textual coverage | Assuming both sentences apply by analogy |
| --- | --- | --- |
| A single-shareholder limited liability company guarantees its shareholder’s debt and pleads a defective resolution procedure to escape liability | The first sentence bars that defense | Same |
| Change only the form to a joint stock company | No express coverage in the first sentence | Defense barred even if proof of asset separation is pending |
| The joint stock company cannot pay other debts because it performed the guarantee. The sole shareholder at the time of the guarantee fails to prove asset separation. Other creditors seek joint and several liability against that shareholder | No express coverage in the second sentence | The claim is supported |
| Change only the cause of inability to pay to an unrelated event | Outside the second sentence | The second sentence still lacks a condition. Check Company Law Article 23(3) separately |
| Several shareholders controlled by the guaranteed actual controller all sign | Outside Article 10 | Still unresolved. Full recusal alone cannot establish sole ownership |

No coverage means that reading supplies no basis under Article 10. Contract effectiveness, good faith, other claims and ultimate liability require separate analysis. Each sentence can be assessed for analogy independently.

| Source and boundary | Proof |
| --- | --- |
| Company Law Article 15(3) and Interpretation Article 8(1)(3). Full recusal defeats the majority formula. Cross-multiplication alone falsely admits zero signatures at zero eligible votes. Neither signature candidate applies | `full_recusal_no_signature_conclusion` |
| Company Law Articles 60, 92 and 112. Count distinct shareholders on the complete register at the time of the guarantee, independently of promoter count. Article 112(2) expressly refers to having no shareholders’ meeting. Even assuming the [governance model](../../../../CnLaw/Semantics/CivilCommercial/Company/JscGovernance.lean) and a properly filed written decision, the [unanimous consent proposal](../../../../CnLaw/Semantics/CivilCommercial/Company/Basic.lean) and the original vote still differ | `written_decision_does_not_settle_defense`, `other_owner_blocks_both` |
| Both sentences of Article 10. Exact difference and separate witnesses for the defense and the other creditors’ claim. The proposed analogy stays outside the current set | `difference_iff`, `procedural_disagreement`, `other_creditor_disagreement`, `analogy_never_current`, `express_coverage_iff` |
| Second sentence of Article 10 and Company Law Article 23(3). Check respondent identity, causation and proof separately | `other_creditor_iff`, `independence_alone_insufficient` |
| Interpretation Article 9 requires separate disclosure review for listed companies, their publicly disclosed controlled subsidiaries and companies trading on other national securities venues approved by the State Council. Check Article 8(2) and Company Law Article 135 separately for listed companies. Refer guarantees to acquire shares in the company or its parent to Article 163 and its exceptions. No conclusion for uncertain scope, empty registers or unresolved evidence needed for the second sentence | `outside_domain_no_conclusion`, `special_or_unknown_no_conclusion`, `pending_evidence_no_conclusion` |
