## Preparing, reporting and reviewing budget drafts

Module `CnLaw.Semantics.Economic.Budget.DraftReview`, namespace `CnLaw.Semantics.Budget.DraftReview`.

[Budget Law of the PRC](https://jdjc.mof.gov.cn/fgzd/202111/t20211111_3765227.htm) (`cn_05_019`), second amendment effective 2018-12-29. On 2026-12-19 the cited passages in the Ministry of Finance text matched the pinned mirror `lexifina/china-law@8cfb75cf/法律/预算法`. Searches found no amendment adopted after 2026-08-28.

| Provision | Test and limits | Theorems |
| --- | --- | --- |
| 32.2 | A lawful government decision or administrative measure changing revenue or expenditure triggers both duties. At approval, either a missing prior proposal or a missing draft provision establishes nonperformance. | `fiscal_change_trigger`, `fiscal_draft_omission` |
| 36.2 | Compare each government revenue entry in fen. A shortfall of 1 counts, equality and an excess of 1 do not. Confirmed omission means 0 listed. Missing amounts leave the result open. Concealment requires separate inquiry. | `budget_understatement_test`, `budget_fen_neighbors`, `budget_amount_unknown` |
| 37.1 | Expenditure at every level needs both functional and economic classification. Either confirmed omission defeats the test. | `budget_dual_classification` |
| 38.1 | For general transfers check both State Council standards and calculation methods. For special transfers check breakdowns by both region and project. Establish the transfer type separately. | `transfer_standard_and_method`, `transfer_region_and_project` |
| 46.1 | For the same level’s general public budget submitted for approval, functional detail must reach the item level. Basic expenditure also needs economic detail down to the subsection level. Classification alone can fall short. With only the first depth met, unknown basic status leaves the result open. | `general_budget_detail_test`, `basic_expenditure_detail_gap` |
| 47.2 | Local government must report both the draft consolidated budget and its execution to the same-level congress during its session. Omitting execution fails the test. | `local_budget_report_test` |
| 48.1.5 | National and local congresses must scrutinize both completeness and compliance with Article 46. Both inquiries can take place even if a basic expenditure entry lacks the required economic detail. | `budget_review_both_questions`, `reviewed_despite_detail_failure` |
| 32–48 (selected tests) | Unconfirmed scope leaves every test open. | `budget_unverified_scope` |

Each test starts with a check of actor, subject matter and consistency. A mismatch, missing confirmation or conflicting records leave the answer open. Other facts may be established, disproved or unknown. The sequence relative to approval is verified externally.

The Article 46 test covers only the general public budget sentence. Article 48 takes separate evidence of scrutiny of the whole of Article 46. One compliant entry cannot establish that scrutiny occurred. Overall legality, approval and liability are outside scope.
