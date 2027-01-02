## How much would it take for creditors to catch up after termination of plan execution?

Module `CnLaw.Examples.BankruptcyCatchUpBudget`, namespace `CnLaw.Examples.BankruptcyCatchUpBudget`.

[Objection to civil and commercial review item 17](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644015999) questions whether every creditor of the same rank must wait. The [existing analysis](bankruptcy-plan-distribution.md) distinguishes exact equality from allowing those with lower recovery rates to catch up first. Holding one creditor's recovery fixed, we ask how much cash the other creditors need for that creditor to pass the ratio test after top-ups.

Under Article 93(2)–(3) of the [Enterprise Bankruptcy Law](https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml) (effective 1 June 2007), assume the court has terminated execution of the reorganisation plan and earlier payments stand. Use a complete same-rank list with unreduced cumulative payments and positive original claim amounts before adjustment, in fen. Top-ups cannot exceed outstanding claims. Unused funds are allowed. Whole-fen settlement is a stress-test assumption. Article 114 allows the creditors' meeting to decide otherwise on the form of distribution. The plan, court approval and execution under Articles 115–116 require separate review.

Fix the selected creditor's recovery at p/q. For a peer already paid a fen on a claim of c fen, reaching or exceeding p/q takes at least ⌈p×c/q⌉ − a fen, floored at zero. Suppose the selected creditor has received CNY 100 on a claim of CNY 300. Two peers owed CNY 100 each have received nothing. Each needs CNY 33.34, or CNY 66.68 in total. Rounding up only after pooling gives CNY 66.67, one fen short. Exact equality at the fixed rate is impossible in whole fen for these two claims.

| Test | [Proofs](../../../../CnLaw/Examples/BankruptcyCatchUpBudget.lean) |
| --- | --- |
| Minimum per claim, zero top-up, cap and divisibility for exact equality | `gap_le_iff`, `gap_zero_iff`, `gap_capped`, `exact_gap_iff` |
| Reaching at least the selected rate is feasible iff the selected creditor has a balance, no peer is overpaid and the budget covers the sum of individual gaps | `catch_up_budget_iff` |
| Exact equality is feasible iff the selected creditor has a balance, the budget covers the gaps, no peer is above the target and all target amounts are whole fen | `exact_budget_iff` |
| Reordering preserves cost. With valid accounts and zero budget, the test reduces to the existing catch-up condition | `same_cost_of_perm`, `zero_budget_iff` |
| CNY 29.99 versus 30 for three CNY 100 claims at 20%, 10% and 0%, and separate rounding at one third | `one_fen_short`, `separate_rounding` |

Both readings await legal review. The comparison concerns possible closing balances only. Payment sequencing, legality of a proportional distribution plan and available estate assets remain outside the proof.
