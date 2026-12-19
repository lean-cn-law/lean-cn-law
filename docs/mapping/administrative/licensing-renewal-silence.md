## 《行政许可法》第 50 条第 2 款与第 70 条第（一）项：视为准予延续的效力与注销衔接（`CnLaw/Semantics/Administrative/Licensing/RenewalSilence.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，全国骨架 `cn_04_043`，2019-04-23 修正施行）：

- 第 50 条第 2 款：「行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定；**逾期未作决定的，视为准予延续**。」
- 第 70 条第（一）项：「行政许可有效期届满未延续的」，行政机关应当办理注销手续。

本模块把这两条接起来核验，不判断个案是否应当准予延续，也不判断申请是否在届满 30 日前提出（第 50 条第 1 款的申请期已有既有证明 `licensing_art50_short_permit_deadline_before_grant`）。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 50 条第 2 款：逾期未作决定与明示准予延续同效，明示不予延续不同效 | `Decision`, `deemedGranted`, `art50p2Model` | `deemed_iff` |
| 第 70 条第（一）项：注销以「届满」与「未延续」同时成立为前提 | `cancellationDue`, `art70p1Model` | — |
| 衔接一：视为准予延续后，第 70 条第（一）项的注销条件不成立 | `deemedGranted`, `cancellationDue` | `deemed_grant_blocks_cancellation` |
| 衔接二：已届满时，只有「已决定且不予延续」才落入第 70 条第（一）项 | `deemedGranted`, `cancellationDue` | `cancellation_iff_refused`, `refusal_triggers_cancellation` |
| 视为准予延续后的期间：条文未写，并列「接续剩余期限」与「按原期长度重新计算」两种候选 | `continuedExpiryRemainder`, `continuedExpiryFullTerm` | `period_readings_disagree`, `period_readings_witness`, `period_readings_disagree_on_used` |
| 两项期间候选均标记 `unverified`，不进入现行规则集 | `remainderCandidate`, `fullTermCandidate`, `periodCandidatesModel` | `period_candidates_pending` |

**为什么「视为准予延续」不是终点**：该款只解决「许可是否继续有效」，没有写延续到哪一天。
按「延续」的字面接续原剩余期限，与按原有效期长度重新计算，在已用去正数日数时给出不同届满日
（算例：原届满日 100、原期 30 日、已用 20 日，前者 110、后者 130）。
这不是算术瑕疵，而是条文未规定的期间计算规则；本模块并列两种读法，不擅自择一。

**建模边界**：`Decision` 的 `decided`/`granted` 只记录届满前是否作出决定及决定内容，均为外部核定事实；
`deemedGranted` 只表达该款的拟制效果，不判断逾期未决是否另生程序责任、是否需换发证件，也不涉及第 8 条的补偿与第 70 条其余五项事由。
本模块不认定该现象属于 `legislativeDefect`、`interpretiveGap` 还是 `constructiveLeave`，留交法学复核。

## 查重与覆盖说明

- `CnLaw/Semantics/Administrative/Licensing/Intake.lean` 覆盖第 32 条第 1 款、第 82 条（申请受理与补正期限），与本专题的第 50、70 条不重叠。
- `CnLaw/Semantics/Administrative/Licensing/LicenseRevocation.lean`、`LicenseWithdrawal.lean` 分别覆盖第 69 条撤销与第 8 条撤回，均不涉及延续拟制与注销衔接。
- `CnLaw/Findings/NationalAudit/Administrative.lean` 的 `licensing_art50_short_permit_deadline_before_grant`（线索 `e9757eca06f3`）只证明第 50 条第 1 款「届满 30 日前申请」在有效期不足 30 日时截止日早于取得日，与本专题的第 2 款拟制及第 70 条注销是不同命题。
- 统一缺陷账本中未见以第 50 条第 2 款或第 70 条第（一）项为对象的其他线索。
- `data/semantic_coverage/baseline.json` 此前只登记该法第 32 条一条，本专题新增第 50、70 条两条。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Licensing/RenewalSilence.lean
python scripts/semantic_coverage.py --law-id cn_04_043
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
