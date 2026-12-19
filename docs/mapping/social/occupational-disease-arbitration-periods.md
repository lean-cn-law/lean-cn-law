## 《职业病防治法》第 49 条：职业病诊断中劳动仲裁的期限冲突与起诉起算点错位（`CnLaw/Semantics/Social/OccupationalDisease/ProcedurePeriods.lean`）

语料依据（`lexifina/china-law@8cfb75cf`）：

- 《职业病防治法》（2018-12-29 修正，全国骨架 `cn_06_015`）第 49 条：
  职业病诊断、鉴定过程中，当事人对劳动关系、工种、工作岗位或者在岗时间有争议的，可以申请劳动仲裁；
  仲裁委**应当受理并在三十日内作出裁决**（第 1 款，无延期条款）；劳动者不服裁决「依法」起诉（第 3 款）；
  用人单位不服裁决，**在职业病诊断、鉴定程序结束之日起十五日内**起诉（第 4 款）。
- 《劳动争议调解仲裁法》（2008-05-01 施行，全国骨架 `cn_09_007`）第 43 条第 1 款：
  仲裁庭自受理之日起**四十五日内**结束；案情复杂经主任批准可延期，**延长期限不得超过十五日**；
  **逾期未作出仲裁裁决的，当事人可以就该劳动争议事项向人民法院提起诉讼**。
- 同法第 50 条：对第 47 条以外的裁决不服，**自收到裁决书之日起十五日内**起诉。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 49 条第 1 款：三十日裁决上限，无延期 | `awardMaxOccupational`、`awardOccupationalModel` | — |
| 第 43 条：四十五日上限；延期后六十日上限 | `awardMaxGeneralPlain`、`awardMaxGeneralExtended`、`awardGeneralModel` | — |
| 两个上限不能同时成立：不存在既 ≤ 30 日又 ≥ 45 日的期限 | `awardMaxOccupational`、`awardMaxGeneralPlain` | `no_common_award_deadline` |
| 延期不消除冲突：60 日同样高于 30 日 | `awardMaxGeneralExtended` | `conflict_survives_extension` |
| 冲突区间：第 31–45 日同时「违反第 49 条」且「符合第 43 条」 | `awardMaxOccupational`、`awardMaxGeneralPlain` | `award_day_in_conflict_band` |
| 修法补丁：把第 49 条上限提高到四十五日后两个上限可同时成立，且任何仍低于四十五日的上限都保留冲突 | `awardMaxGeneralPlain` | `aligned_cap_is_minimal` |
| 逾期出口锚定 45 日与锚定 30 日，在第 31–45 日给出相反结论 | `outletAtGeneralLimit`、`outletAtOccupationalLimit` | `outlet_readings_disagree` |
| 用人单位窗口：自程序结束日起 15 日 | `employerWindowOpen`、`employerWindowModel` | — |
| 劳动者窗口：自收到裁决书起 15 日 | `workerWindowOpen`、`workerWindowModel` | — |
| 窗口关闭的充要条件：早于起算日或晚于起算日 +15 | `employerWindowOpen` | `employer_window_closed_iff` |
| 程序先于送达结束超过 15 日时，送达当日用人单位已无窗口 | `employerWindowOpen` | `employer_window_closed_at_service` |
| 同一份裁决，劳动者窗口开启而用人单位窗口已关闭；两窗口完全不重叠 | `workerWindowOpen`、`employerWindowOpen` | `windows_disjoint_at_service` |
| 算例：程序结束 0 日、送达 16 日，用人单位窗口在第 15 日关闭 | `employerWindowOpen`、`workerWindowOpen` | `early_end_witness` |
| 劳动者一侧始终享有完整 15 日，第 16 日关闭 | `workerWindowOpen` | `worker_window_always_full` |
| 起算点与起诉日同时后移，窗口状态不变 | `employerWindowOpen` | `employer_window_shifts` |

**第一处结构：裁决期限冲突。** 同一类劳动关系争议，第 49 条第 1 款要求三十日内裁决且不设延期，
第 43 条允许四十五日、经批准延至六十日。作为同一事项的期限上限，两者不能同时成立：
不存在既不超过三十日、又不少于四十五日的期限。落在第 31–45 日的裁决日，同时构成「违反第 49 条」
与「符合第 43 条」；延期后冲突区间扩至第 31–60 日。
逾期起诉的出口也随之分裂：锚定四十五日时第 31–45 日不可诉，锚定三十日时同一区间可诉。

**第二处结构：起算点错位。** 第 49 条第 4 款把用人单位的起诉窗口锚定在「诊断、鉴定程序结束之日」，
而仲裁按第 1 款发生在「诊断、鉴定过程中」。程序可以先于裁决送达结束：若相隔超过十五日，
用人单位的窗口在裁决送达前就已关闭，而劳动者自送达当日起仍有完整十五日。
同一份裁决，双方窗口可以完全不重叠。程序结束日整体后移时，用人单位窗口随之平移。

**建模边界**：日数以受理、送达或程序结束之日为第 0 日。不判断个案中程序何时结束，不判断应采用哪一种期限读法，
也不评价该差异是否为立法有意设计。「依法」是否另指其他规定留待法学复核。
两处结构均只作文本与算术核对，不登记为缺陷。

## 查重与覆盖说明

- `Procedural/LaborArbitration/Period.lean` 覆盖《劳动争议调解仲裁法》第 43 条本身的四十五日、延期与中止重算，
  不涉及与第 49 条三十日上限的冲突，也不涉及职业病诊断中的双方起算点差异。
- `Social/LaborDisputes/` 各模块处理劳动争议司法解释的当事人、管辖与支付令，不涉及本条。
- `Social/CareAndAccess/Work.lean` 覆盖《职业病防治法》第 35 条第 2 款职业健康检查，与本条无重叠。
- 统一缺陷账本中《职业病防治法》零条目；开放 PR 中无职业病防治专题。
- `data/semantic_coverage` 此前仅登记该法第 35 条；本专题新增第 49 条。

## 复验

```sh
lake env lean CnLaw/Semantics/Social/OccupationalDisease/ProcedurePeriods.lean
python scripts/semantic_coverage.py --law-id cn_06_015
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
