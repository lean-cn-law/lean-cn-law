## 《人民武装警察法》第 45 条：以违法所得为唯一基数的罚款与四类行为的错配（`CnLaw/Semantics/Administrative/ArmedPolice/ProceedsBasedFine.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，《人民武装警察法》，全国骨架 `cn_04_053`，2020-06-21 施行）：

> 非法制造、买卖、持有、使用人民武装警察部队专用标志、警械装备、证件、印章的，
> 由公安机关处十五日以下拘留或者警告，**可以并处违法所得一倍以上五倍以下的罚款**。

本模块只做文本与算术核对，不判断个案是否确有违法所得、违法所得如何计算，也不判断「可以并处」在执法实践中如何裁量。
`0` 表示经核定没有违法所得，与「违法所得未查明」分开，后者不属于本模块的输入。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 45 条：罚款区间为所得的一倍以上五倍以下 | `fineRange`、`art45Model` | `lower_bound_is_proceeds`、`upper_is_five_times` |
| 没有违法所得时区间坍缩为零到零 | `fineRange` | `no_proceeds_no_fine` |
| 区间退化为单点当且仅当所得为零，一元所得即为真区间 | `fineRange` | `degenerate_iff_zero`、`one_yuan_witness` |
| 罚款没有绝对上限，随所得线性增长 | `fineRange` | `no_absolute_ceiling`、`range_monotone` |
| 四类行为共用同一基数；持有、使用型不产生所得 | `fineRangeFor`、`conductModel` | `non_producing_conduct_never_fined` |
| 制造、买卖型的区间与基数一致 | `fineRangeFor` | `producing_conduct_fined` |
| 同一罚则下两类行为的罚款后果相差一个量级 | `fineRangeFor` | `conduct_split` |

**结构**：本条把制造、买卖、持有、使用四类行为放进同一罚则，但罚款的唯一基数是「违法所得」。
制造与买卖通常产生收益，罚款区间为 `[所得, 5 × 所得]`；持有与使用本身不产生收益，所得为零，区间坍缩为 `[0, 0]`，
罚款分支不产生任何金额，本条对这两类行为实际只剩「十五日以下拘留或者警告」。
与此同时，罚款没有绝对上限，买卖型违法的罚款上限随所得无限增长，而主罚不随所得变化。

**建模边界**：金额以元计，`Nat` 表示非负整数。`conductModel` 的行为类型由外部核定，
本条未定义「制造、买卖」与「持有、使用」在个案中的界线，也不判断某类行为是否可能同时产生收益。

## 查重与覆盖说明

- `data/semantic_coverage` 此前对《人民武装警察法》零登记（51 条）；本专题新增第 45 条，全国登记法律数由 289 升至 290。
- 统一缺陷账本中无该法任何线索；开放 PR 中无人民武装警察法专题。
- `AdministrativePenalty/UnboundedDiscretionaryFine.lean`（PR #2646）处理的「无幅度罚款」是条文本未给幅度，与本条的「幅度随基数坍缩为零」是两种不同结构。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/ArmedPolice/ProceedsBasedFine.lean
python scripts/semantic_coverage.py --law-id cn_04_053
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
