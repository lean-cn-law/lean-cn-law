## 同样没有职业禁止起算日，学校行政人员的两起案件差在哪里？

模块与命名空间为 `CnLaw.Findings.NationalAudit.SchoolStaffOccupation`。[刑法第 2 项](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-8034945783)讨论缓刑期满能否作为起算日。[补充复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-7726461476)提出先核对教职员工犯罪的特别规定。[本次对照](../../../CnLaw/Findings/NationalAudit/SchoolStaffOccupation.lean)把法院面对的犯罪事实、招聘单位查到的记录和在职期间发现的行为分开。

### 法院先核哪一项

假设中学行政人员利用职业便利犯罪，被判处有期徒刑一年，宣告缓刑二年。考验期顺利届满，原判刑罚不再执行。拟核对的岗位需要密切接触未成年人。为比较一般职业禁止，假定有预防再犯罪的需要，拟定期限三年，其他特别限制已排除。

| 本案已核实的犯罪类别 | 《意见》第三条第一款 | 同一工作的一般职业禁止 | 三种读法能否给出日期 |
| --- | --- | --- | --- |
| 暴力伤害犯罪 | 应判决禁止从事密切接触未成年人的工作 | 排除 | 三种均无一般期限可算 |
| 已核实为该款以外的其他犯罪 | 这项条件不成立 | 满足本例的一般条件，是否宣告仍由法院裁量 | 文义未列起点，两个补正意见分别取判决确定日和期满日 |
| 是否属于该款所指其他同类犯罪还不清楚 | 待核 | 本例待核 | 暂无输出 |

第一、二行在文义函数中都得到 `none`。只有第二行出现起算解释的分歧。将日期标号设为 12 和 742，分别表示已核实的判决确定日和期满日，两个候选输出为 `(12, 36)` 和 `(742, 36)`，第二个数是月数。标号只区分事件，期限按历法另核。其他法律、行政法规的限制继续检查。第 72 条第 2 款的缓刑考验期内禁止令也须单查。

[第 37 条之一的一般模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBridgesAndSpecialStatutes.lean)已提供特别规定输入。本次按同一工作将本案分类与原有输入合并核对。当且仅当第一款特别情形已排除、一般条件成立、缓刑顺利期满且两项日期均在时，文义没有日期而两种补正都有日期。法院是否实际作出判决、两种补正何者可采和其他职业的范围留待核实。

### 学校作为用人单位还要查什么

另取一名应聘者。中学是[第 130 条第 1 项所列单位](../../../CnLaw/Semantics/Social/MinorsProtectionLaw/GeneralProvisions.lean#L561-L598)。学校须向公安机关、人民检察院查询，即使排除了相应的犯罪记录，还要看是否发现所列行为的违法记录。

| 暴力伤害违法记录，其他相关记录均排除 | 查询义务 | 第 62 条第 1 款的录用禁令 |
| --- | --- | --- |
| 已发现 | 有 | 不得录用 |
| 尚待核实 | 有 | 待核 |
| 已排除 | 有 | 本项未触发 |

在职时每年定期查询。查询未发现，但通过其他方式已经查明相应行为，仍须及时解聘。只有未经核实的线索时，解聘条件待核。[招聘和在职模型](../../../CnLaw/Semantics/Social/MinorsProtection/Safeguards.lean#L251-L307)要求先核实单位范围。单位不属该类或身份不明时，这个入口保留待核。

### 法源与复验

- [两高、教育部《关于落实从业禁止制度的意见》](https://www.court.gov.cn/zixun/xiangqing/378891.html)，[法发〔2022〕32 号](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1779/202211/t20221111_984530.html)，2022 年 11 月 10 日印发。第一、三、九条分别涉及一般规定、犯罪类别和教职员工范围。案例固定为学校行政人员。
- [未成年人保护法](https://jyt.jiangsu.gov.cn/art/2024/5/13/art_57832_11242137.html)，2024 年 4 月 26 日修正，第 62 条、第 130 条第 1 项。四类明列行为外的同类性由外部核实，关键词本身不足以作出认定。
- [刑法](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250311_1958931.html)，2023 年 12 月 29 日修正，2024 年 3 月 1 日施行。第 37 条之一、第 72、76、77 条。[期限模型](../../../CnLaw/Semantics/Criminal/Sentencing/OccupationalBan.lean)按整年核对三至五年，与一般模型的整月算法在整年输入上一致。

| 核对内容 | 证明 |
| --- | --- |
| 特别规定的范围与证据缺口 | `special_iff`, `other_crime_iff`, `general_status`, `general_iff`, `incomplete_classification` |
| 一般窗口的排除、分歧范围、示例与整年换算 | `special_excludes_all_dates`, `gap_iff`, `no_window_two_reasons`, `years_match_months` |
| 招聘查询和录用禁令 | `hiring_evidence`, `hiring_bar_iff`, `either_record_suffices`, `hiring_without_criminal_judgment` |
| 在职查验与解聘 | `annual_and_dismissal_iff`, `independent_discovery` |
