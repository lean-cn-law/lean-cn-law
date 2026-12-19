---

## 《中华人民共和国森林法》木材经营加工台账义务与法律责任衔接

[《中华人民共和国森林法》](https://flk.npc.gov.cn/)（2019年12月28日修订，2020年7月1日起施行；全国骨架 `law_id` `cn_07_002`，核对日期 2026-12-15）。
模块 `CnLaw.Semantics.Ecology.Forestry.TimberLedger`，定理前缀 `CnLaw.Semantics.Forestry`。关联[法学复核认领 #447](https://github.com/lean-cn-law/lean-cn-law/issues/447)。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第65条第一句 | 木材经营加工企业负有建立原料和产品出入库台账义务；未建立台账即义务违反状态成立。 | `ledgerDuty_iff`、`ledger_only_gap`、`timberCandidates_unverified`、`timberCandidates_disagree` |
| 第65条第二句 | 任何单位和个人不得收购、加工、运输明知是盗伐、滥伐等非法来源的林木；行为与“明知”要件并列，未知不推定。 | `illegalSourceBreach_iff` |
| 第66条 | 县级以上林业主管部门的监督检查与依法查处职责限于法定范围，本身不创设具体处罚种类幅度。 | `supervisionAuthority_iff` |
| 第70条第2款 | 上级责令或直接处罚须以存在具体应作出处罚决定依据为前提；台账违反而无第65条第二句非法来源要件时不自动触发。 | `ledger_only_no_superior_sanction` |
| 第78条 | 非法来源经营成立时责令停止、没收；罚款以林木价款三倍以下为限，价款未核定时保留待定，三倍整数点计入。 | `art78Remedy_iff`、`art78_fine_boundaries`、`art78_unverified_price`、`illegal_source_triggers_art78`、`timberExamples` |

合成回归固定其他事实，分别改变企业身份、台账、明知、主管机关、价款与拟罚款额：仅未建台账且无非法来源经营时，本模块内的衔接空白标记成立而第78条处罚不触发；明知为否定或未定时，第78条不触发或保留待定；价款三倍整点许可、三倍加一分否定，价款 `none` 且违法成立时罚款许可待定。第66条监督检查职责被明确排除为独立处罚依据。

价款与拟罚款额以非负整数分计；零基数仅作边界验算。未判断台账具体内容/保存期限、非法来源林木的实体认定、第70至81条全部处罚条款及其他配套规范；第70条第2款仅以第78条作为已建模的具体处罚依据示例。两项候选解释（本法内衔接空白与配套规范补充）均登记为未核状态，不进入现行规则集；后者以“本法之外另有配套罚则”为未经核实的外部事实前提。第65条第一句台账义务违反在本法内缺少直接可责后果的线索（`131b2ed7fa42`）**待法学复核**，不擅自认定 `legislativeDefect`/`interpretiveGap`/`constructiveLeave`。
