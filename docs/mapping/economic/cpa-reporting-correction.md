---
title: 《注册会计师法》执业报告应当知道条款与备案纠错期限
---

# 《中华人民共和国注册会计师法》第21、26条专题

[《中华人民共和国注册会计师法》](https://flk.npc.gov.cn/)（2014年8月31日修正施行，现行有效，`cn_05_017`，全国骨架 `CnLawNational.S.Economic.S017`；核对日期 2026-12-15）。
关联[经济法法学复核认领 #445](https://github.com/lean-cn-law/lean-cn-law/issues/445)。
Lean 模块：`CnLaw.Semantics.Economic.CertifiedPublicAccountant.Reporting`，命名空间 `CnLaw.Semantics.Economic.CertifiedPublicAccountant`。

本模块合批核对两条待法学复核线索：`48d1e3341f2f`（第21条第3款“前款所列行为”“前款规定”指代含混）与 `20c12fe1d2d9`（第26条第3款重新审查期限、审查期间原批准效力及逾期后果未定）。所有候选解释均标记 `unverified`，仅证明同案分歧，不认定 `legislativeDefect`；金额以非负整数分计，日数以起算日为第0日，三十日含第30日、第31日越界。

| 条款 | 模型内容与核验结论 | 公开定理 |
| --- | --- | --- |
| 第14条 | 第1款列明四类审计业务：审查企业会计报表并出具审计报告；验证企业资本并出具验资报告；办理企业合并、分立、清算事宜中的审计业务并出具有关报告；法律、行政法规规定的其他审计业务，四类择一由 `auditBusinessWithinScope` 显式建模。第2款注册会计师依法执行审计业务出具的报告具有证明效力，身份、执行审计业务、依法出具三项前提须同时成立。 | `audit_business_iff`、`probative_value_iff` |
| 第21条第1款 | 执行审计业务必须按执业准则、规则确定的工作程序出具报告；执行审计且未按程序即构成违反。 | `work_procedure_violation_iff` |
| 第21条第2款 | 按官方全文逐项核验四项报告禁止行为：（一）明知重要事项财务会计处理与国家规定相抵触而不予指明；（二）明知财务会计处理直接损害报告使用人或其他利害关系人利益而隐瞒或作不实报告；（三）明知财务会计处理会导致报告使用人或其他利害关系人重大误解而不予指明；（四）明知会计报表重要事项有其他不实内容而不予指明。显式四项模型任一项成立且系出具报告时即触发；通用列表接口空表不触发。 | `report_prohibition_four_iff`、`report_prohibition_iff`、`report_prohibition_empty` |
| 第21条第3款 | 并列四种候选：字面紧邻第2款（要求委托人实施注册会计师报告行为，主体错配）、体系解释指第2款各项所指向的委托人基础财务会计行为、仅指第1款相关事项、包括全部前款行为。第2款所载清单须结合执业准则判断的“应当知道”保留为外部事实；同案中四候选分别翻转，全部未核验，不择一作为现行规则。 | `article21_candidates_unverified`、`article21_underlying_iff`、`article21_all_prior_iff`、`article21_candidate_splits` |
| 第23条 | 会计师事务所可以由注册会计师合伙设立；合伙债务按出资比例或协议约定以各合伙人财产承担，合伙人另负连带责任。出资比例、协议及清偿顺序另核。 | `partnership_liability_iff` |
| 第25条 | 第1款设立会计师事务所由省、自治区、直辖市人民政府财政部门批准。第2款申请者应报送七项文件材料：申请书；名称、组织机构和业务场所；章程及有合伙协议时的合伙协议；注册会计师名单、简历及有关证明文件；主要负责人、合伙人姓名、简历及有关证明文件；负有限责任的会计师事务所出资证明；审批机关要求的其他文件，七项齐备由 `filingDocumentsComplete` 显式建模。 | `establishment_approval_iff`、`filing_documents_iff` |
| 第26条第1款 | 审批机关自收到申请文件之日起三十日内决定批准或不批准；第30日含本数，第31日越界，决定不得早于收到申请文件之日。 | `decision_deadline_boundaries`、`decision_not_before_receipt` |
| 第26条第2款 | 省级财政部门批准的会计师事务所应报国务院财政部门备案；备案义务以批准为触发。 | `filing_duty_iff` |
| 第26条第3款 | 国务院财政部门发现批准不当的，应自收到备案报告之日起三十日内通知原审批机关重新审查；通知期限自收到备案报告起算，不因发现日另行起算。重新审查完成期限并列三种候选（无期限、类推三十日、参照第41条第2款六十日），在通知后第31至60日及第60日后产生分歧。审查期间原批准效力并列“继续有效”与“暂停效力”候选；逾期通知后果并列“仍须重审”与“失权终止”候选。全部未核验。 | `notification_deadline_boundaries`、`notification_requires_improper`、`rereview_candidates_unverified`、`rereview_no_cap_arbitrary`、`rereview_cap_boundaries`、`rereview_timing_split`、`review_effect_unverified`、`review_effect_split`、`late_notice_candidates_unverified`、`late_notice_split`、`late_notice_timely_agree` |
| 第27条 | 设立分支机构须经分支机构所在地的省、自治区、直辖市人民政府财政部门批准。 | `branch_approval_iff` |
| 第39条 | 会计师事务所、注册会计师违反第20、21条的行政警告、没收违法所得、情节严重附加暂停或撤销、吊销；故意出具虚假报告构成犯罪的刑事转致；并处罚款一倍以上五倍以下，一倍、五倍含本数，五倍加一分或正基数少一分越界，零基数仅零额落入区间。 | `fineBand_iff`、`fineBand_boundaries`、`firm_sanction_iff`、`cpa_sanction_iff`、`criminal_reference_iff` |
| 第40条 | 单位未经批准承办第14条规定注册会计师业务的，责令停止违法活动、没收违法所得，并可处违法所得一倍以上五倍以下罚款；三项违法前提与倍数区间分别核验。 | `unapproved_unit_iff` |

**合成回归。** 第21条固定“应当知道”成立，只改变委托人基础行为、字面第2款行为与第1款范围事实：体系说有/字面说无、第1款说无/全部前款说有、第1款说有/体系说无分别翻转。第26条固定通知日为第0日，第30日、第60日分别落在三十日、六十日候选末日内，第31日、第61日越界；第100日完成在无期限候选通过而在三十日候选不通过，第40日完成在三十日候选不通过而在六十日候选通过。第39条罚款基数100分时100分、500分可罚，501分、99分越界；零基数仅0分在区间内。第39、40条各项前提分别单独改变，未以单点算例替代全称定理。

**未建模与待法学复核边界。** 既有 `CnLaw/Semantics/Economic/MarketDuties/Organizations.lean` 覆盖第24条第1款，本模块不重复、不修改。第14条第1款、第21条第2款、第25条第2款已按官方现行完整文本补入逐项引文与显式模型；第20条、第22条等未建模且不编造项文。未建模第16、17、18、19、28、31、32、35、37、41、42条等；不判断具体执业准则、违法所得计算口径、裁量、送达与工作日顺延、跨法适用及2027年修改决定。所有候选解释 `unverified`，待法学复核与有权解释核查，尚待独立 Norm 对照。
