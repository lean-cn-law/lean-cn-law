## 旅行社从网上经营到行程中的告知义务

模块 `CnLaw.Semantics.Economic.Tourism.AgencyDisclosure`，命名空间 `CnLaw.Semantics.Tourism.AgencyDisclosure`。

[《中华人民共和国旅游法》](https://lyfw.mct.gov.cn/site/special/details?id=1599)（`cn_05_045`）采用 [2018-10-26 第二次修正并施行的版本](https://www.guide.gov.cn/zwgk/fdzdgknr/flfg/gjfg/content_595519)。2026-12-19 核对，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/旅游法` 一致。[2026-11-06 修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)不涉及本法。检索 2026-08-28 以后公开资料，未发现通过的新版本。

| 条款 | 要核实的事实与结果 | 证明 |
| --- | --- | --- |
| 48(1) | 网络经营旅行社业务时分别查许可和主页标明。即使有许可，主页未标或位置不显著仍有遗漏。经营待核时，许可与展示各自满足才排除相应欠缺，否则该项待核。 | `online_display_defect`, `online_business_pending` |
| 48(2) | 网站发布旅游经营信息即须保证真实、准确。仅发布而未经营旅行社业务，信息不准确仍可认定本款要求未满足。 | `website_accuracy_check`, `publishing_without_online_sales` |
| 57 | 旅行社组织和安排旅游活动，两项成立即应与旅游者订约。已订约消除未履行状态，义务仍曾触发。 | `tour_contract_trigger` |
| 59 | 回查旅行社首次向旅游者提供行程单的时刻。相对行程开始为 −1、0、+1 个时间单位时，只有 −1 及时。查明未提供与证据不足分开。 | `itinerary_strict_order`, `itinerary_start_boundary`, `itinerary_absence_evidence` |
| 60(1) | 旅行社委托其他旅行社代理销售包价旅游产品并订立相应包价合同，须同时载明委托社和代理社基本信息。缺任一方即有遗漏。记载情况不影响义务触发。 | `agency_pair_clear`, `agency_pair_trigger`, `agency_pair_omission` |
| 60(2)–(3) | 依法委托接待须在包价合同载明地接社基本信息，安排导游服务须载明费用。可以一项漏载、另一项已载。触发后记载不明则待核。 | `local_and_guide_entries`, `unrecorded_service_evidence` |
| 61 | 旅行社须提示团队旅游者按规定投保人身意外伤害保险。签了合同仍可能未提示，实际投保另查。 | `group_prompt_evidence`, `signed_tour_prompt_still_due` |
| 62(1) | 订立包价合同时逐类核对不适宜情形、安全注意事项、依法减免责任信息、目的地注意事项及依中国法律不宜参加的活动等、法律法规另定事项。任何一类明确遗漏，其他类待核也不改变遗漏。 | `signing_notice_complete`, `signing_notice_missing` |
| 62(2) | 履行中遇到前款事项，旅行社仍应向旅游者告知。即使订约时已全部告知，途中遇到安全事项未告知仍有遗漏。 | `renewed_notice_omission` |
| 48、57、59–62 | 主体不符、适用范围不明或材料冲突时，各判断返回待核。 | `disclosure_scope_pending` |
| 62(1)–(2) | 同一合同既确认未订立又确认履行中遇有事项，两阶段均待核。除该冲突外，订约状态决定首次触发，五类记录用于判断首次遗漏。即使订约待核或先前漏告，本次触发和遗漏仍只看履行中是否遇到及是否告知。 | `conflicting_performance_records`, `notice_stage_results` |

**如何读结果**

除第48条第1款分别输出两项欠缺、第59条输出是否及时外，逐项先看义务是否触发，再看是否已触发而未履行。否定后一项可能仅因义务未触发。首个输入由核验者确认主体、范围和证据一致性，冲突时传待核。第60条第2款把委托合法性作为外部事实。第62条第1款第4项保留开放范围，第5项另查适用规范。只有核实无适用内容才可按该类齐备处理。

第59条只核首句。在行程开始时或以后回查，用同一精度的整数时差比较，不能分辨先后的同日记录按缺证处理。行程单的合同地位、第58条书面内容和第69条委托履行条件均不在此次判断内。上述反例针对误读，不据此认定法律缺陷。

与主干[旅行社信息专题](https://github.com/lean-cn-law/lean-cn-law/blob/main/CnLaw/Semantics/Economic/Tourism/TravelInformation.lean)对照时，第59条沿用严格早于行程开始的判断，另区分查明未提供与缺证。第60条把两社逐一核查的结果汇总，地接社信息和导游费仍分别判断。第61条同样只核参团与提示。第62条汇总订约时五类告知，将主干分查的合同履行与遇到事项合为“履行中遇到”，并列两阶段结果，另查上述记录冲突。
