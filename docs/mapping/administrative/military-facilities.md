## 《军事设施保护法》区域划定、审批层级、征求意见期限与罚则对照核验（第 11、15、18–19、23–24、28、34、36、38、40、55–57、69–70、72 条）

`CnLaw/Semantics/Administrative/MilitaryFacilities/ProtectionAndApprovals.lean` 基于全国人大官方公布文本《中华人民共和国军事设施保护法》（`cn_04_016`，2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议修订，中华人民共和国主席令第八十七号公布，2021 年 8 月 1 日起施行；[中国人大网官方全文](http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311891.html)，与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字一致，23 条公开定理，零 `sorry`、零自定义公理），对其施行日期与附则适用范围、禁区/管理区及外围安全控制范围划定权限、陆地/水域禁止活动与军队审批层级阶梯、规划建设项目 30 日/90 日征求意见期限与审批门控、设施拆除/迁建/改建/改作民用及军民合用分级审批、作战工程保护与第七章罚则对照进行纯 Lean 4 建模与验证；同时在 `data/semantic_coverage/military-facilities.json` 补登记既有模块 `CnLaw/Findings/NationalAudit/Administrative.lean`（来源 PR #1716）关于第 34 条与第 57 条边防海防管控设施搭建民用设施缺口的公开定理 `militaryFacilities_art34_art57_build_facility_gap`。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 72 条：2021 年 8 月 1 日施行及临界日期分界（`20210731` 未施行、`20210801` 施行） | `effectiveDate`, `inForceOn` | `art72_in_force_iff`, `art72_effective_cliff_concrete` |
| 第 69、70 条：武警部队所属军事设施“适用本法”与国防科技工业重要武器装备设施“参照本法有关规定执行”分流 | `SpecialFacilitySubject`, `ApplicationMode`, `applicationModeOf` | `art69_art70_application_mode_split` |
| 第 11、15、19 条：四类区域划定主体权限、临时区域涉海事前征求意见强制门控，以及第 11/19 条关于特别重要陆地/水域军事禁区外围安全控制范围划定主体的文义真空与体系解释分歧（审计线索 `aec6dcd7991b`） | `ZoneDelineationKind`, `DelineationAuthority`, `zoneDelineationAuthorized`, `art15TemporaryZoneValid`, `art19SecurityControlLiteralAuthorized`, `art19SecurityControlSystematicAuthorized` | `art11_art15_delineation_authority_iff`, `art15_maritime_consultation_required`, `art11_art19_specially_important_literal_gap`, `art11_art19_literal_vs_systematic_divergence` |
| 第 18、23、24 条：水域军事禁区无审批例外、陆地禁区战区级以上审批 vs 陆地/水域管理区军级以上审批、水域管理区水产养殖绝对禁止与捕捞“不影响军用舰船行动”充要条件、军民合用港口地方管理水域降低至军事设施管理单位事前同意 | `MilitaryApprovalRank`, `ProtectedAreaKind`, `ZoneActivityKind`, `zoneActivityPermitted` | `art18p2_water_restricted_no_approval_exception`, `art18_vs_art23_land_approval_hierarchy`, `art23p2_water_admin_fishing_iff`, `art23p2_aquaculture_strictly_prohibited`, `art24p1_dual_use_port_lower_threshold` |
| 第 36 条第 2、3 款：规划与建设项目审批前征求意见及审批中内容变更再次征求意见双重门控；常规 30 日与请示上级/勘察测量测试 90 日答复上限及单调包含、临界值（30/31 日、90/91 日） | `art36ReplyDeadlineDays`, `art36ReplyTimely`, `art36ApprovalGateStatus` | `art36p3_reply_timely_iff`, `art36p3_deadline_monotone`, `art36p2_change_without_reconsult_negated`, `art36p2_approval_gate_iff`, `art36_cliffs_concrete` |
| 第 38 条第 1 款、第 40 条：拆除/迁建/改作民用报国务院和中央军委（或授权机关）批准 vs 改建由有关军事机关批准；军用机场/港口军民合用报国务院和中央军委批准 vs 军用码头由省级政府/国务院有关部门会同战区级军事机关批准 | `FacilityDispositionAction`, `Art38ApprovalTier`, `art38RequiredApproval`, `DualUseFacilityKind`, `Art40ApprovalTier`, `art40RequiredApproval` | `art38_reconstruct_lower_than_demolish_relocate_convert`, `art40_airport_port_vs_dock_split` |
| 第 28 条第 1、3 款与第 55、56 条：作战工程安全保护范围内开山采石/采矿/爆破绝对禁止并没收、三类直接危害行为无审批豁免；并依反隐藏冲突铁律显性证出第 28(1) 条“采伐林木”未列入第 55 条罚则、第 28(3) 条未经师级以上批准摄录勘测未列入第 56 条罚则两处文义盲区 | `CombatZoneActivity`, `Art55SanctionTier`, `art28p1Prohibits`, `art55SanctionLiteral`, `CombatWorksDirectAct`, `art28p3Prohibits`, `art56PenalizesLiteral` | `art28p1_art55_strict_acts_always_confiscated`, `art28p1_art55_tree_felling_sanction_gap`, `art28p3_strict_acts_no_approval_exception`, `art28p3_art56_survey_record_sanction_gap` |
| 第 34、57 条（补登记既有证明，来源 PR #1716）：第 34 条禁止在边防、海防管控设施上搭建、设置民用设施，第 57 条罚则仅列拆除、移动 | `BorderFacilityAct`, `militaryArt34Prohibits`, `militaryArt57SanctionsLiteral`（见 `CnLaw/Findings/NationalAudit/Administrative.lean`） | `CnLaw.Findings.NationalAudit.Administrative.militaryFacilities_art34_art57_build_facility_gap` |

**建模边界、配套核查与待法学复核事项**：
- **配套行政法规核查**：截至 2026 年 12 月，国务院、中央军委配套行政法规《中华人民共和国军事设施保护法实施办法》（2001 年 1 月 12 日国务院、中央军委令第 298 号公布施行，司法部行政法规库 `https://xzfg.moj.gov.cn/front/law/detail?LawID=555`）尚未随 2021 年母法全面修订；本模块严格锚定 2021 年修订母法文本。
- **三处文义缺口/分歧待法学复核定性**：
  1. 第 11 条与第 19 条（审计线索 `aec6dcd7991b`）：特别重要的陆地、水域军事禁区外围安全控制范围划定主体在严格文义下形成衔接真空，在体系/举轻以明重读法下归国务院和中央军委一并划定（倾向 `interpretiveGap`）；
  2. 第 28 条第 1 款与第 55 条：危害作战工程安全的“采伐林木”未列入第 55 条罚则与林业草原主管部门执法清单，是否可由《森林法》或本法第 60 条第（五）项、第 66 条第 2 款兜底待复核；
  3. 第 28 条第 3 款与第 56 条：未经师级以上批准对未划入两区的作战工程进行摄录勘测未列入第 56 条（且第 60 条第（四）项明文仅列军事禁区、军事管理区），是否通过第 60 条第（五）项或第 63 条第（四）项衔接待复核。
- **外部事实与裁量边界**：涉海事职权、项目是否可能影响保护、是否影响军用舰船行动及审批文件真实性采用 `FactStatus` 三值逻辑，缺证保持 `.undetermined`；“特别重要”“通常不得超过九十日”的例外事由及“情节严重”属外部裁量输入。
