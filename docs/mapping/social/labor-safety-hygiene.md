# 劳动安全卫生：制度、设施、防护与劳动过程权利（劳动法第 52–57 条）

模块 `CnLaw.Semantics.Social.Labor.SafetyAndHygiene`，命名空间 `CnLaw.Semantics.SafetyAndHygiene`

## 一、法源与版本

- 《中华人民共和国劳动法》第六章「劳动安全卫生」第 52、53、54、55、56、57 条；1994 年 7 月 5 日通过，2009 年 8 月 27 日第一次修正，2018 年 12 月 29 日第二次修正，仓库版别键与生效日期键均为 `2018-12-29`。
- 固定语料来源页：https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191219_1309776.html
- 仓库固定语料：`corpus/labor_law.md`（本模块各法源引文均与固定语料对应款逐字核对）。

## 二、建模范围与计量口径

本专题覆盖第六章「劳动安全卫生」完整六条（第 52 至 57 条），遵循以下口径：

1. 事实条件与义务履行状态统一采用强克莱尼三态 `FactStatus`（`established` 成立、`negated` 否定、`undetermined` 待核）：明确否定主导合取，明确成立主导析取；无明确否定时待核项保持 `undetermined`，不被自动当作否定。
2. 第 52 条未履行计数 `countNegated` 只统计状态为 `negated` 的职责项数（非负整数 `Nat`），`undetermined` 待核项不计入否定数。
3. 「义务合规」表示相应法定义务在已给事实下未被违反（义务不适用或已履行），不代替法院或行政机关认定责任、举证分配或程序合法性；第 52 条的「防止事故、减少职业危害」作为预防与减害义务建模，不把事故发生本身直接等同于义务未履行。

## 三、逐条规则与边界说明

| 条文 | 模型函数 | 规则条件与后果 | 已核边界与未纳入事项 |
| --- | --- | --- | --- |
| 第 52 条 | `art52Assess`、`art52OverallCompliance`、`countNegated` | 五项并列职责分别为制度建立健全（`institutionDutyMet`）、规程标准执行（`standardDutyMet`）、安全教育（`educationDutyMet`）、事故预防（`accidentPreventionDutyMet`）、职业危害减少（`hazardReductionDutyMet`）；第 1 分量为五项合取的整体合规状态，第 2 分量为明确未履行项计数 | 整体合规充要与否定充要分别见 `art52_compliant_established_iff`、`art52_compliant_negated_iff`；待核不计为否定见 `art52_pending_not_counted_as_negated`（全待核时整体为 `undetermined` 而计数为 0），明确否定主导待核见 `art52_one_negation_dominates_pending`。具体制度标准与履职认定外部核定 |
| 第 53 条第 1、2 款 | `art53Assess`、`art53ThreeSimultMet`、`art53ThreeSimultCompliance` | 第 1 分量为款 1 劳动安全卫生设施符合国家规定标准状态；第 2 分量为款 2 三同时义务合规（新建、改建、扩建工程 `newOrAlterOrExpand` 适用时须同时设计、同时施工、同时投入生产和使用三项齐备，非适用范围不负本款特定义务）；第 3 分量为三同时事实落实状态 `art53ThreeSimultMet` | 三项缺一不可见 `art53_three_simult_met_established_iff` 与 `art53_three_simult_met_negated_iff`；义务合规充要与否定充要见 `art53_three_simult_compliance_established_iff`、`art53_three_simult_compliance_negated_iff`。「不适用豁免」与「三同时事实落实」不混同由 `art53_exempt_not_equal_to_three_simult_fact` 见证；上游将第 2 款主体标为「建设单位」，业务层不将主体标签额外改写为原文未写的主体限定 |
| 第 54 条 | `art54Assess`、`art54GeneralProtectionCompliance`、`art54HealthCheckCompliance` | 第 1 分量为面向全体劳动者的一般防护义务合规（符合国家规定的劳动安全卫生条件 `conditionsProvided` 与必要劳动防护用品 `protectiveGearProvided` 均提供）；第 2 分量为定期健康检查义务合规（仅对从事有职业危害作业 `occupationalHazardExposure` 的劳动者适用，适用时须已定期健康检查 `periodicHealthCheckDone`） | 一般防护充要与否定充要见 `art54_general_compliance_established_iff`、`art54_general_compliance_negated_iff`；体检义务充要与否定充要见 `art54_healthcheck_compliance_established_iff`、`art54_healthcheck_compliance_negated_iff`（暴露待核且未体检时合规状态保持 `undetermined` 而非武断判否定，见 `art54_healthcheck_pending_fail_closed`）。人群区分见证：`art54_hazard_not_required_for_general_protection` 与 `art54_gear_does_not_replace_healthcheck`。原文「定期」对应上游 `proceduralTiming` 词项 |
| 第 55 条 | `art55Assess`、`art55BothRequirementsMet`、`art55QualificationDutyCompliance` | 第 1 分量为专门培训 `specialTrainingCompleted` 与特种作业资格 `qualificationObtained` 双要件合取满足状态；第 2 分量为第 55 条义务合规状态（从事特种作业 `specialOperationWork` 者必须双要件齐备，非特种作业者不属本条特定义务人群） | 双要件成立与否定充要见 `art55_both_met_established_iff`、`art55_both_met_negated_iff`；合规充要与否定充要见 `art55_compliance_established_iff`、`art55_compliance_negated_iff`。只培训无资格或只具资格未经培训均不满足双要件：`art55_training_without_qualification_fails`、`art55_qualification_without_training_fails`。特种作业目录与资格许可程序外部核定 |
| 第 56 条第 1、2 款 | `art56Assess`、`art56RuleCompliance`、`art56RefuseExecutionRight`、`art56CriticizeRight` | `Art56Result` 三分量：款 1 遵守安全操作规程义务合规（劳动过程 `inLaborProcess` 中须遵守 `followsSafetyRules`）；款 2 拒绝执行权（`byEmployerManager` 管理人员作出的 `illegalCommand` 违章指挥或 `forcedRiskyWork` 强令冒险作业，两事由按析取处理任一即可）；款 2 批评、检举和控告权（存在危害生命安全和身体健康行为 `lifeHealthEndangeringAct`） | 拒绝权成立与否定充要见 `art56_refuse_established_iff`、`art56_refuse_negated_iff`；仅强令冒险作业即可拒绝见 `art56_forced_risky_alone_gives_refuse`。批评检举控告权范围宽于拒绝权（不以管理人员违章指挥或强令冒险为前提）：`art56_criticize_scope_wider_than_refuse`；款 2 两项权利不附加款 1「在劳动过程中」前提：`art56_rights_not_gated_by_labor_process`。顿号并列事由的析取解释立场已在 `assumptions` 声明 |
| 第 57 条 | `art57Assess`、`art57CaseDutyTriggered`、`art57StatutoryActsDone`、`art57HandlingCompliance` | `Art57Result` 四分量：句 1 国家制度建立状态 `systemEstablished`；句 2 个案职责触发（伤亡事故 `accidentOccurred` 或职业病状况 `diseaseOccurred` 任一出现即触发 `caseDutyTriggered`）；法定作为齐备 `statutoryActsDone`（统计 `statisticsDone`、报告 `reportedDone` 与依法处理 `handledLawfully` 三项缺一不可，显式纳入原文「应当依法」方式要求）；个案职责履行合规 `handlingCompliance` | 触发与法定作为充要见 `art57_case_trigger_established_iff`、`art57_acts_done_established_iff`、`art57_acts_done_negated_iff`；仅出现职业病状况亦触发见 `art57_disease_alone_triggers_duty`；未依法处理不合规见 `art57_unlawful_handling_not_compliant`；国家制度建设层与个案处理层主体不同、互不豁免：`art57_system_layer_independent_of_case_layer`。上游 `what` 未单列「依法」词组，业务模型已显式建模该限定，映射层按上游字段精确对齐 |

## 四、专题登记与定理绑定

以下 6 个定理登记于 `data/semantic_coverage/labor-safety-hygiene-chapter.json`，与上节逐条规则对应：

| 条文 | 登记定理 | 证明内容 |
| --- | --- | --- |
| 52 | `art52_all_met_iff` | 五项职责整体合规成立充要条件与明确未履行计数为零充要条件的合取 |
| 53 | `art53_all_obligations_iff` | 款 1 设施标准符合状态、款 2 三同时义务合规与三同时事实落实状态各自成立的充要条件 |
| 54 | `art54_duties_established_iff` | 一般防护义务合规与职业危害岗位定期体检义务合规各自成立的充要条件 |
| 55 | `art55_both_iff` | 培训与资格双要件满足状态及第 55 条义务合规状态各自成立的充要条件 |
| 56 | `art56_two_rights_established_iff` | 遵守规程义务合规、拒绝执行权发生与批评检举控告权发生各自成立的充要条件 |
| 57 | `art57_layers_established_iff` | 国家制度建立、个案职责触发、法定作为齐备与个案处理合规四层各自成立的充要条件 |

补充否定充要定理 `art52_compliant_negated_iff`、`art53_three_simult_compliance_negated_iff`、`art54_general_compliance_negated_iff`、`art55_compliance_negated_iff`、`art56_refuse_negated_iff`、`art57_acts_done_negated_iff` 与条号钉定定理 `art52Model_article_pinned` 至 `art57Model_article_pinned` 共同锁定否定分支与条文位置；全部证明使用纯内核逻辑与 `decide` 计算，无额外公理。

## 五、核验状态与诚实边界

- 本模块 9 条上游抽取记录均配置了类型化词项映射与对照投影（使用 `mapSingleExplicit` 与 `decodeExact` 失败关闭精确核对），并由官方生成器写入劳动法单法核验叶模块 `CnLaw.Generated.Social.S010.NormVerify`；顶层聚合文件未在本专题改动。
- 上游抽取在第 57 条提示「应当依法」词组未进入结构化字段（非上游 ceiling 阻断项）：本模块在业务层以 `handledLawfully` 显式纳入依法处理限定并在文档披露，在对照投影层保持与上游 `what`、`cond`、`when` 字段的精确一致核验。
- 第 56 条第 2 款上游记录将拒绝执行与批评检举控告两组权利合并为一个 `what` 字段并以顿号、分号串联 `cond`；对照投影忠实对齐上游字段，业务模型则按原文分号结构拆分为两项独立权利并分别给出触发条件。
- 覆盖分片登记表示所登记定理在 Lean 内核中证明了对应条文的上述规则，不等于已由法学专家对全部学理争议作最终定性。

## 六、跨法衔接：与《安全生产法》第 54 条拒绝权模型的对照定理

本专题在 `CnLaw.Semantics.Social.Labor.SafetyAndHygiene` 模块内新增一组纯定理（`CrossLawBridge` 段），与既有模块《安全生产法》（`cn_06_016`，版别键 `2021-09-01`）第 54 条第 1 款拒绝权模型 `WorkplaceRights` 中的拒绝权判断做跨法对照；不修改两侧任何既有定义或定理。

1. **对照输入映射（非同一概念断言）**：辅助构造 `bridgeRefuseFacts` 把同一个三值输入 `w` 同时传给劳动法侧 `byEmployerManager`（管理人员主体前提）与安全生产法侧拒绝权函数的第一个参数 `worker`（从业人员身份），把 `illegal`、`forced` 分别传给两侧「违章指挥」「强令冒险作业」事由；与劳动法拒绝权分量无关的另外三个字段固定为成立。这是为比较两套模型行为而设定的对齐假设，**不宣称两部法律在法学上完全同义**：劳动法第 56 条明文限定「用人单位管理人员」，安全生产法第 54 条原文为「从业人员有权拒绝违章指挥和强令冒险作业」。
2. **对照结论**：
   - `art56_assess_refuse_projection` 确认组合输出的拒绝权分量与拒绝权函数对任意输入一致；`bridge_may_refuse_reduce` 证明安全生产法侧模型在三值下精确等价于「主体确认成立时取事由析取、否则返回待核」。
   - `bridge_refuse_eq_all_inputs_iff` 给出两侧在主体输入对齐下**全域相等充要条件**（`w` 确认成立，或 `w` 待核且两类事由至少一项非否定；全部 27 种三值组合中 17 种相等），并同步以 `bridge_art56_assess_refuse_eq_may_refuse_iff` 写在组合输出分量上。
   - 主体前提确认成立时，两模型在全部事由组合下输出相等（`bridge_refuse_equal_when_manager_established`），且成立与否定各有双充要（`bridge_aligned_established_iff`、`bridge_aligned_negated_iff`）。
   - 主体前提为否定时（`bridge_diverge_when_subject_negated`），劳动法侧因强克莱尼合取给否定而安全生产法侧模型保守给待核（全部 9 种事由组合均如此）；主体待核但两事由均否定时的分歧另有具体见证 `bridge_pending_subject_negated_grounds_diverge`。下游组合使用两套模型时须按上述条件核对映射前提，不可不加条件地把一套模型的输出替代另一套。
