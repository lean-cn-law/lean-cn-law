---

## 生态环境法典 · 重要流域区域生态保护核心规则（第870–887条选取）

[《中华人民共和国生态环境法典》](https://github.com/lexifina/china-law/blob/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/法律/生态环境法典)
（全国目录 `cn_07_001`，2026-08-15 施行；引文逐字核对仓库固定镜像
`lexifina/china-law@8cfb75cfc5` 的四位补零逐条文本）。模型位于
[`CnLaw/Semantics/Ecology/EcologicalCode/KeyBasinsProtection.lean`](../../../CnLaw/Semantics/Ecology/EcologicalCode/KeyBasinsProtection.lean)，
定理前缀 `CnLaw.Semantics.Ecology.EcologicalCode.KeyBasinsProtection`，登记分片位于
[`data/semantic_coverage/ecology-code-key-basins.json`](../../../data/semantic_coverage/ecology-code-key-basins.json)。

本专题通读第870–887条后，择取有明确构成要件、边界或例外结构的五组规则建模；其余以原则倡导、国家统筹建立制度、规划编制或抽象监管要求为主的条款未强行改写为可判定义务或禁止。

| 条款 | 可核验的规则与边界 | Lean 定理 |
| --- | --- | --- |
| 第873条第二句 | 地域范围并列保留两种未核验候选读法（`Interpretation.Candidate` 的 `status` 均为 `unverified`，均非现行唯一规则）：读法A（同条语境限缩）将“流域重点生态功能区”限于第一句“长江、黄河等重要流域”，禁止需重要流域、重点生态功能区、产业布局及严重影响四项要件；读法B（字面独立）按“流域重点生态功能区”文义适用，不以属于重要流域为要件。共识模型在两读法一致时取共同三值结果，冲突或未定时保持 `undetermined`；共识下禁止成立当且仅当两读法均成立，禁止被否定仅当两读法均否定；在重要流域外重点生态功能区布局严重生态影响产业时，读法A为 `negated`、读法B为 `established`、共识为 `undetermined`。第一句“与承载能力相适应”不另设阈值。 | `art873_readingA_prohibited_iff`、`art873_readingB_prohibited_iff`、`art873_readings_disagree`、`art873_prohibited_iff`、`art873_consensus_negated_iff`、`art873_conflict_inBasin_negated_pending` |
| 第876条 | 长江流域江河湖泊岸线特殊管制以“长江流域”和“江河湖泊岸线”两项并存为限；不属于长江流域的岸线不落入本条特殊管制及转致路径。具体开发建设是否违法，取决于依《长江保护法》及岸线保护范围、保护规划等作出的外部认定；本条不将“严格控制”解释为绝对禁止，外部认定未核定时保持 `undetermined`。 | `art876_special_control_iff`、`art876_external_finding_iff`、`art876_unverified_finding_undetermined`、`art876_outside_yangtze_negated` |
| 第878条 | 三类用水的优先顺位并列保留两种未核验候选读法（`Interpretation.Candidate` 的 `status` 均为 `unverified`，均非现行唯一规则）：读法A（严格三级）按列明顺序为生活 > 基本生态 > 生产；读法B（仅生活优先明确）只确认生活用水优先于其他两类，“保障”与“统筹”不当然推出基本生态严格高于生产。生活用水优先于其他两类为两读法共同点。削减顺位：为其他用水削减生活用水两读法均不合规；共识下合规成立当且仅当两读法均认定合规；为生产用水削减基本生态用水时读法A不合规、读法B不因顺位单独认定不合规，共识结果保持 `undetermined`；两读法一致时取共同三值结果，冲突或未定时保持 `undetermined`。是否属于黄河流域及实际削减关系由外部核定。 | `art878_readingA_priority_iff`、`art878_readingB_priority_iff`、`art878_common_domestic_priority`、`art878_readingA_curtailment_iff`、`art878_readingB_curtailment_iff`、`art878_curtailment_readings_disagree`、`art878_curtailment_compliance_iff`、`art878_curtailment_consensus_negated_iff`、`art878_curtailment_conflict_undetermined` |
| 第880条第2款 | 在黄河流域水土流失严重、生态脆弱区域开展可能造成水土流失的生产建设活动，原则上禁止；确因国家战略和国计民生需要建设的，须同时完成科学论证并依法办理审批手续才排除禁止，故非绝对禁止。禁止成立当且仅当四项基础要件均成立且三项例外要件至少一项被否定；禁止被排除当且仅当任一基础要件被否定或三项例外要件全部成立；基础、需要及论证成立但审批手续未核定时保持 `undetermined`。 | `art880_prohibited_iff`、`art880_prohibition_negated_iff`、`art880_unverified_approval_undetermined` |
| 第884条第1款 | 青藏高原内雪山、冰川、冻土三类对象均适用一般监测预警和系统保护；封禁保护仅针对青藏高原内“重要雪山冰川”，对象限于雪山或冰川且“重要”需外部核定；高原冻土不属于封禁保护对象，但不排除一般保护。 | `art884_general_protection_iff`、`art884_closure_protection_iff`、`art884_frozen_soil_not_closed` |

**未建模条款说明**　第870条为发展方向与工作原则；第871条为国家根据需要建立协调机制并分配职责；第872条为规划编制职责与规划依据；第874条为国家保护修复职责；第875条为水生生物完整性指数评价体系及标准衔接；第877条第1款为跨流域调水的科学论证、安全优先与需求统筹，第2款为丹江口库区及上游地方政府保护义务；第879条转致《黄河保护法》水沙统一调度制度并规定开放性的“尽量减少”影响要求；第881条为国家治理重要江河湖泊职责；第882条第1款转致《青藏高原生态保护法》，第2款为国家生态安全布局，第3款为结构与布局相适应原则；第883条为生态风险防控体系与政府监管职责；第885条为海南岛生态文明建设原则；第886条为秦岭生态保护修复职责；第887条为荒漠化综合防治与“三北”工程协调机制及目标责任制。上述条文或未设可由本条直接判定的构成要件，或属开放性职责、零散标准或转致单行法，宜由相应专题另行建模。第876条、第879条、第882条等转致《长江保护法》《黄河保护法》《青藏高原生态保护法》的实体规则时，本模块只在第876条保留适用边界与外部认定入口，不替被转致法律作实体判断。

**三值处理**　全部事实要件采用 `FactStatus`（`established` / `negated` / `undetermined`）。条件事实未核定时保持未定，不推定成立也不推定不成立；不含 `sorry`、`admit`、`native_decide` 或自定义公理，公开定理的公理依赖限于标准集合 `{propext, Classical.choice, Quot.sound}`。

**待法学复核**

- **第873条**：“长江、黄河等重要流域”“流域重点生态功能区”“对生态系统有严重影响的产业”均为开放概念，由有权机关依名录、规划及评价外部核定；本模块不设定具体标准。第二句“流域重点生态功能区”是否限于本条第一句所称“长江、黄河等重要流域”存在两种合法读法，现已作为 `unverified` 候选并列保留，并由共识模型在冲突或未定时输出 `undetermined`，不再单选读法A。第一句“与流域生态环境的承载能力相适应”未转化为可判定禁止。该地域范围解释分歧可记为 `interpretiveGap` 候选，不主张为 `legislativeDefect`。
- **第876条**：岸线保护范围的划定、岸线保护规划的制定及“严格控制岸线开发建设”的具体管制，均转致《长江保护法》及配套规范；模型只给出特殊管制的地域对象边界与外部认定入口，未替被转致法律作实体判断，也未把“严格控制”当作绝对禁止。岸线保护范围与规划等外部事实的认定权限与内容，待法学复核。
- **第878条**：城乡居民生活用水优先于其他两类用水有“优先满足”明文，为两读法共同点；基本生态用水“保障”与生产用水“统筹”之间是否构成严格先后顺位存在两种合法读法，现已作为 `unverified` 候选并列保留，并由共识模型在分歧或未定时输出 `undetermined`，不再单选严格三级顺位。条文中“节水优先、统筹兼顾、集约使用、精打细算”及具体水量、保证率、生态流量阈值未数值化。该顺位解释分歧可记为 `interpretiveGap` 或结合配套规范判断是否属 `constructiveLeave`，不主张为 `legislativeDefect`。
- **第880条第2款**：“水土流失严重、生态脆弱”作为区域描述是否要求两项属性同时具备，以及“国家战略和国计民生需要”作为复合需要是否要求两者并列，本模块均保留为外部核定事实，不自行选定组合读法。“可能造成水土流失”“科学论证”审查标准及审批权限由外部规范核定。禁止与例外的三值边界仅为条件逻辑刻画，不替代行政机关对事实和审批手续合法性的个案认定；未将处罚条款或其他法律责任条款扩写进本模型。
- **第884条第1款**：封禁保护的适用范围限于“重要雪山冰川”中的雪山与冰川，冻土不在其列但仍受一般保护；“重要”的认定、封禁保护的具体措施及“严格控制人为扰动”的开放标准由外部规范核定。本模块未将国家的“封禁保护”制度义务直接转换为对私人一切活动的绝对禁止。
- **性质区分**：以上仅记录开放概念、外部核定入口及第873、878条并列读法等待复核点，不主张存在 `legislativeDefect`；尚无独立配套解释足以定性的开放表述与读法分歧按 `interpretiveGap` 候选保留；第878条顺位读法分歧及第884条冻土与雪山冰川的保护分层可能需要结合配套规范判断是否属于 `constructiveLeave`。本专题未完成独立法学复核，也未宣称 CI 已通过。
