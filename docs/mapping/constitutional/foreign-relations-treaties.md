## 涉外宪法相关法四法全覆盖建模：《对外关系法》《缔结条约程序法》《反外国制裁法》与《外国中央银行财产司法强制措施豁免法》

本专题在不修改任何既有语义模块与覆盖分片的前提下，于独立目录 `CnLaw/Semantics/Constitutional/ForeignRelationsTreaties/` 下新增五个纯内核 Lean 4 模块，补齐四部涉外宪法相关法尚未登记的全部 66 条条款，使四部法律在**按条号去重登记口径**下达到 100% 覆盖（合计 86/86 条；各条具体已证法律后果、外部事实前提及待法学复核的候选解释分歧详见下表与各模块 `scopeNote`）：

- [《中华人民共和国对外关系法》](http://www.npc.gov.cn/npc/c2/c30834/202306/t20230628_430341.html)（`cn_02_051`，2023-06-28 通过，2023-07-01 施行，共 45 条）：既有模块已覆第 30、31、33、35、45 条，本专题补齐其余全部 40 条（第 1–29、32、34、36–44 条）。
- [《中华人民共和国缔结条约程序法》](https://flk.npc.gov.cn/)（`cn_02_020`，1990-12-28 通过并同日施行，共 21 条）：既有模块已覆第 5、7、8、9、12 条，本专题补齐其余全部 16 条（第 1–4、6、10、11、13–21 条）。
- [《中华人民共和国反外国制裁法》](http://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311892.html)（`cn_02_048`，2021-06-10 通过并同日施行，共 16 条）：既有模块已覆第 3–6、8、11、12 条，本专题补齐其余全部 9 条（第 1、2、7、9、10、13–16 条）。
- [《中华人民共和国外国中央银行财产司法强制措施豁免法》](https://flk.npc.gov.cn/)（`cn_02_038`，2005-10-25 通过并同日施行，共 4 条）：既有模块已覆第 1–3 条，本专题补齐最后 1 条（第 4 条施行时间窗口与时态适用边界）并建立四法跨法对照证明。

全部法定引文均逐字核对自固定镜像 `lexifina/china-law@8cfb75cf` 及仓库既有全国骨架，未查明事实统一保留三态未决值 `FactStatus.undetermined`，施行日期统一采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历运算。

### 一、模块结构与条款覆盖总览

| 模块（`CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.*`） | 覆盖法律与条款 | 核心建模内容 | 代表公开定理 |
| --- | --- | --- | --- |
| `ForeignRelationsGeneralAndOrgans` | `cn_02_051` 第 1–16 条（16 条） | 总则立法目的、适用双轨、指导思想、和平共处五项原则与不使用武力红线、党的领导、七类主体五项国家利益义务、民间交流与表彰、第 8 条“违反本法和有关法律”择一与累计双读法；第二章中央外事工作领导机构至省级地方双层授权职权矩阵 | `art2_applicable_iff`、`art4_use_of_force_violates_policy`、`art8_liability_iff`、`art15_mfa_unified_leadership_exclusive`、`art16_subprovincial_outside_both` |
| `ForeignRelationsTasksRegimesGuarantees` | `cn_02_051` 第 17–29、32、34、36–44 条（24 条） | 第三章目标任务、维和行动安理会授权与防扩散红线、对外援助三项禁令、十类交流领域；第四章涉外法治、涉外执法司法、一个中国原则建交前提、第 36 条特权豁免双候选解释、海外利益保护、第 38 条三款制度（按活动发生地 `activityInChinaTerritory` 判定外国组织境内活动管理）、执法司法双轨合作；第五章综合保障、经费与人才五环节 | `art20_peacekeeping_and_wmd_boundaries`、`art27_political_condition_bars_aid`、`art34_one_china_required_for_diplomatic_ties`、`art36_basis_reading_disagree`、`art38_para2_subject_asymmetry` |
| `TreatyProcedureFull` | `cn_02_020` 第 1–4、6、10、11、13–21 条（16 条） | 第 1 条本法身份与宪法制定依据、双多边与三类文书适用范围、四机关缔约批准废除二步制、三种法定名义、代表委派与全权/授权证书签署矩阵、第 6 条第 2 款第 4 项阶段限定与身份限定双读法、第 10 条第 1 款生效事实与第 2 款办理职责分离及双读法、第 11 条范围待核全称三态刻画与外长统一签署、第 13 条双文本/附加第三国文字/解释优先独立同意与单语例外、第 14 条签字正本/核证副本资格区分与未列明对象分离、公报公布、条约集、国际登记、第 19 条文本轨道路由对比与施行日期边界 | `art1_basis_iff`、`art3_president_requires_npcsc_decision`、`art6_item4_dual_reading_disagree`、`art10_effective_iff`、`art11_unknown_scope_never_collapses_to_state_council_track`、`art13_language_iff`、`art14_custodian_full_characterization`、`art19_art12_acceptance_exit_bypasses_npcsc` |
| `AntiForeignSanctionsComplement` | `cn_02_048` 第 1、2、7、9、10、13–16 条（9 条） | 立法目的与外交原则、第 7 条终局决定范围边界（排除第 8 条及第 11 条第 2 款）、四类状态变动命令公布、协调机制与部门协同、第 13 条授权规范三层级红线（排除地方规范）、第 14 条与第 11 条第 1 款属地张力双候选解释、第 15 条参照适用触发与终局性传导双候选解释及施行日期边界 | `art7_excludes_art8_and_art11p2`、`art13_local_norm_barred`、`art14_territorial_reading_disagree`、`art15_finality_reading_disagree`、`art16_effective_boundary` |
| `CentralBankImmunityAndCrossStatute` | `cn_02_038` 第 4 条（1 条）及四法跨法对照 | `cn_02_038` 公布兼施行日期精确公历边界（2005-10-25）及司法强制措施时态适用窗口；跨法对照《对外关系法》第 10 条与《缔结条约程序法》第 3 条批准废除主体张力、四法精确公历施行时间链及《对外关系法》第 36 条与央行豁免法衔接分歧 | `cn02038_art4_temporal_applicable_iff`、`cross_art10_vs_treaty_art3_ratification_asymmetry`、`cross_four_statutes_chronological_commencement_chain`、`cross_art36_and_cn02038_immunity_basis_window` |

### 二、待法学复核的显性规范张力、边界不对称与候选解释分歧

全部结论均忠实源自法定原文，不擅自增删前提，相关配套行政法规与规章（如国务院令第 803 号《实施〈中华人民共和国反外国制裁法〉的规定》，2025-03-23 公布施行；《缔结条约管理办法》，2023-01-01 施行）均以辅助依据标注，最终定性（立法技术瑕疵、待补解释空白或立法有意留白）留交法学专家独立判断：

1. **《对外关系法》第 8 条“违反本法和有关法律”与第 36 条“依据有关法律和缔结或者参加的条约和协定”双候选解释分歧**（`art8_liability_iff`、`art36_basis_reading_disagree`、`cross_art36_and_cn02038_immunity_basis_window`）
   - 第 8 条并列择一读法（违反本法或有关法律之一）与累计读法（同时违反本法与有关法律），在仅违反有关法律且其余要件成立时两读法结论相反（均标 `status := .unverified`，交法学复核）。
   - 第 36 条并列严格合取读法（须同时具备国内有关法律与适用条约）与体系析取读法（仅有国内单行豁免法如 `cn_02_038` 或《外国国家豁免法》即可构成依据），在仅有国内法依据时产生确切分歧，不预先保证个案实际豁免。
2. **《对外关系法》第 10 条第 1 款 vs.《缔结条约程序法》第 3 条第 2、3 款条约批准废除表述张力**（`cross_art10_vs_treaty_art3_ratification_asymmetry`）
   - 《对外关系法》第 10 条第 1 款概括表述为“全国人民代表大会及其常务委员会批准和废除同外国缔结的条约和重要协定”，而《缔结条约程序法》第 3 条严格区分全国人大常委会“决定批准和废除”与国家主席“根据常委会决定，批准和废除”的宪法二步制；两步制与概括授权可在宪法体系下并存，不直接认定为法律冲突。
3. **《缔结条约程序法》第 6 条第 2 款第 4 项国际会议/组织代表签署豁免双读法与第 10 条生效/办理分离**（`art6_item4_negotiate_only_asymmetry`、`art6_item4_dual_reading_disagree`、`art10_effective_iff`）
   - 第 6 条第 2 款统领句同时列明“谈判、签署”，而第 4 项原文写明“并在该会议或者该组织内参加条约、协定谈判的代表”。模型并列**阶段限定读法**（仅豁免谈判、不豁免签署）与**身份限定读法**（以参加谈判限定代表身份，在无相反约定时谈判与签署均豁免）两项 `.unverified` 候选读法交法学复核，避免宣称已排除统领句的另一读法；同时注明《维也纳条约法公约》第 7 条第 2 款（丙）项仅指“议定约文”，不能直接等同于一般谈判。
   - 第 10 条分开输出第 1 款生效事实（双方完成国内程序并外交照会互告）与第 2 款外交部办理职责，并并列第 1 款独立生效与体系综合合规两种 `.unverified` 读法交法学复核。
4. **《缔结条约程序法》第 14 条文本保存资格/未列明对象与第 19 条文本轨道路由对比**（`art14_custodian_full_characterization`、`art14_omits_other_treaty_nature_custodian`、`art19_art12_acceptance_exit_bypasses_npcsc`）
   - 第 14 条严格校验双边“签字正本”与多边“保存国或国际组织核证无误副本”资格（将未签草稿/未核证副本与第 14 条字面未列明之“其他具有条约、协定性质的文件”明确分离）；同时注明《缔结条约管理办法》（2023-01-01 施行）第 2 条统称范围涵括其他性质文件、第 32 条涉及送存，故法律第 14 条字面未列不推出全法域无保存机关。
   - 第 19 条“比照各该条约、协定的缔结的程序办理”在模型中限定为**不同 `TreatyEntryTrack` 轨道标签的文本路由输出比较**：给定已进入第 12 条国务院接受轨道的标签时，比照路由映射至国务院决定，与第 7 条批准或第 11 条第 2 款第 1 项加入的常委会轨道输出不同；但本模型**不证明同一重要条约可任意改走第 12 条接受轨道**（具体条约能否适用接受须另具备第 12 条规定的接受条款及签署或免签前提）。
5. **《反外国制裁法》第 7 条终局决定范围边界及第 14、15 条双候选解释分歧**（`art7_excludes_art8_and_art11p2`、`art14_territorial_reading_disagree`、`art15_finality_reading_disagree`）
   - 第 7 条字面仅涵盖第 4 至 6 条决定，第 8 条暂停/变更/取消决定与第 11 条第 2 款对境内主体处理决定不在字面终局范围内（仅第 7 条未列举不直接推出可以起诉）；第 14 条“任何组织和个人不执行、不配合实施”与第 11 条第 1 款“我国境内的组织和个人应当执行”存在属地范围张力（配套规定第 13 条亦未附加境内字样）；第 15 条“参照本法有关规定执行”是否自动包含第 7 条终局效力（配套规定第 3、19 条未明文重申终局性）亦存在字面限定与体系参照两种分歧读法，均保持 `.unverified` 留待法学复核，不认定为已证实的立法瑕疵。

### 三、模型边界与零冲突隔离

- **未改动任何既有文件**：既有 `CnLaw/Semantics/Constitutional/{ForeignRelations,TreatyProcedure,AntiForeignSanctions,Immunity}/` 模块及其覆盖分片保持原样，本专题新增登记分片 `data/semantic_coverage/foreign-relations-treaties.json` 仅登记本次新建的 66 条未覆盖条款，避免重复计数。
- **配套规范严格隔离**：《实施〈中华人民共和国反外国制裁法〉的规定》（国务院令第 803 号，2025-03-23 公布施行）与《缔结条约管理办法》（2023-01-01 施行）仅作辅助背景说明，未静默改变法律原文构成要件。
