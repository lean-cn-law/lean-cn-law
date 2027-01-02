## 仲裁的准入范围与仲裁机构组织规则，哪些事实决定结论？

模块 CnLaw.Semantics.Procedural.Arbitration.InstitutionsAndFundamentals，命名空间 CnLaw.Semantics.Arbitration.InstitutionsAndFundamentals

《中华人民共和国仲裁法》（cn_09_004），1994年8月31日通过，2009年、2017年两次修正，2025年9月12日第十四届全国人大常委会第十七次会议修订，2026年3月1日施行，共96条。本专题覆盖第3条至第26条中的实质规则，与司法部智慧普法平台公布的修订全文、仓库固定镜像 CnLawNational.N.Procedural.S004（s_3—s_26）及逐条语料双向核对。

第1、2条立法目的与政策宣示，第12条国际交流倡导性规定，第7—9条原则性义务，第18条第1款人数定义，第19条第1、2款内部治理义务，第20条信息公开，第21条仲裁员职业道德，第24条机构独立，第25条仲裁协会职权，以及第14条第3款、第22条第1款等授权转致条款不单独立模型，含义在相应模型的范围说明中限定。

| 条文 | 核查方法与关键边界 | 证明 |
| --- | --- | --- |
| 第3条 | 平等主体与纠纷类型逐项核实，「可以仲裁」为裁量授权；两类不能仲裁的纠纷择一即以被禁止事实成立恒等触发，不用取反倒置。 | `art3_scope_iff`、`art3_scope_pending_and_negated`、`art3_bar_three_states`、`art3_non_arbitrable_iff`、`art3_scope_provision_article`、`art3_non_arbitrable_provision_article` |
| 第4条 | 自愿原则与达成仲裁协议在当事人选择仲裁时即为羁束义务；无协议又一方申请时不予受理，两项必要条件缺一即不越级。 | `art4_voluntary_iff`、`art4_no_agreement_iff`、`art4_voluntary_gate`、`art4_voluntary_provision_article`、`art4_no_agreement_provision_article` |
| 第5条 | 达成仲裁协议后向法院起诉的不予受理，但「仲裁协议无效或者法律另有规定」的但书为排除通道；但书成立、不成立与待核三种状态结论有别。 | `art5_court_rejection_iff`、`art5_proviso_states`、`art5_court_rejection_provision_article` |
| 第6条 | 仲裁机构应由当事人协议选定，协议与选定一致合取锁死；不实行级别管辖和地域管辖另作制度限定，不合并为同一类型。 | `art6_designation_iff`、`art6_designation_three_states`、`art6_designation_provision_article` |
| 第10条 | 一裁终局下就同一纠纷再申请仲裁或起诉的程序性不予受理三要件合取；裁决被撤销或不予执行后重新救济为裁量授权，重新达成协议与两条救济路径分列。 | `art10_final_award_bar_iff`、`art10_set_aside_remedies_iff`、`art10_final_and_remedies`、`art10_final_award_bar_provision_article`、`art10_set_aside_remedies_provision_article` |
| 第11条 | 在线仲裁「可以」为裁量授权，以「无明确不同意」为必要条而非禁止；在线进行与线下同等法律效力另作必要条门控。 | `art11_online_permission_iff`、`art11_online_equal_effect_iff`、`art11_online_states`、`art11_online_permission_provision_article`、`art11_online_equal_effect_provision_article` |
| 第13条 | 两类设立地点择一，另须不按行政区划层层设立；组建义务以依前款设立为必要条，市政府组织与商会参与分列。 | `art13_establishment_sites_iff`、`art13_organization_iff`、`art13_sites_and_organization`、`art13_establishment_sites_provision_article`、`art13_organization_provision_article` |
| 第14条 | 依第13条设立的机构须经省级司法行政部门登记；经国务院批准由中国国际商会组织设立的机构向国务院司法行政部门备案，两类主体术语相对性分列。 | `art14_registration_iff`、`art14_filing_iff`、`art14_two_tracks`、`art14_registration_provision_article`、`art14_filing_provision_article` |
| 第15条 | 四项设立条件合取锁死，镜像仅存引导句记录、列举项由外部事实核定并披露；章程应依照本法制定另作羁束义务。 | `art15_conditions_iff`、`art15_charter_iff`、`art15_conditions_and_charter`、`art15_conditions_provision_article`、`art15_charter_provision_article` |
| 第16条 | 法定五类事项变更触发提出申请与变更登记义务，顺序不臆断；第17条终止触发注销登记，未核实不越级。 | `art16_change_registration_iff`、`art16_17_registration_gates`、`art16_change_registration_provision_article`、`art17_termination_provision_article` |
| 第17条 | 仲裁机构终止为注销登记义务的必要条件，终止事实待核时结论待核。 | `art17_termination_iff`、`art16_17_registration_gates`、`art17_termination_provision_article` |
| 第18条 | 任期届满触发换届与不少于三分之一更换；专家不少于三分之二按交叉相乘精确比较，覆盖恰好等于下限、低于下限与待核输入。 | `art18_tenure_iff`、`art18_tenure_gate`、`art18_expert_ratio_edges`、`art18_tenure_provision_article`、`art18_expert_ratio_provision_article` |
| 第19条 | 违法违纪调查处理与需要追究法律责任时的移送由两个独立触发条件分别门控，互不推出。 | `art19_supervision_iff`、`art19_two_triggers`、`art19_supervision_provision_article` |
| 第22条 | 法律规定不得兼任的公职人员以被禁止事实成立恒等触发，不取反倒置；从具有专门知识的境外人士聘任仲裁员为裁量授权。 | `art22_public_officer_bar_iff`、`art22_overseas_arbitrators_iff`、`art22_officer_and_overseas`、`art22_public_officer_bar_provision_article`、`art22_overseas_arbitrators_provision_article` |
| 第23条 | 不再具备担任仲裁员条件的情形触发除名羁束义务；「等」为开放列举，具体情形由外部核定。 | `art23_removal_iff`、`art23_removal_gate`、`art23_removal_provision_article` |
| 第26条 | 国务院司法行政部门与省级司法行政部门的指导监督按两款分列，返回二分量结果并逐分量锁死，交换或复制分量均被排除。 | `art26_levels_first`、`art26_levels_second`、`art26_levels_distinct`、`art26_supervision_levels_provision_article` |

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：合取由 negated 主导，析取由 established 主导。每次只核所问条款与要件，未核实事实保持 undetermined；「不得」类禁止规范以被禁止事实成立为触发，不采用取反倒置；「可以」裁量授权与「应当」羁束义务分列；许可、审批与登记作必要条失败关闭；但书、开放列举与专门知识等由外部事实核定，不臆断穷尽。第18条第2款比例用整数交叉相乘，避免除法截断。

适用边界：仲裁协议效力与异议（第27—31条）、申请受理与组庭（第32—49条）、开庭裁决与撤销（第50—77条）、执行（第75—77条）及涉外仲裁特别规定（第78—88条）不在本专题内，须另查对应条款与现行司法解释。本专题不作立法技术瑕疵、解释空白或有意留白的定性。
