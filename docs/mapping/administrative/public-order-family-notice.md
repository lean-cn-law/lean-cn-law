---

## 《治安管理处罚法》传唤、询问查证、录音录像与家属通知专题

[《中华人民共和国治安管理处罚法》](https://flk.npc.gov.cn/)（2025年6月27日修订，2026年1月1日施行，`cn_04_046`，核对日期 2026-12-15；全国骨架 `CnLawNational.S.Administrative.S046`）。
关联行政法法学复核认领 [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444)。
模块 `CnLaw.Semantics.Administrative.PublicSecurity.InquiryNotice`，命名空间 `CnLaw.Semantics.PublicSecurity`。

本专题覆盖第96—101、108—110条中与传唤、询问查证、录音录像、家属通知、身份不明处理及行政拘留程序直接相关的规则；逐条映射如下。开放概念（“及时”“情况复杂”“身份不明”“涉案人数众多”“必要”“规范设置、严格管理”等）保留为外部核定事实，不自行折算固定时长或阈值。第97条八/十二/二十四小时以精确整数小时及含本数端点作全称刻画；第108条将扣押财物作为行政强制措施继承第1款两人要求（《行政强制法》第9条第3项、第18条第2项），并保留第2款一人例外；第109条罚款上限按1000元=100000分精确处理。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第96条第1、2款 | 传唤证传唤、现场口头传唤、告知原因和依据、强制传唤及批准与拒绝/逃避要件 | `summons_mode_iff, summons_mode_examples, summons_inform_iff, compulsory_summons_iff, compulsory_unknown_approval` |
| 第97条第1、3款 | 询问查证8/12/24小时精确端点、条件竞合与较重档优先、缺证待定、执法办案场所全程同步录音录像、饮食必要休息等正当需求 | `guaranteed_le_possible, twelve_hour_condition_iff, twenty_four_hour_condition_iff, inquiry_limit_status, inquiry_timely_limit_iff, inquiry_limit_boundaries, inquiry_limit_pending_conditions, twenty_four_priority, recording_required_iff, recording_satisfied_iff, recording_breached_iff, recording_examples, rest_compliance_iff, rest_missing_food_breach, rest_missing_fact_pending` |
| 第97条第2款 | 及时通知家属传唤原因和处所；字面规则无无法通知分支；四种及时标准（“首次讯问前”“处罚决定前”按严格早于）与三种无法通知候选并列，全部 unverified、不进入现行规则集。《公安机关办理行政案件程序规定》第67条第4款转致第55条第1款第5项另设身份不明、拒不提供联系方式或不可抗力时可不通知及询问笔录注明规则，其规章适用性待核，与单纯联系方式未知区分 | `family_notice_discharge_iff, family_notice_breach_iff, family_notice_no_inability_exception, identity_unknown_notice_tension, timelyWithin24_holds_iff, timelyBeforeFirst_holds_iff, timelyBeforeDecision_holds_iff, timelyByOtherNorms_holds_iff, notice_timing_candidates_all_unverified, notice_timing_candidates_not_current, notice_timing_candidates_disagree, literal_notice_holds_iff, notice_with_record_holds_iff, notice_without_record_holds_iff, unable_notice_candidates_all_unverified, unable_notice_candidates_not_current, unable_notice_candidates_disagree` |
| 第98条第1至3款 | 笔录核对宣读、补充更正、签名；自行提供书面材料以询问场景而非笔录已形成为前提，笔录形成前拒绝准许亦构成违反；不满十八周岁通知监护人、合适成年人替代及确实无法通知/通知后未到场的笔录注明 | `record_verification_iff, record_correction_iff, record_signature_breach_iff, record_review_examples, self_written_permission_breach_iff, officer_self_writing_permitted_iff, self_written_refusal_before_record, minor_guardian_notice_iff, minor_substitute_iff, minor_substitute_record_breach_iff, minor_transcript_note_iff, minor_has_unable_notice_branch` |
| 第99条第1至3款 | 询问被侵害人、其他证人的地点、公安机关以外出示人民警察证、转致适用第98条（仅显式转致第1、2款，第3款未成年人分支不展开） | `witness_place_iff, witness_id_breach_iff, witness_art98_p1_equivalence, witness_art98_p2_equivalence` |
| 第100条第1、2款 | 异地可委托代为询问或视频远程询问；远程视频询问宣读笔录、确认、注明及全程同步录音录像；程序违反拆分为未宣读与确认无误后未注明两个分支，有异议待更正时不触发注明义务 | `distant_route_iff, remote_route_active_iff, remote_read_note_met_iff, remote_procedure_breach_iff, remote_procedure_breach_examples, remote_recording_breach_iff, remote_video_examples` |
| 第101条第1、2款 | 聋哑对象交流协助与不通晓当地通用语言文字的翻译人员，均在笔录注明 | `sign_language_breach_iff, translation_breach_iff` |
| 第108条第1至3款 | 调查取证不少于二人。第2款一人例外分两类：询问、扣押、辨认须在规范设置、严格管理的执法办案场所进行；「或者进行调解的」为独立并列情形，单警调解不受办案场所条件限制。单警进行上述任一类活动均须全程同步录音录像；未按规定录音录像或资料损毁、丢失的，相关证据不能作为处罚根据。扣押财物作为行政强制措施继承第1款两人要求并保留第2款一人例外。 | `police_tasks_p1_iff, police_tasks_p2_iff, two_police_required_iff, seizure_two_police_and_one_person_exception, one_police_route_active_iff, one_police_mediation_outside_premises, two_officers_sufficient, one_officer_outside_exception_breach, one_officer_in_premises_rule, one_police_recording_breach_iff, police_evidence_inadmissible_iff, police_evidence_examples` |
| 第109条第1款 | 县级以上公安机关决定治安管理处罚；派出所可决定警告及一千元以下（含本数，100000分）罚款 | `decision_authority_iff, decision_authority_fine_boundaries` |
| 第110条第1款 | 决定行政拘留前已限制人身自由时间应当折抵；限制人身自由一日折抵行政拘留一日，按完整自然日一比一扣减并核验端点 | `deduction_required_iff, deduction_breach_iff, deduction_examples, credit_ratio_spec, credit_ratio_examples` |

**合成回归与解释分歧。** 逐项固定其他事实只改变一个条件：8/12/24小时端点含本数，超出1小时越界；条件缺证在保守下限与可能上限之间保留待定，已否定事实才降档；较重24小时档成立时直接适用24小时而不要求12小时档条件同时成立。录音录像、笔录签名、自行书写（含笔录尚未形成前拒绝准许的违反例）、未成年人通知、远程视频未宣读与确认无误后未注明两个独立违反分支及有异议待更正例、扣押继承两人要求与一人例外、一人执法录音录像、未录音录像或资料损毁丢失的证据排除后果、罚款1000元端点及一日折一日的折抵比例均设正反例。第97条第2款“及时”四种候选（二十四小时类比、首次讯问前、处罚决定前、其他执法规范，其中“前”按严格早于）与无法通知三种候选（字面通知、无法通知但记录、无法通知且不要求记录）并列建模；证明同案分歧，全部 `unverified`、`isCurrent = false`，不进入现行规则集。此分歧仅用于法学复核线索（统一账本线索 `fd490fb57bcc`），不认定 `legislativeDefect`。

**未建模边界与待复核事项。** 不判断个案是否“及时”“情况复杂”“身份不明”“涉案人数众多”、合适成年人资格、其他执法规范具体文本、当地通用语言文字、远程视频系统技术条件或录音完整性标准；不判断询问笔录签名、盖章、按指印之间的具体形式选择；不判断实际处罚裁量、批准程序或强制传唤执行方式。第98条官方文本第一款已按修订文本补齐且不再重复“询问的人民警察也应当在笔录上签名”一句；第110条官方文本后句已载明限制人身自由一日折抵行政拘留一日，模型按完整自然日一比一计算，不推断不足一日如何折算。待法学复核：第97条第2款“及时”口径；《公安机关办理行政案件程序规定》第67条第4款转致第55条第1款第5项的特定不能通知及笔录注明规则对传唤通知的适用性与上位法关系，并与单纯联系方式未知的事实区分；第108条一人例外中“规范设置、严格管理”的事实认定及扣押继承两人要求后的例外适用。上述模型均不新增缺陷账本条目，尚待独立 Norm 对照与法学复核，未认定缺陷。
