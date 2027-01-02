## 票据债务人何时可拒绝付款，持票人何时仍受保护？

模块 CnLaw.Semantics.CivilCommercial.NegotiableInstruments.GeneralProvisions，命名空间 CnLaw.Semantics.NegotiableInstruments.GeneralProvisions

[《中华人民共和国票据法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=10593)（cn_03_009），1995年5月10日通过，2004年8月28日修正并施行，主席令第二十二号，共110条。本专题覆盖第2条至第16条，与仓库固定镜像 CnLawNational.N.CivilCommercial.S009（s_2—s_16）及官方公布文本双向逐字核对。

限同一境内普通纸质票据的单次行为或单次争议取证。第1条立法目的、第3条原则性宣示、第4条第4款及第5款与第13条第3款的术语定义不单独立模型，含义在相应条文的 scopeNote 中限定；第17条票据时效与第18条利益返还请求权已由 BillDates 模块覆盖。

| 条文 | 核查方法与关键边界 | 证明 |
| --- | --- | --- |
| 第2条第1款、第2款 | 地域适用门槛以境内活动为必要条，范围外保持未定；汇票、本票、支票三类封闭定义逐类独立核实。 | `art2_scope_established`、`art2_scope_outside_undetermined`、`art2_kinds_iff`、`art2_kinds_none`、`art2_scope_provision_article`、`art2_kinds_provision_article` |
| 第4条第1款、第2款 | 出票人法定签章与按记载担责合取锁死；持票人法定程序签章与出示票据合取锁死，不推定其余要件。 | `art4_issuer_iff`、`art4_issuer_negated_iff`、`art4_holder_iff`、`art4_issuer_provision_article`、`art4_holder_provision_article` |
| 第5条第1款、第2款 | 委托代理的裁量授权与表明代理关系的羁束义务分列；无代理权与越权代理的责任主体及责任范围分列，未委托时义务分量保持未定。 | `art5_delegation_discretion`、`art5_delegation_pending`、`art5_indication_gate`、`art5_indication_duty`、`art5_unauthorized_iff`、`art5_excess_gate`、`art5_delegation_provision_article`、`art5_unauthorized_provision_article` |
| 第6条 | 无或限制民事行为能力人本人签章无效；其他签章效力独立取证，不因本人签章无效而自动否定。 | `art6_own_invalid_iff`、`art6_other_independent`、`art6_incapacity_provision_article` |
| 第7条第1款、第2款、第3款 | 自然人签章为签名或盖章择一；单位签章为盖章与法定代表人或授权代理人签章合取；本名要求另行外部核实。 | `art7_natural_iff`、`art7_entity_iff`、`art7_real_name_established`、`art7_real_name_pending`、`art7_natural_form_provision_article`、`art7_entity_form_provision_article`、`art7_real_name_provision_article` |
| 第8条 | 中文大写与数码同时记载为效力分量门槛；二者一致则第8条效力成立，不一致则票据无效，记载或一致性未核实时待核。 | `art8_amount_complete_iff`、`art8_invalid_on_mismatch`、`art8_pending_when_incomplete`、`art8_amount_provision_article` |
| 第9条第1款、第2款、第3款 | 合规记载门槛与三项核心记载禁改分别建模；禁改以被禁止事实成立恒等触发并单列票据无效，不误用 .not 倒置；其他记载的裁量更改与签章证明义务分列。 | `art9_compliance_gate`、`art9_prohibition_identity`、`art9_core_invalid_iff`、`art9_core_pending`、`art9_other_authorized_iff`、`art9_other_proof_gate`、`art9_other_proof_duty`、`art9_compliance_provision_article`、`art9_core_alteration_provision_article`、`art9_other_alteration_provision_article` |
| 第10条第1款、第2款 | 诚实信用、真实交易关系与债权债务关系合取；对价由双方认可与代价相对应合取，第11条法定无偿取得为例外。 | `art10_good_faith_iff`、`art10_consideration_iff`、`art10_good_faith_provision_article`、`art10_consideration_provision_article` |
| 第11条第1款、第2款 | 税收、继承、赠与依法无偿取得时豁免对价限制，原因外保持未定；所享权利不得优于前手，前手定义按两类签章先后择一。 | `art11_waiver_gate`、`art11_waiver_pending`、`art11_right_cap_independent`、`art11_prior_iff`、`art11_gratuitous_provision_article`、`art11_prior_provision_article` |
| 第12条第1款、第2款 | 以欺诈、偷盗、胁迫等手段或明知恶意取得为开放列举择一触发；重大过失与票据不合规合取触发，均导致不得享有票据权利。 | `art12_bad_faith_iff`、`art12_gross_iff`、`art12_bad_faith_provision_article`、`art12_gross_negligence_provision_article` |
| 第13条第1款、第2款 | 抗辩切断以存在前手抗辩且持票人非明知为触发，明知例外另成分量，知识待核时两分量均待核；直接关系抗辩为裁量授权且与不履行合取。 | `art13_cutoff_iff`、`art13_exception_iff`、`art13_knowledge_pending_established`、`art13_no_defense_negated`、`art13_direct_iff`、`art13_cutoff_provision_article`、`art13_direct_defense_provision_article` |
| 第14条第1款、第2款、第3款 | 伪造变造法律责任以被禁止事实择一恒等触发；其他真实签章效力独立不减损；变造前后签章责任按不能辨别视同变造前门控，变造未核实时两分量均待核。 | `art14_liability_iff`、`art14_other_signature_independent`、`art14_other_signature_not_real`、`art14_other_signature_pending`、`art14_before_default`、`art14_timing_resolved`、`art14_timing_pending_fail_closed`、`art14_no_alteration_pending`、`art14_falsification_liability_provision_article`、`art14_other_signature_provision_article`、`art14_alteration_timing_provision_article` |
| 第15条第1款、第2款、第3款 | 挂失止付以丧失、付款人已记载并可确定合取门控，除外仅排除本通道；收通知暂停支付为羁束义务；三日内申请通道与丧失后裁量通道分别锁死。 | `art15_stop_iff`、`art15_suspend_iff`、`art15_mandatory_iff`、`art15_discretionary_iff`、`art15_paths_independent`、`art15_stop_payment_provision_article`、`art15_suspend_provision_article`、`art15_judicial_paths_provision_article` |
| 第16条 | 有营业场所时取营业场所，无营业场所时取住所，营业场所状态未定且两场所判断不同时保持未定；营业时间另作独立分量。 | `art16_biz_place`、`art16_domicile_fallback`、`art16_hours_independent`、`art16_pending_fail_closed`、`art16_place_and_time_provision_article` |

三值状态复用 `CnLaw.Kernel.Organization` 的 `FactStatus` 强克莱尼语义：合取由 `negated` 主导，析取由 `established` 主导。每次只核所问条款与要件，未核实事实保持 `undetermined`；「不得」类禁止规范以被禁止事实成立为触发，不采用 `.not` 倒置。第12条第1款「等手段」为开放列举，具体手段是否落入同类由外部核定。第15条第3款「三日内」按原文天数由外部按公历日核定，模型不替代日历计算。

适用边界：出票绝对应记载事项（第22条）、背书连续（第31条）、承兑与保证（第38—52条）、提示付款与追索（第53—72条）、涉外票据法律适用（第94—101条）均不在本专题内，须另查对应条款及现行司法解释。
