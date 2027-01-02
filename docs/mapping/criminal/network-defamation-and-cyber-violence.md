## 利用信息网络实施诽谤等刑事案件司法解释与网络暴力指导意见

[《最高人民法院、最高人民检察院关于办理利用信息网络实施诽谤等刑事案件适用法律若干问题的解释》](https://www.court.gov.cn/)（`法释〔2013〕21号`，2013年9月10日起施行，待登记标识 `fashi_2013_21`）第1条至第10条，以及《最高人民法院、最高人民检察院、公安部关于依法惩治网络暴力违法犯罪的指导意见》（`法发〔2023〕14号`，2023年9月20日公布施行，待登记标识 `fafa_2023_14`）第8、10、12、13条。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.NetworkDefamationAndCyberViolence` · 命名空间 `CnLaw.Semantics.Criminal.GeneralProvisions.NetworkDefamationAndCyberViolence`。

本模块直接复用并桥接主干已有模块：`CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime`（《刑法》第246条）、`CnLaw.Semantics.Criminal.GeneralProvisions.FraudAndExtortion`（《刑法》第274条及《法释〔2013〕10号》）与 `CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime`（《刑法》第243条）。不向 `data/semantic_coverage/` 写入重复覆盖行。所有待核事实采用强克莱尼三值逻辑：在并列条件无明确否定时保留待核状态，不将未决事实静默塌陷为否定或入罪。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 《法释〔2013〕21号》第1、10条（信息网络范围与诽谤行为认定） | 明确五类信息网络载体；第1款捏造散布或篡改原始信息散布直接成立“捏造事实诽谤他人”，第2款明知系捏造事实而散布须附加“情节恶劣”方以“捏造事实诽谤他人”论。 | `information_network_provision_article`, `art1_fabricated_defamation_est_iff`, `art1_fabricated_defamation_neg_iff`, `art1_knowing_spread_requires_egregious_witness`, `art1_provision_article` |
| 《法发〔2023〕14号》第10条（检举揭发与批评评论出罪及双罪桥接） | 非故意捏造且非明知捏造故意散布的网络检举揭发阻断诽谤违法犯罪，并同步阻断第246条诽谤罪与第243条诬告陷害罪；非肆意谩骂且非恶意诋毁的批评评论阻断侮辱违法犯罪。两分量相互独立，无明确否定时待核项保留待核。 | `guidance_art10_report_harbor_est_iff`, `guidance_art10_report_harbor_neg_iff`, `guidance_art10_criticism_harbor_est_iff`, `guidance_art10_criticism_harbor_neg_iff`, `guidance_art10_components_distinct_and_undetermined_witness`, `guidance_art10_provision_article`, `bridge_lawful_report_blocks_both_crimes`, `bridge_lawful_report_exact_slot_and_article` |
| 《法释〔2013〕21号》第2条（“情节严重”四项标准与零传播行政再犯） | 点击浏览满5000次或转发满500次、严重精神或自残自杀后果、二年内曾因诽谤受过行政处罚又诽谤、或其他严重情节之一成立即属“情节严重”；第（三）项在零点击、零转发时仍独立满足“情节严重”。 | `art2_serious_est_iff`, `art2_serious_neg_iff`, `art2_thresholds_and_zero_reach_recidivism_edges`, `art2_serious_monotonic_in_reach` |
| 《法释〔2013〕21号》第4条（一年内多次未经处理累计计算） | 一年内多次实施未经处理的网络诽谤行为，点击浏览累计满5000次或转发累计满500次时满足数量门槛，单次未达标而累计达标者亦触发入罪。 | `art4_cumulative_est_iff`, `art4_cumulative_neg_iff`, `art4_two_subthreshold_acts_combine_witness` |
| 《法释〔2013〕21号》第3条；《法发〔2023〕14号》第12、13条（自诉转公诉与程序分流） | 覆盖“严重危害社会秩序和国家利益”七项司法解释情形与五项指导意见细化情形；任一确立时桥接主干第246条第2款严格否定“告诉才处理”并转入公诉，全部否定时维持自诉，无明确否定时两分量保留待核。 | `art3_guidance12_public_harm_est_iff`, `art3_guidance12_public_harm_neg_iff`, `bridge_complaint_vs_public_components_iff`, `bridge_complaint_vs_public_second_eq`, `bridge_complaint_vs_public_distinct_witness` |
| 《法释〔2013〕21号》第5条（寻衅滋事转罪双路径） | 第1款辱骂恐吓须叠加“情节恶劣、破坏社会秩序”转致第293条第1款第（二）项；第2款编造或明知散布虚假信息须叠加“起哄闹事、造成公共秩序严重混乱”转致第（四）项，两分量相互独立。 | `art5_prong2_est_iff`, `art5_prong2_neg_iff`, `art5_prong4_est_iff`, `art5_prong4_neg_iff`, `art5_components_distinct_witness` |
| 《法释〔2013〕21号》第6条（网络发布或删除信息威胁敲诈桥接） | 以发布、删除网络信息威胁要挟索财时直连主干第274条与《法释〔2013〕10号》模型；叠加被害人过错且情节显著轻微危害不大时严格阻断敲诈定罪，仅过错且非显著轻微时触发酌情从宽。 | `art6_bridge_negated_and_undetermined`, `art6_bridge_victim_fault_minor_excludes_extortion`, `art6_bridge_victim_fault_non_minor_triggers_leniency` |
| 《法释〔2013〕21号》第7条（有偿删帖或有偿发布虚假信息非法经营阶梯） | 以整数人民币“分”刻画个人（经营额5万元或违法所得2万元，5倍升档为25万元或10万元）与单位（经营额15万元或违法所得5万元，5倍升档为75万元或25万元）两档门槛、±1分边界及“1:3”对“2:5”的非对称比例特征。 | `art7_individual_exact_fen_edges`, `art7_unit_exact_fen_edges_and_asymmetric_ratio`, `art7_individual_established_iff`, `art7_individual_negated_iff`, `art7_unit_established_iff`, `art7_unit_negated_iff`, `art7_asymmetric_profit_to_turnover_ratio` |
| 《法释〔2013〕21号》第8条（明知帮助共同犯罪） | 明知他人实施上述网络犯罪并提供资金、场所或技术支持等帮助之一的，按共同犯罪论处；明知否定或三类帮助均否定时排除本路径。 | `art8_accomplice_est_iff`, `art8_accomplice_neg_iff`, `art8_accomplice_edges` |
| 《法释〔2013〕21号》第9条（竞合从一重处断） | 同时构成《刑法》第221条、第278条、第291条之一等并存罪名时，择法定最高主刑月数较重者定罪处罚；任一罪名状态未决时不提前坍缩为单罪。 | `art9_concurrency_heavier_wins`, `art9_single_branch_and_article`, `art9_concurrency_concrete_statute_witness` |
| 《法发〔2023〕14号》第8条（网络暴力五项法定从重处罚） | 基础违法犯罪确立前提下，具备针对未成年人或残疾人、组织水军打手、编造“涉性”话题、利用“深度合成”生成式人工智能、网络服务提供者发起组织五项之一即依法从重。 | `guidance_art8_aggravated_est_iff`, `guidance_art8_aggravated_neg_iff`, `guidance_art8_sexual_and_ai_edges` |

**模型边界与规范说明。** 金额统一以整数人民币分计（1 元 = 100 分），时间窗口（一年内、二年内）及“情节恶劣”“受损名誉”“公共秩序严重混乱”等开放概念由外部案卷事实核定，不作固定天数近似。第2条第（三）项零传播入罪与第7条个人/单位“1:3”对“2:5”门槛比例差异均按现行原文如实呈现，属于有待实务与学理结合语境评估的制度特征，不武断认定为立法瑕疵。
