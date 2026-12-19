## 证券投资者保护与纠纷救济

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesInvestor.ProtectionRemedies`，命名空间 `CnLaw.Semantics.SecuritiesInvestor.ProtectionRemedies`。

[《中华人民共和国证券法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=69345)（cn_03_013）于2019-12-28修订公布，2020-03-01施行。所引[证监会第六章原文](https://www.csrc.gov.cn/fujian/c105584/c1288028/content.shtml)与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。2026-12-19检索未见2026-08-28后通过的修废决定。[2026-11-06修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)不涉及本法。

普通投资者与证券公司发生证券业务纠纷，即使尚未请求调解，公司也已负有举证义务。下表把义务、权限与实际履行分开，只核各款所列问题。

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 第88条第2款 | 在购买证券或接受服务时，拒绝提供信息或未按明示要求提供信息，任一成立即触发证券公司告知后果及按规定拒绝销售、提供服务的义务。两项均否才否定这一触发条件。 | `investor_refusal_duties` |
| 第89条第2款 | 普通投资者纠纷触发证券公司的举证义务。须证明行为合规及不存在误导、欺诈等情形。任一项确定不能证明即触发相应赔偿责任。合规已证明而另一项待审，赔偿仍待定。 | `investor_burden_scope`、`investor_proof_failure` |
| 第90条第3款 | 公开征集股东权利时，直接有偿或变相有偿均触犯禁令。无需先确认征集人资格。未触犯本款不能推出征集合法。 | `investor_solicitation_ban` |
| 第92条第3款 | 债券发行人未按期兑付本息，受托管理人可接受委托。以自己名义代表持有人提起或参加程序还须有相应委托。部分持有人即可。仅有民事诉讼委托不及清算。 | `investor_trustee_authority`、`investor_partial_mandate` |
| 第94条第1款后句 | 沿用第89条的当事人与纠纷事实。证券业务性质和普通投资者的调解请求均成立才触发不得拒绝。未请求不消除举证义务。 | `investor_mediation_scope`、`investor_mediation_request`、`investor_dispute_routes` |
| 第95条第3款 | 投资者保护机构启动时按有效委托的投资者去重计数。“以上”含本数，49人不足，50、51人达标。人数缺失时启动待定。个人进入登记范围还须经证券登记结算机构确认且未明确退出。即使人数待核，已有效退出者也排除在外。 | `investor_initial_cutoff`、`investor_representative_scope`、`investor_unknown_count`、`investor_registration_limits`、`investor_fifty_boundary` |

每次核对同一事项。适用主体、材料一致性和程序前提由外部核定，相关范围检查未通过时返回未定。第90条直接查行为。其余事实分为成立、否定、待定。否定仅限所查条件，不推断免责、赔偿额或实际登记。

[最高法关于证券纠纷代表人诉讼的规定](https://www.court.gov.cn/zixun/xiangqing/245501.html)（2020-07-31施行）第32、34至36条说明如何核实第95条输入。按公告期间的特别授权计数，退出是否有效另核。诉中退出使授权人数降至50人以下不影响已取得的代表人资格。模型不把剩余人数传作启动人数，不计算退出期限或裁断资格存续。
