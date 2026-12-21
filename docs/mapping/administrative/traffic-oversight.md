## 交通执法中的回避、监督与轻微违法放行

模块 `CnLaw.Semantics.Administrative.TrafficOversight.Enforcement`，命名空间 `CnLaw.Semantics.TrafficOversight`。

[《中华人民共和国道路交通安全法》](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)（`cn_04_044`）采用 2021-04-29 [修改决定](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html)公布并施行后的文本。所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/道路交通安全法` 一致。2026-12-19 检索未见 2026-08-28 后通过新版本或废止本法的决定。[修订草案](https://www.bjrd.gov.cn/xwzx/fzlt/202611/t20261117_4948735.html)仍按草案处理，2026-11-06 修改十五部法律的决定不涉及本法。

| 条款 | 适用条件、效果与对照 | 定理 |
| --- | --- | --- |
| 82(1) | 交管部门收缴的罚款及依法没收的违法所得逐笔核对。应缴额为正时，少一分仍有缺口，足额则无缺口，多记一分待核。缺任一金额或应缴为零也待核。 | `traffic_treasury_shortfall`, `traffic_treasury_missing`, `traffic_treasury_cent` |
| 83(1)(一)–(三) | 交通警察调查处理违法行为或事故时，本人是当事人、本人是当事人近亲属、本人或其近亲属与案件有利害关系，任一成立即须回避。与当事人有其他关系还须可能影响公正。仅此关系成立而风险待核，其他事由均否时，回避待定。 | `traffic_other_tie_test`, `traffic_recusal_required`, `traffic_recusal_negative` |
| 84(3) | 上级交管部门应监督下级交管部门的执法活动。已经监督时，义务成立而未履行的判断为否。 | `traffic_supervision_duty` |
| 85(2) | 机关收到本款检举或控告后，按职责及时查处。收到但职责待核，义务待定。明确不属职责时，仅否定本句下该机关的查处义务。 | `traffic_complaint_remit` |
| 86(1) | 任何单位向交管部门直接或变相下达罚款指标均在禁令内。即使两类指标均已排除，交管部门一经正式采用罚款数额作为交通警察考核标准，即命中考核禁令。首轮考核尚未开展或进度不明均不改变结论。是否正式采用尚未查明时，结论待核。 | `traffic_quota_forms`, `traffic_assessment_by_adoption`, `traffic_assessment_criterion` |
| 87(1)–(2) | 交管部门及其交通警察须及时纠正违法。情节轻微而通行影响待查，纠正义务成立，放行程序待定。确认未影响通行才适用该轻微违法程序。已放行时另核此前是否既指出违法又给予口头警告，事后补做不计。 | `traffic_correction_scope`, `traffic_release_route`, `traffic_minor_correction`, `traffic_before_release` |

主体或场景不符时，具体义务和禁令的判断保留未定。案类、身份、亲属关系、履职事实、职责范围、变相指标、轻微程度及通行影响由外部核实。证据冲突的事实填待核，其他已确定条件足以决定结果时仍可得出结论。金额用整数分，异常账目转核是建模约定。

第82条仅核缴库，不裁断罚缴分离的例外。第84条只核上下级监督，第85条只核收件机关的查处义务，第86条不处理拒绝指令和报告。第87条不决定具体处罚，也不规定指出违法和口头警告两步相互之间的时间间隔。
