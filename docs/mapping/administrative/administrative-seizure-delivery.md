## 《行政强制法》第 18、24 条查封扣押缺席交付与第 65 条第（二）项、第 68 条金融机构责任

[《中华人民共和国行政强制法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html)（2011 年 6 月 30 日通过，2012 年 1 月 1 日施行，`cn_04_057`，现行版 71 条）。
模块 `CnLaw.Semantics.Administrative.Enforcement.SeizureAndFreeze`，命名空间 `CnLaw.Semantics.SeizureAndFreeze`。

本专题正面核验两组来自统一缺陷账本的高优先级线索（均仍为待法学复核，不自行定性）：
- `7f8dabcd0186`、`924d7395c5c3`：第 18 条第（八）（九）项与第 24 条当场交付在当事人缺席时的衔接；
- `2735073bec5c`：第 65 条第（二）项“致使存款、汇款转移”要件对“不划拨但未转移”的适用边界。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 18 条 | 到场时由执法人员与当事人签名/盖章（已签名与拒签已注明分列两事实，签名路径为二者之或）；不到场时邀请见证人到场并由见证人与执法人员签名/盖章。三值事实未核定时不作合规判断；到场拒绝签名且未注明（且未签名）则第 18 条签名路径被阻断。 | `article18Record_iff`、`refusal_not_noted_blocks`、`partySignaturePathSatisfied_iff`、`partyRefusalNoted_three_state` |
| 第 18、24 条 | 第 18 条见证人路径可在当事人缺席时独立完成，但第 24 条字面要求当场交付查封、扣押决定书和清单，清单一式二份由当事人和行政机关分别保存；本专题将“仅限当事人本人当场交付”明确标为严格解释假设。同一缺席案件因此不能同时满足两套字面要求。见证笔录、实际代收（实际收受）与另期送达的完成分别建模；允许见证人代收或另期送达属于修法或解释候选，且见证人仅签名不能推出已送达。模型显式证明字面读法与该候选的分歧及仅见证签名不成立。 | `absent_party_literal_gap`、`absent_party_no_literal_seizure`、`witness_reading_diverges`、`witness_signature_alone_not_delivery`、`refusal_noted_satisfies_literal` |
| 第 65 条第（二）项 | 按同一路径配对刻画字面条款：应冻结而不冻结，或应划拨而不划拨，并致使存款、汇款转移；不允许义务与不作为交叉匹配。银行负有立即划拨义务且不划拨、但款项未被转移时，第 65 条第（二）项字面不成立；交叉取值亦不成立；以同一路径取消转移要件或独立列举不作为为内容的对照规则在同一事实上成立，标为修法/解释候选而非现行明文。 | `article65Item2_iff`、`article65Item2_cross_path_not_match`、`nontransfer_omission_escapes_article65_2`、`patched_article65_resolves_nontransfer`、`article65Item2_unknown_transfer` |
| 第 68 条 | 赔偿以独立核定的违反本法规定并造成损失为并列前提，不把第 65 条第（二）项是否成立当作唯一违法依据。未造成损失时无本条赔偿落点；发生转移但无损失时第 65 条第（二）项字面成立而第 68 条赔偿不成立；违反第 47 条但未转移且存在因果损失时，即使第 65 条第（二）项不成立，仍可进入第 68 条赔偿要件审查（其他赔偿要件仍待审查）。 | `article68Liability_iff`、`article68Liability_three_state_iff`、`nontransfer_omission_escapes_article65_2`、`loss_without_transfer_independent_violation`、`transfer_without_loss_separates_remedies` |
| 综合边界 | 同一组合成输入同时验证：到场拒绝签名未注明阻断、缺席见证通过第 18 条但不满足第 24 条字面交付、不划拨且未转移不落入第 65 条第（二）项且无第 68 条损失赔偿。 | `boundary_witnesses` |

**建模边界**　查封、扣押的涉案范围、生活必需品限制、管辖、期限与救济均不在本模块；冻结、划拨义务的合法依据、转移事实与损失事实均作为外部核定输入，不自动推定。三值逻辑 `FactStatus` 区分已证实、已排除与待核定；契约使用全称定理，不靠单点算例。未认定立法瑕疵，最终法学定性待复核。
