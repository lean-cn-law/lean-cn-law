## 企业国有资产法董监高国有资产损失赔偿责任、收入追缴、重大损失免职与恶意串通交易无效

《中华人民共和国企业国有资产法》 · cn_05_042 · 2009-05-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.StateOwnedAssets.LiabilityAndTransactionValidity` · 命名空间 `CnLaw.Semantics.Economic.StateOwnedAssets.LiabilityAndTransactionValidity`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 70 | 委派股东代表身份、未按指示履职、造成国有资产损失三者合取，全部确立时承担赔偿责任；国家工作人员并依法给予处分，以责任成立与国家工作人员身份为前提（羁束义务，分列）；未造成损失时责任与处分均不成立；主体不符（含未定）返回未定，不编码为不承担责任。 | `representativeLiability_established_iff`, `representativeLiability_discipline_needs_both`, `representativeLiability_no_loss_no_compensation`, `representativeLiability_outside_scope_undetermined` |
| 71.1 | 董监高有第1款所列七类行为之一（第七项开放兜底，外部核定）并造成国有资产损失时承担赔偿责任；国家工作人员并给予处分；无损失或行为被否定时责任不成立；主体不符返回未定。 | `managerBreachLiability_established_iff`, `managerBreachLiability_no_loss_no_compensation`, `managerBreachLiability_misconduct_negated_blocks`, `managerBreachLiability_outside_scope_undetermined` |
| 71.2 | 董监高因第1款所列行为取得收入的，依法追缴或归国家出资企业所有；不以造成损失为要件，与第1款赔偿责任独立成立；主体不符返回未定。 | `illgottenIncomeRecovery_established_iff`, `illgottenIncomeRecovery_independent_of_loss`, `illgottenIncomeRecovery_outside_scope_undetermined` |
| 71.3 | 由出资人职责机构任命或建议任命的董监高有第1款行为之一并造成国有资产重大损失的，由该机构依法予以免职或提出免职建议（羁束义务）；以重大损失为门槛，一般损失不足以触发；主体不符返回未定。 | `majorLossDismissal_established_iff`, `majorLossDismissal_general_loss_insufficient`, `majorLossDismissal_outside_scope_undetermined` |
| 72 | 关联方交易、国有资产转让等交易中，当事人恶意串通并损害国有资产权益三要件合取时交易无效；任一要件被否定即不生效（negated 主导）；未定只在其余要件确立时传播为未定；交易类型含等字兜底，外部核定。 | `collusionTransactionInvalid_established_iff`, `collusionTransactionInvalid_negated_dominates`, `collusionTransactionInvalid_undetermined_only_when_relevant` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S042），全法共77条，2009-05-01 施行且未修正。既有登记第5、19、25、31、34、45、47、48、49、50、53、54、55、56、73、76条不重证（第73条禁入阶梯由其他专题覆盖）。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时传播，主体不符返回未定而非责任否定。待法学复核：损失与重大损失的认定标准、七类行为的开放兜底、处分种类与免职程序、恶意串通与损害国资权益的认定、交易类型等字兜底范围。
