## 税收征收管理法税务检查（第54—59条）

《中华人民共和国税收征收管理法》 · cn_05_012 · 2015-04-24 修正施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.TaxCollection.TaxInspection` · 命名空间 `CnLaw.Semantics.Economic.TaxCollection.TaxInspection`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 54（六） | 存款账户查询须县以上局长批准且凭许可证明（两项合取，negated 主导，fail-closed），缺一不得查询。 | `depositQueryAuthorized_established_iff`, `depositQueryAuthorized_fail_closed`, `depositQueryAuthorized_both_undetermined` |
| 54（六） | 储蓄存款查询须设区市以上局长批准且限于案件调查（与存款账户批准层级不同，术语相对性分列）；条件不合保持未定不编码禁止。 | `savingsQueryAuthorized_established_iff`, `savingsQueryAuthorized_not_case`, `savingsQueryAuthorized_higher_approval_gate`, `savingsQueryAuthorized_both_undetermined` |
| 54 末 | 查询资料不得用于税收以外用途（对超范围使用取反）。 | `useBeyondTaxProhibited_established_iff`, `useBeyondTaxProhibited_outside_use_not_compliant` |
| 55 | 逃避纳税义务行为与明显转移隐匿迹象合取，再受批准权限门控（fail-closed）；『可以』为裁量授权，非羁束义务。 | `priorPeriodMeasure_established_iff`, `priorPeriodMeasure_negated_dominates` |
| 56 | 接受检查义务仅针对依法进行的检查（合法性为必要条件，范围外未定）；不得拒绝隐瞒（对拒绝隐瞒取反）。 | `acceptInspectionRequired_identity`, `acceptInspectionRequired_unlawful_no_duty`, `noRefuseNoConceal_established_iff`, `noRefuseNoConceal_refusal_negates_duty` |
| 57 | 税务机关调查权与有关单位和个人如实提供义务主体不同（术语相对性分列）；提供义务以依法调查为必要条件。 | `thirdPartyCooperation_established_iff`, `thirdPartyCooperation_unlawful_no_duty`, `thirdPartyCooperation_both_undetermined` |
| 58 | 记录、录音、录像、照相、复制授权限于案件调查且与案件有关（合取，裁量授权），条件不合保持未定。 | `evidenceRecordingAuthorized_established_iff`, `evidenceRecordingAuthorized_not_case` |
| 59 | 出示检查证与通知书为羁束义务（合取缺一不可）；未出示时被检查人有权拒绝（对已出示取反，防御性权利）。 | `showCredentialDuty_established_iff`, `showCredentialDuty_either_missing`, `refusalRight_established_iff`, `refusalRight_shown_no_refusal` |

所引原文逐字核对国家税务总局官网现行全文与仓库固定镜像逐条规范层（CnLawNational.N.Economic.S012，现行版施行日 2015-04-24），全法94条。镜像用字「帐簿／记帐凭证／存款帐户」为旧字形，官网用「账簿／记账凭证／存款账户」，引文从镜像逐字；字形差异不影响规范含义。1992-09-04 通过、2001-04-28 修订、2013 与 2015 两次修正，现行版本为 2015-04-24 第三次修正。版本陷阱：2026-11-06 修订草案一审并征求意见（六章100条），截至 2026-12-18 未通过未生效，不作为现行规则；条号以现行 94 条版为准。镜像引文截断披露：第57条调查权 quotation 止于引导句（尾部逗号），款项细节入 scopeNote/supporting 不伪造引文字句。事实未定时按强克莱尼三值语义传播，范围外返回未定而非义务否定；裁量授权（可以）与羁束义务（应当／必须／不得）分列，必要条件一律 fail-closed。待外部核定：批准与许可、案件调查性质、批准层级、逃避与隐匿事实、检查合法性、资料相关性、是否出示检查证与通知书。
