# 《中华人民共和国企业所得税法》第38—53条 · 特别纳税调整与征收管理 语义映射

- 法名：《中华人民共和国企业所得税法》（`cn_05_040`）
- 版本：2007-03-16 通过；2017-02-24 第一次修正；2018-12-29 第二次修正（主席令第二十三号），现行文本 2018-12-29 施行，全法 60 条。
- 映射条款：第38—53条（第五章源泉扣缴、第六章特别纳税调整、第七章征收管理）。
- 语义模块：`CnLaw.Semantics.Economic.CorporateIncomeTax.SpecialTaxAdjustmentAndCollection`。
- 登记分片：`data/semantic_coverage/enterprise-income-tax-special-adjustment-collection.json`。
- 信源状态：国家税务总局政策法规库旧链与 gov.cn / 人大网旧正文链本轮跳栏目首页，未取得可逐字核对的在线全文；引文以仓库固定镜像 `CnLawNational.N.Economic.S040` 逐字为准（CI 亦以此校验）。法大大睿契 MCP 本轮未检出，连续不可用；未用案号识别工具。
- 三值语义：复用 `CnLaw.Organization.FactStatus` 强克莱尼语义（negated 主导 and、established 主导 or、not 保持未定）；范围外返回未定，不编码禁止或许可。

## 条款与定理

### 第38条
- `designatedWithholder_established_iff` — 税务机关可指定扣缴义务人的授权成立，当且仅当已核定非居民企业境内工程作业或劳务所得存在。
- `designatedWithholder_negated_blocks` — 境内所得不存在时，指定扣缴义务人的授权不成立。
- `designatedWithholder_undetermined_stays` — 境内所得未核定时，指定授权保持未定，不臆断。

### 第39条
- `recoveryLevy_established_iff` — 从其他收入项目追缴税款的授权成立，当且仅当已核定纳税人未依法缴纳。
- `recoveryLevy_negated_blocks` — 纳税人已依法缴纳时，追缴授权不成立。

### 第40条
- `withheldTaxRemittance_established_iff` — 代扣税款按期缴库并报送报告表的义务成立，当且仅当缴库与报送两项事实均成立。
- `withheldTaxRemittance_negated_if_any` — 缴库或报送任一项否定，义务未完全履行。
- `withheldTaxRemittance_undetermined_if_any` — 缴库未定时整体未定；缴库成立时结果随报送状态而定。

### 第41条
- `armLengthAdjustment_established_iff` — 关联业务往来的独立交易调整权成立，当且仅当不符合独立交易原则且减少应纳税额两项均成立。
- `armLengthAdjustment_negated_if_any` — 两项触发事实任一否定，调整权不成立。
- `armLengthAdjustment_undetermined_if_any` — 不符合独立交易原则未定时整体未定；成立时结果随减少应纳税额状态而定。
- `costSharing_established_iff` — 关联方共同成本按独立交易原则分摊的义务成立，当且仅当共同成本发生且已合规分摊。
- `costSharing_negated_if_any` — 两项合取事实任一否定，分摊义务不成立。

### 第42条
- `advancePricingArrangement_established_iff` — 预约定价安排达成，当且仅当企业提出且经协商确认。
- `advancePricingArrangement_negated_if_any` — 企业提出或协商确认任一否定，安排未达成。

### 第43条
- `relatedPartyReport_established_iff` — 附送年度关联业务往来报告表的义务成立，当且仅当报送年度申报表且存在关联业务往来。
- `relatedPartyReport_negated_if_any` — 两项合取事实任一否定，附送义务不成立。
- `investigationCooperation_established_iff` — 关联调查提供资料的义务成立，当且仅当调查进行中且主体属法定提供资料范围。
- `investigationCooperation_negated_if_any` — 两项合取事实任一否定，提供资料义务不成立。

### 第44条
- `taxAssessment_established_if_refusal` — 不提供关联往来资料的情形，触发税务机关核定权。
- `taxAssessment_established_if_false` — 提供虚假关联往来资料的情形，触发核定权。
- `taxAssessment_established_if_incomplete` — 提供不完整关联往来资料的情形，触发核定权。
- `taxAssessment_negated_only_all` — 不提供、虚假、不完整三项全部否定时，核定权才不触发。

### 第45条
- `cfcIncomeInclusion_established_iff` — 受控外国企业利润计入当期收入，当且仅当控制关系、实际税负明显偏低、非因合理经营需要不分配、利润可归属四项均成立。
- `cfcIncomeInclusion_negated_if_any` — 四项合取触发事实任一否定，利润不计入。
- `cfcIncomeInclusion_undetermined_if_any` — 控制关系未定时，利润计入保持未定。

### 第46条
- `thinCapInterestDeductionBarred_established_iff` — 资本弱化超比例利息支出不得扣除的禁止成立，当且仅当债权性投资与权益性投资比例超过规定标准。
- `thinCapInterestDeductionBarred_negated_and_scope` — 未超比例时禁止不成立；比例未核定时保持未定，禁止规范不倒置。

### 第47条
- `generalAntiAvoidance_established_iff` — 一般反避税调整权成立，当且仅当安排不具合理商业目的且减少应纳税额。
- `generalAntiAvoidance_negated_if_any` — 两项合取事实任一否定，调整权不成立。

### 第48条
- `backTaxAndInterest_established_iff` — 补征税款义务成立，当且仅当已作出纳税调整且需要补税；加收利息内容转致国务院规定，不臆造。
- `backTaxAndInterest_negated_if_any` — 已作出调整或需补税任一否定，补征义务不成立。

### 第49条
- `collectionLawReference_undetermined` — 征收管理转致《税收征收管理法》的条款恒返回未定，不臆造被转致法律的内容。

### 第50条
- `residentTaxLocation_established_iff` — 居民企业纳税地点规则适用，当且仅当登记注册地在中国境内或实际管理机构所在地在中国境内（择一）。
- `residentTaxLocation_negated_only_all` — 登记注册地与实际管理机构地均否定时，纳税地点规则不适用。
- `residentTaxLocation_established_if_any` — 登记注册地或实际管理机构地任一成立时，纳税地点规则适用。
- `consolidatedPayment_established_iff` — 境内不具法人资格营业机构存在时，汇总计算缴纳企业所得税的义务成立。

### 第51条
- `nonresidentTaxLocation_established_iff` — 非居民取得第三条第二款所得时，适用机构、场所所在地纳税地点规则。
- `nonresidentConsolidation_established_iff` — 非居民主要机构汇总缴纳，当且仅当境内设立两个以上机构场所、符合规定条件且企业选择汇总三项均成立。
- `nonresidentWithholderLocation_established_iff` — 非居民取得第三条第三款所得时，适用扣缴义务人所在地纳税地点规则。

### 第52条
- `consolidationBarred_established_iff` — 企业间合并缴纳的禁止成立，当且仅当属企业间合并情形且国务院无另行规定。
- `consolidationBarred_negated_with_exception` — 国务院另有规定时，本条对企业间合并缴纳的禁止不适用。

### 第53条
- `taxYearCalendar_established_iff` — 按公历1月1日至12月31日计算纳税年度，当且仅当属本条公历年度口径。
- `shortTaxYear_established_iff` — 以实际经营期为一个纳税年度，当且仅当年度中间开业或终止且实际经营期不足十二个月。
- `shortTaxYear_negated_if_any` — 两项合取事实任一否定，不适用实际经营期纳税年度。
- `liquidationTaxYear_established_iff` — 以清算期间为一个纳税年度，当且仅当企业依法清算。
- `liquidationTaxYear_undetermined_stays` — 清算事实未核定时，清算期间纳税年度保持未定。
