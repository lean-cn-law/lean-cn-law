## 增值税法征收管理（第28—34条）

《中华人民共和国增值税法》 · cn_05_067 · 2026-01-01 施行 · 核对 2026-12-19

模块 `CnLaw/Semantics/Economic/ValueAddedTax/CollectionAdministration.lean` · 命名空间 `CnLaw.Semantics.Economic.ValueAddedTax.CollectionAdministration`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 28.1 | 应税交易纳税义务时点：收讫款项/取得索取凭据当日与先开票当日两个时点择一（established 主导 or），均否定则未锚定，任一未核定保持未定。 | `taxableOccurrence_*` |
| 28.2 | 视同应税交易以完成当日为时点、进口货物以报关进口当日为时点，按交易类型分列（恒等映射），与应税交易时点不归并。 | `deemedOccurrence_*, importOccurrence_*` |
| 28.3 | 扣缴义务发生时间从属于纳税人义务发生当日（义务主体相对性，恒等映射）；纳税人义务未锚定时扣缴时点无从锚定。 | `withholdingOccurrence_*` |
| 29.1 | 有固定生产经营场所向机构地/居住地申报；无固定场所向交易发生地申报，未申报由机构地补征（补征为救济权力，不编码为禁止）。 | `fixedPlaceDuty_*, noFixedPlaceDuty_*, supplementaryLevy_*` |
| 29.2 | 总分机构跨县汇总申报以省级以上财税主管部门批准为必要条件（合取 fail-closed），「可以汇总」为裁量许可非羁束义务。 | `branchConsolidation_*` |
| 29.3 | 自然人不动产/自然资源/建筑服务按对象所在地申报、进口货物按海关规定地点申报，按类型分列不合并。 | `naturalPersonPlaceDuty_*, importPlaceDuty_*` |
| 30.1 | 具体计税期间由主管税务机关核定（裁量授权）；「不经常发生可按次纳税」为裁量许可（恒等映射，非羁束义务）。 | `periodDetermination_*, perOccasionPermission_*` |
| 30.2 | 月/季档次期满之日起十五日内申报，十日/十五日档次自次月一日起十五日内申报，两个起算锚点分列；外部期间参数不臆算。 | `monthlyQuarterlyFiling_*, shortPeriodFiling_*` |
| 30.3 | 扣缴义务人解缴税款期限依前两款、进口货物按海关规定期限（转致适用，恒等映射）。 | `withholdingFilingPeriod_*, importFilingPeriod_*` |
| 31.1 | 十日/十五日档次应当自期满之日起五日内预缴（羁束义务，与第30条申报义务独立，恒等映射）。 | `shortPeriodPrepayment_*` |
| 31.2 | 「法律、行政法规另有规定的从其规定」为授权转致兜底，本法文本不含具体例外，对任何查询恒未定。 | `prepaymentException_*` |
| 32.1 | 境内增值税由税务机关征收、进口货物增值税由海关代征，按货物来源相对性分列（恒等映射）。 | `taxAuthorityCollection_*, importCustomsCollection_*` |
| 32.2 | 海关应当向税务机关提供代征增值税与出口报关信息（羁束义务，方向海关→税务机关）。 | `customsInfoDuty_*` |
| 32.3 | 个人携带/寄递进境物品计征办法由国务院制定并备案，授权转致，本法文本不含具体办法，恒未定。 | `personalGoodsMeasure_*` |
| 33.1 | 出口/跨境零税率退免税申报以「适用零税率」为必要条件（fail-closed，恒等映射，「应当」羁束义务）。 | `exportRefundDuty_*` |
| 33.2 | 出口退免税具体办法由国务院制定，授权转致，本法不含具体退税率与流程，恒未定。 | `exportRefundMeasure_*` |
| 34.1 | 纳税人应当依法开具和使用增值税发票（羁束义务，恒等映射）。 | `invoiceDuty_*` |
| 34.2 | 「国家积极推广使用电子发票」为倡导性政策事实，不编码为纳税人义务（恒等映射，与开具义务分列）。 | `electronicInvoicePromotion_*` |

所引原文逐字核对国家税务总局政策法规库（fgk.chinatax.gov.cn）与上海市税务局 2024-12-25 通过全文，并与仓库固定镜像 CnLawNational.N.Economic.S067 / CnLawNational.S.Economic.S067（s_28—s_34 均 .inForce，s_29、s_30 标注 .discretionaryMay，施行日 2026-01-01）双向一致，全法 38 条。2024-12-25 第十四届全国人大常委会第十三次会议通过（主席令第四十一号），2026-01-01 施行，《增值税暂行条例》同时废止。既有登记第10条与在审 feat PR #2717（第8/9/11/12/14/21/23条）、#1818/#1407（第24条）、#1403（第20条）、#1413（第27条）、#1409（第26条）等均不触及第28—34条。第35—38条不在本专题范围。第28条三类时点按交易类型分列、第29条五类地点按纳税人类型分列、第32条征收主体按货物来源分列，均不建有限枚举规避检查；「应当」羁束义务与「可以」裁量许可分列。总分机构汇总以省级以上批准、出口退税以适用零税率为必要条件（fail-closed）；第31条第2款、第32条第3款、第33条授权转致条款本法文本不含具体内容，查询恒为未定，不臆造例外、办法或退税率。具体日历日期、期间性质（自然日/工作日）与退税率由外部核定。事实按强克莱尼三值语义：negated 主导 and、established 主导 or、undetermined 保持。待法学复核：起算日顺延规则、汇总申报裁量行使、授权办法内容、倡导性政策的义务边界。
