import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国增值税法》第28条至第34条 · 征收管理

2024-12-25 第十四届全国人民代表大会常务委员会第十三次会议通过（主席令第四十一号），
自 2026-01-01 起施行，全法共 38 条。第五章「征收管理」为第28—38条，本专题只核
第28—34条（纳税义务发生时间、纳税地点、计税期间与申报期限、预缴、征收机关、
出口退免税、发票）；第35—37条（涉税信息共享、征管法律适用、法律责任）与第38条
（施行与废止暂行条例）不在本专题范围。

原文逐字核对国家税务总局政策法规库（fgk.chinatax.gov.cn）与上海市税务局全文，
并与仓库固定逐条规范层镜像 CnLawNational.N.Economic.S067 / CnLawNational.S.Economic.S067
双向一致（s_28—s_34 均为 .inForce；s_29、s_30 标注 .discretionaryMay，映射条文中的
「可以」裁量授权）。镜像锚点 lexifina/china-law@8cfb75cfc5，施行日期 2026-01-01。

三层查重：远程登记分片 cn_05_067 仅第10条已登记；在审 feat PR #2717 覆盖第8、9、
11、12、14、21、23 条，#1818/#1407 第24条、#1403 第20条、#1413 第27条、#1409
第26条、#1399 第15/17条、#1398 第19/20条、#1381 第15条等已合并，均不触及第28—34条；
工作区无同名专题结论。本区间为未登记空白，按同法不同条款可并存先例独立建模。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第28条三类纳税义务发生时间是按交易类型分列的三种锚定规则（应税交易收讫款项/
   取得索取凭据当日、先开票者为开票当日；视同应税交易完成当日；进口报关进口当日），
   按术语相对性分列，不归并为一个共享时点谓词；扣缴义务发生时间从属于纳税人义务
   发生当日（义务主体相对性）。「先开具发票的」是同一交易内的时点提前规则（析取
   established 主导），不臆断具体日期。
2. 第29条五类纳税地点按纳税人类型分列（有固定场所、无固定场所、自然人不动产等、
   进口货物、扣缴义务人），不建有限枚举规避检查；总分机构跨县汇总申报以「省级以上
   批准」为必要条件（fail-closed），且「可以汇总」是裁量许可非羁束义务。
3. 第30条计税期间四种为法定明列（十日、十五日、一个月、一个季度），具体期间由主管
   税务机关「核定」（裁量授权）；「不经常发生应税交易的，可以按次纳税」是裁量许可。
   十日/十五日档次「自次月一日起十五日内」与月/季档次「自期满之日起十五日内」是
   两个不同起算锚点，分列建模；「十五日」「五日」为外部期间参数，不臆算自然日/工作日。
4. 第31条十日/十五日档次「应当自期满之日起五日内预缴」为羁束义务（应当），
   与第30条申报义务是两项独立义务，不互相吸收；「法律、行政法规另有规定的，从其规定」
   为授权转致兜底，本法文本不含具体例外内容，查询恒为未定，须外部核定。
5. 第32条征收主体按货物来源相对性分列：境内增值税由税务机关征收，进口货物由海关
   代征；海关「应当」提供代征与报关信息为羁束义务（方向为海关→税务机关）；个人携带
   或寄递进境物品计征办法「由国务院制定，报全国人大常委会备案」为授权转致，恒未定。
6. 第33条出口/跨境零税率退免税以「适用零税率」为必要条件（fail-closed），办理退免税
   为羁束义务；具体办法「由国务院制定」为授权转致，恒未定，不臆造退税率与流程。
7. 第34条「应当依法开具和使用增值税发票」为羁束义务；「国家积极推广使用电子发票」
   为倡导性政策（非义务），不编码为强制；电子发票与纸质发票同等效力属效力等值，
   不在本区间实体规则内，仅作术语相对性提示。

事实一律按 Organization.FactStatus 强克莱尼三值语义：negated 主导 and、
established 主导 or、not 保持 undetermined；范围外返回未定（undetermined），
不得编码为禁止或许可否定。「应当」（羁束义务）与「可以」（裁量授权/许可）分列，
不得互相替换。具体日期、期间性质（自然日/工作日）与退税率均由外部核定。
-/

namespace CnLaw.Semantics.Economic.ValueAddedTax.CollectionAdministration
open CnLaw CnLaw.Organization

-- ==================== 第28条 纳税义务发生时间 ====================

/-- 第28条第一款第一项：应税交易收讫款项或取得索取凭据当日；先开票的为开票当日。 -/
@[legal_source] def srcArt28a1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 28, "1"⟩
  quotation := "（一）发生应税交易，纳税义务发生时间为收讫销售款项或者取得销售款项索取凭据的当日；先开具发票的，为开具发票的当日。"

/-- 第28条第一款第二项：视同应税交易完成当日。 -/
@[legal_source] def srcArt28a2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 28, "1"⟩
  quotation := "（二）发生视同应税交易，纳税义务发生时间为完成视同应税交易的当日。"

/-- 第28条第一款第三项：进口货物报关进口当日。 -/
@[legal_source] def srcArt28a3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 28, "1"⟩
  quotation := "（三）进口货物，纳税义务发生时间为货物报关进口的当日。"

/-- 第28条第二款：扣缴义务发生时间为纳税人义务发生当日。 -/
@[legal_source] def srcArt28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 28, "2"⟩
  quotation := "增值税扣缴义务发生时间为纳税人增值税纳税义务发生的当日。"

/-- 应税交易纳税义务时点是否锚定：收讫款项（取得索取凭据）与先开票两个时点择一
    （established 主导 or），均否定时未锚定；任一未核定则保持未定。 -/
@[legal_model] def taxableOccurrence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt28a1
     methods := [.literal, .systematic]
     conclusion := "应税交易的纳税义务发生时间：收讫款项或取得索取凭据当日；先开票的为开票当日，两个时点择一。"
     scopeNote := "输入 paymentReceived 表示是否已收讫款项或取得索取凭据，invoiceIssuedFirst 表示是否先开具发票。两者择一（established 主导 or）即纳税义务时点已锚定；均否定时未锚定；任一未核定保持未定。不臆断具体日历日期。" },
   fun paymentReceived invoiceIssuedFirst => paymentReceived.or invoiceIssuedFirst⟩

theorem taxableOccurrence_established_if_either (p i : FactStatus) :
    taxableOccurrence.expected p i = .established ↔ p = .established ∨ i = .established := by
  cases p <;> cases i <;> decide

theorem taxableOccurrence_negated_only_both (p i : FactStatus) :
    taxableOccurrence.expected p i = .negated ↔ p = .negated ∧ i = .negated := by
  cases p <;> cases i <;> decide

theorem taxableOccurrence_undetermined_if_any (p i : FactStatus) :
    taxableOccurrence.expected p i = .undetermined ↔
      (p = .undetermined ∨ i = .undetermined) ∧ p ≠ .established ∧ i ≠ .established := by
  cases p <;> cases i <;> decide

/-- 视同应税交易纳税义务时点是否锚定：以完成视同应税交易为触发（恒等映射）。 -/
@[legal_model] def deemedOccurrence : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28a2
     methods := [.literal]
     conclusion := "视同应税交易的纳税义务发生时间为完成视同应税交易的当日。"
     scopeNote := "输入 completed 表示视同应税交易是否完成。established 表示完成时点已锚定；negated 表示未完成、本项不适用；undetermined 表示完成事实未核定，保持未定。与应税交易、进口货物时点按类型分列。" },
   fun completed => completed⟩

theorem deemedOccurrence_established_iff (a : FactStatus) :
    deemedOccurrence.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem deemedOccurrence_negated_stays :
    deemedOccurrence.expected .negated = .negated := by decide

theorem deemedOccurrence_undetermined_stays :
    deemedOccurrence.expected .undetermined = .undetermined := by decide

/-- 进口货物纳税义务时点是否锚定：以报关进口为触发（恒等映射）。 -/
@[legal_model] def importOccurrence : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28a3
     methods := [.literal]
     conclusion := "进口货物的纳税义务发生时间为货物报关进口的当日。"
     scopeNote := "输入 declared 表示货物是否报关进口。established 表示报关进口时点已锚定；negated 表示非进口货物、本项不适用；undetermined 表示报关事实未核定。" },
   fun declared => declared⟩

theorem importOccurrence_established_iff (a : FactStatus) :
    importOccurrence.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem importOccurrence_negated_stays :
    importOccurrence.expected .negated = .negated := by decide

/-- 扣缴义务发生时间是否锚定：从属于纳税人义务发生当日（义务主体相对性，恒等映射）。 -/
@[legal_model] def withholdingOccurrence : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28p2
     methods := [.literal, .systematic]
     conclusion := "扣缴义务发生时间为纳税人增值税纳税义务发生的当日。"
     scopeNote := "输入 taxpayerOccurred 表示纳税人义务时点是否已锚定。扣缴义务从属于纳税人义务（义务主体相对性，不与纳税人义务归并为同一谓词）。negated 表示纳税人义务未发生、扣缴时点无从锚定（范围外不适用，非禁止）；undetermined 保持未定。" },
   fun taxpayerOccurred => taxpayerOccurred⟩

theorem withholdingOccurrence_established_iff (a : FactStatus) :
    withholdingOccurrence.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem withholdingOccurrence_undetermined_stays :
    withholdingOccurrence.expected .undetermined = .undetermined := by decide

-- ==================== 第29条 纳税地点 ====================

/-- 第29条第一项：有固定生产经营场所向其机构所在地或居住地申报；总分机构跨县经批准可汇总。 -/
@[legal_source] def srcArt29a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "（一）有固定生产经营场所的纳税人，应当向其机构所在地或者居住地主管税务机关申报纳税。"

@[legal_source] def srcArt29Branch : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "总机构和分支机构不在同一县（市）的，应当分别向各自所在地的主管税务机关申报纳税；经省级以上财政、税务主管部门批准，可以由总机构汇总向总机构所在地的主管税务机关申报纳税。"

@[legal_source] def srcArt29b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "（二）无固定生产经营场所的纳税人，应当向其应税交易发生地主管税务机关申报纳税；未申报纳税的，由其机构所在地或者居住地主管税务机关补征税款。"

@[legal_source] def srcArt29c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "（三）自然人销售或者租赁不动产，转让自然资源使用权，提供建筑服务，应当向不动产所在地、自然资源所在地、建筑服务发生地主管税务机关申报纳税。"

@[legal_source] def srcArt29d : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "（四）进口货物的纳税人，应当按照海关规定的地点申报纳税。"

@[legal_source] def srcArt29e : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 29, "1"⟩
  quotation := "（五）扣缴义务人，应当向其机构所在地或者居住地主管税务机关申报缴纳扣缴的税款；机构所在地或者居住地在境外的，应当向应税交易发生地主管税务机关申报缴纳扣缴的税款。"

/-- 有固定生产经营场所纳税人的机构地/居住地申报义务是否成立（恒等映射）。 -/
@[legal_model] def fixedPlaceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29a
     methods := [.literal]
     conclusion := "有固定生产经营场所的纳税人，应当向其机构所在地或者居住地主管税务机关申报纳税。"
     scopeNote := "输入 hasFixedPlace 表示是否有固定生产经营场所。established 表示该项申报义务成立；negated 表示本项不适用（转由其他项判断，非禁止申报）；undetermined 保持未定。仅判义务成立与否，不核定具体税务机关。" },
   fun hasFixedPlace => hasFixedPlace⟩

theorem fixedPlaceDuty_established_iff (a : FactStatus) :
    fixedPlaceDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem fixedPlaceDuty_negated_stays :
    fixedPlaceDuty.expected .negated = .negated := by decide

/-- 总分机构跨县汇总申报资格：跨县 且 经省级以上财政税务主管部门批准（合取，
    批准为必要条件 fail-closed；「可以汇总」为裁量许可非羁束义务）。 -/
@[legal_model] def branchConsolidation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt29Branch
     methods := [.literal, .systematic]
     conclusion := "总分机构不在同一县（市）的分别申报；经省级以上财税主管部门批准，可以由总机构汇总申报。"
     scopeNote := "输入 crossCounty 表示总分机构是否跨县，approved 表示是否获省级以上财税主管部门批准。established 表示汇总申报资格成立（裁量许可，非必须汇总）；negated 主导 and（缺一即不成立，批准为必要条件 fail-closed）；undetermined 保持未定。" },
   fun crossCounty approved => crossCounty.and approved⟩

theorem branchConsolidation_established_iff (c a : FactStatus) :
    branchConsolidation.expected c a = .established ↔ c = .established ∧ a = .established := by
  cases c <;> cases a <;> decide

theorem branchConsolidation_negated_dominates (c a : FactStatus) :
    (c = .negated ∨ a = .negated) → branchConsolidation.expected c a = .negated := by
  cases c <;> cases a <;> decide

theorem branchConsolidation_undetermined_stays :
    branchConsolidation.expected .undetermined .established = .undetermined := by decide

/-- 无固定生产经营场所纳税人的交易发生地申报义务是否成立（恒等映射）。 -/
@[legal_model] def noFixedPlaceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29b
     methods := [.literal]
     conclusion := "无固定生产经营场所的纳税人，应当向应税交易发生地主管税务机关申报纳税；未申报的由机构地补征。"
     scopeNote := "输入 noFixedPlace 表示是否无固定生产经营场所。established 表示交易发生地申报义务成立；negated 表示本项不适用；undetermined 保持未定。补征为未申报时的救济措施，另见补充阶段，不并入本义务。" },
   fun noFixedPlace => noFixedPlace⟩

theorem noFixedPlaceDuty_established_iff (a : FactStatus) :
    noFixedPlaceDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 未申报时机构地/居住地补征是否触发（无场所纳税人，恒等映射）。 -/
@[legal_model] def supplementaryLevy : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29b
     methods := [.literal, .systematic]
     conclusion := "无固定生产经营场所纳税人未申报纳税的，由其机构所在地或居住地主管税务机关补征税款。"
     scopeNote := "输入 unfiled 表示是否未在交易发生地申报。established 表示补征触发；negated 表示已申报、不触发补征；undetermined 保持未定。补征是救济性权力，不编码为对纳税人的禁止。" },
   fun unfiled => unfiled⟩

theorem supplementaryLevy_established_iff (a : FactStatus) :
    supplementaryLevy.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem supplementaryLevy_negated_stays :
    supplementaryLevy.expected .negated = .negated := by decide

/-- 自然人不动产/自然资源/建筑服务所在地申报义务是否成立（恒等映射）。 -/
@[legal_model] def naturalPersonPlaceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29c
     methods := [.literal]
     conclusion := "自然人销售或租赁不动产、转让自然资源使用权、提供建筑服务，向相应所在地主管税务机关申报纳税。"
     scopeNote := "输入 enumeratedTransaction 表示是否落入本项明列的自然人交易类型。established 表示本项所在地申报义务成立；negated 表示不落入本项（不编码为禁止申报）；undetermined 保持未定。三种所在地按交易对象分列，不合并为单一地点谓词。" },
   fun enumeratedTransaction => enumeratedTransaction⟩

theorem naturalPersonPlaceDuty_established_iff (a : FactStatus) :
    naturalPersonPlaceDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 进口货物按海关规定地点申报义务是否成立（恒等映射）。 -/
@[legal_model] def importPlaceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29d
     methods := [.literal]
     conclusion := "进口货物的纳税人，应当按照海关规定的地点申报纳税。"
     scopeNote := "输入 isImport 表示是否进口货物。established 表示本项申报义务成立；negated 表示非进口货物、本项不适用；undetermined 保持未定。具体地点由海关规定，属外部事实，本模型不核定。" },
   fun isImport => isImport⟩

theorem importPlaceDuty_established_iff (a : FactStatus) :
    importPlaceDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

-- ==================== 第30条 计税期间与申报期限 ====================

/-- 第30条第一款：计税期间四种，具体期间由主管税务机关核定；不经常发生可按次纳税。 -/
@[legal_source] def srcArt30Authority : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "1"⟩
  quotation := "纳税人的具体计税期间，由主管税务机关根据纳税人应纳税额的大小分别核定。"

@[legal_source] def srcArt30PerOccasion : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "1"⟩
  quotation := "不经常发生应税交易的纳税人，可以按次纳税。"

@[legal_source] def srcArt30p2a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "2"⟩
  quotation := "纳税人以一个月或者一个季度为一个计税期间的，自期满之日起十五日内申报纳税；"

@[legal_source] def srcArt30p2b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "2"⟩
  quotation := "以十日或者十五日为一个计税期间的，自次月一日起十五日内申报纳税。"

@[legal_source] def srcArt30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "3"⟩
  quotation := "扣缴义务人解缴税款的计税期间和申报纳税期限，依照前两款规定执行。"

@[legal_source] def srcArt30p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 30, "4"⟩
  quotation := "纳税人进口货物，应当按照海关规定的期限申报并缴纳税款。"

/-- 具体计税期间是否经主管税务机关核定（裁量授权，恒等映射）。 -/
@[legal_model] def periodDetermination : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30Authority
     methods := [.literal]
     conclusion := "纳税人的具体计税期间，由主管税务机关根据应纳税额大小分别核定。"
     scopeNote := "输入 determined 表示是否经主管税务机关核定具体计税期间。established 表示已核定（核定为裁量授权，不臆断核定为何种期间）；negated 表示未核定；undetermined 保持未定。四种法定期间（十日、十五日、一个月、一个季度）为明列范围，不建有限枚举规避检查。" },
   fun determined => determined⟩

theorem periodDetermination_established_iff (a : FactStatus) :
    periodDetermination.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 不经常发生应税交易的纳税人按次纳税资格（裁量许可，恒等映射）。 -/
@[legal_model] def perOccasionPermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30PerOccasion
     methods := [.literal]
     conclusion := "不经常发生应税交易的纳税人，可以按次纳税。"
     scopeNote := "输入 infrequent 表示是否不经常发生应税交易。established 表示按次纳税资格成立（「可以」为裁量许可，非羁束义务，也不要求必须按次）；negated 表示不满足该项前提；undetermined 保持未定。" },
   fun infrequent => infrequent⟩

theorem perOccasionPermission_established_iff (a : FactStatus) :
    perOccasionPermission.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 月/季档次申报期限义务是否成立：期满之日起十五日内（起算锚点一，恒等映射）。 -/
@[legal_model] def monthlyQuarterlyFiling : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p2a
     methods := [.literal]
     conclusion := "以一个月或一个季度为计税期间的，自期满之日起十五日内申报纳税。"
     scopeNote := "输入 inScope 表示是否属月/季计税期间档次。established 表示该项申报期限义务成立；negated 表示不属该档次；undetermined 保持未定。「十五日」为外部期间参数，不臆算自然日/工作日与顺延。" },
   fun inScope => inScope⟩

theorem monthlyQuarterlyFiling_established_iff (a : FactStatus) :
    monthlyQuarterlyFiling.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 十日/十五日档次申报期限义务是否成立：自次月一日起十五日内（起算锚点二，恒等映射）。 -/
@[legal_model] def shortPeriodFiling : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p2b
     methods := [.literal]
     conclusion := "以十日或十五日为一个计税期间的，自次月一日起十五日内申报纳税。"
     scopeNote := "输入 inScope 表示是否属十日/十五日计税期间档次。established 表示该项申报期限义务成立；negated 表示不属该档次；undetermined 保持未定。起算日为次月一日，与月/季档次「期满之日」为不同锚点，分列建模不归并。" },
   fun inScope => inScope⟩

theorem shortPeriodFiling_established_iff (a : FactStatus) :
    shortPeriodFiling.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 扣缴义务人解缴税款期限是否适用（依照前两款，恒等映射）。 -/
@[legal_model] def withholdingFilingPeriod : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p3
     methods := [.literal, .systematic]
     conclusion := "扣缴义务人解缴税款的计税期间和申报纳税期限，依照前两款规定执行。"
     scopeNote := "输入 isWithholder 表示是否为扣缴义务人。established 表示前两款期限规则适用于扣缴解缴；negated 表示非扣缴义务人；undetermined 保持未定。本条为转致适用，不另设新期限。" },
   fun isWithholder => isWithholder⟩

theorem withholdingFilingPeriod_established_iff (a : FactStatus) :
    withholdingFilingPeriod.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 进口货物申报缴纳税款期限是否适用（按海关规定期限，恒等映射）。 -/
@[legal_model] def importFilingPeriod : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p4
     methods := [.literal]
     conclusion := "纳税人进口货物，应当按照海关规定的期限申报并缴纳税款。"
     scopeNote := "输入 isImport 表示是否进口货物。established 表示本项期限规则适用；negated 表示非进口货物；undetermined 保持未定。具体期限由海关规定，属外部事实。" },
   fun isImport => isImport⟩

theorem importFilingPeriod_established_iff (a : FactStatus) :
    importFilingPeriod.expected a = .established ↔ a = .established := by
  cases a <;> decide

-- ==================== 第31条 预缴 ====================

/-- 第31条第一款：十日/十五日档次期满之日起五日内预缴（羁束义务）。 -/
@[legal_source] def srcArt31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 31, "1"⟩
  quotation := "纳税人以十日或者十五日为一个计税期间的，应当自期满之日起五日内预缴税款。"

/-- 第31条第二款：法律、行政法规另有规定的从其规定（授权转致兜底）。 -/
@[legal_source] def srcArt31p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 31, "2"⟩
  quotation := "法律、行政法规对纳税人预缴税款另有规定的，从其规定。"

/-- 十日/十五日档次预缴义务是否成立（羁束义务「应当」，恒等映射）。 -/
@[legal_model] def shortPeriodPrepayment : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p1
     methods := [.literal]
     conclusion := "以十日或十五日为一个计税期间的，应当自期满之日起五日内预缴税款。"
     scopeNote := "输入 inScope 表示是否属十日/十五日档次。established 表示预缴义务成立（「应当」羁束义务，与第30条申报义务是两项独立义务）；negated 表示不属该档次；undetermined 保持未定。「五日」为外部期间参数，不臆算。" },
   fun inScope => inScope⟩

theorem shortPeriodPrepayment_established_iff (a : FactStatus) :
    shortPeriodPrepayment.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 预缴例外内容是否可由本法确定：第31条第二款为授权转致，本法文本不含具体例外，恒未定。 -/
@[legal_model] def prepaymentExceptionUndetermined : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p2
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规对预缴税款另有规定的，从其规定；本法文本不含具体例外内容。"
     scopeNote := "输入 query 为任意待核事实。本法该款仅作转致，具体例外由法律、行政法规规定，属范围外；对任何查询恒返回未定，不得编码为有例外或无例外，须外部核定。" },
   fun _ => .undetermined⟩

theorem prepaymentException_always_undetermined (a : FactStatus) :
    prepaymentExceptionUndetermined.expected a = .undetermined := by
  cases a <;> decide

-- ==================== 第32条 征收机关 ====================

/-- 第32条第一款：境内增值税由税务机关征收，进口货物增值税由海关代征。 -/
@[legal_source] def srcArt32TaxAuthority : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 32, "1"⟩
  quotation := "增值税由税务机关征收，"

@[legal_source] def srcArt32Customs : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 32, "1"⟩
  quotation := "进口货物的增值税由海关代征。"

@[legal_source] def srcArt32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 32, "2"⟩
  quotation := "海关应当将代征增值税和货物出口报关的信息提供给税务机关。"

@[legal_source] def srcArt32p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 32, "3"⟩
  quotation := "个人携带或者寄递进境物品增值税的计征办法由国务院制定，报全国人民代表大会常务委员会备案。"

/-- 境内增值税由税务机关征收是否成立（恒等映射）。 -/
@[legal_model] def taxAuthorityCollection : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt32TaxAuthority
     methods := [.literal]
     conclusion := "增值税由税务机关征收。"
     scopeNote := "输入 domesticTax 表示是否境内增值税（非进口货物）。established 表示税务机关征收成立；negated 表示不属该一般征收情形（进口货物由海关代征，另见 importCustomsCollection）；undetermined 保持未定。按货物来源相对性分列。" },
   fun domesticTax => domesticTax⟩

theorem taxAuthorityCollection_established_iff (a : FactStatus) :
    taxAuthorityCollection.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 进口货物增值税由海关代征是否成立（恒等映射，主体相对性分列）。 -/
@[legal_model] def importCustomsCollection : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt32Customs
     methods := [.literal]
     conclusion := "进口货物的增值税由海关代征。"
     scopeNote := "输入 isImport 表示是否进口货物。established 表示海关代征成立；negated 表示非进口货物、海关代征不适用（非禁止海关征收其他税）；undetermined 保持未定。与税务机关一般征收分列，不归并为单一征收主体谓词。" },
   fun isImport => isImport⟩

theorem importCustomsCollection_established_iff (a : FactStatus) :
    importCustomsCollection.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem importCustomsCollection_negated_stays :
    importCustomsCollection.expected .negated = .negated := by decide

/-- 海关向税务机关提供代征与报关信息义务是否成立（羁束义务，恒等映射）。 -/
@[legal_model] def customsInfoDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt32p2
     methods := [.literal]
     conclusion := "海关应当将代征增值税和货物出口报关的信息提供给税务机关。"
     scopeNote := "输入 hasCustomsInfo 表示海关是否掌握代征增值税与出口报关信息。established 表示提供义务成立（方向：海关→税务机关，义务主体相对性）；negated 表示无此类信息、义务不适用；undetermined 保持未定。" },
   fun hasCustomsInfo => hasCustomsInfo⟩

theorem customsInfoDuty_established_iff (a : FactStatus) :
    customsInfoDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 个人携带/寄递进境物品计征办法内容是否可由本法确定：授权转致，恒未定。 -/
@[legal_model] def personalGoodsMeasureUndetermined : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt32p3
     methods := [.literal, .systematic]
     conclusion := "个人携带或寄递进境物品增值税计征办法由国务院制定，报全国人大常委会备案；本法文本不含具体办法。"
     scopeNote := "输入 query 为任意待核事实。具体计征办法由国务院制定并备案，属范围外授权转致；对任何查询恒返回未定，不得臆造办法内容或编码为无办法。" },
   fun _ => .undetermined⟩

theorem personalGoodsMeasure_always_undetermined (a : FactStatus) :
    personalGoodsMeasureUndetermined.expected a = .undetermined := by
  cases a <;> decide

-- ==================== 第33条 出口退免税 ====================

/-- 第33条：适用零税率的出口货物/跨境服务无形资产，应申报办理退（免）税；办法由国务院制定。 -/
@[legal_source] def srcArt33Duty : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 33, "1"⟩
  quotation := "纳税人出口货物或者跨境销售服务、无形资产，适用零税率的，应当向主管税务机关申报办理退（免）税。"

@[legal_source] def srcArt33Measure : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 33, "1"⟩
  quotation := "出口退（免）税的具体办法，由国务院制定。"

/-- 出口退免税申报义务是否成立：以「适用零税率」为必要条件（fail-closed，恒等映射）。 -/
@[legal_model] def exportRefundDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt33Duty
     methods := [.literal, .systematic]
     conclusion := "纳税人出口货物或跨境销售服务、无形资产，适用零税率的，应当申报办理退（免）税。"
     scopeNote := "输入 zeroRateApplies 表示是否适用零税率。established 表示退免税申报义务成立（「应当」羁束义务）；negated 表示不适用零税率、本条义务不成立（必要条件 fail-closed，非禁止申报）；undetermined 保持未定。出口货物与跨境服务无形资产按对象分列，不合并为单一交易谓词。" },
   fun zeroRateApplies => zeroRateApplies⟩

theorem exportRefundDuty_established_iff (a : FactStatus) :
    exportRefundDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem exportRefundDuty_negated_blocks :
    exportRefundDuty.expected .negated = .negated := by decide

/-- 出口退免税具体办法内容是否可由本法确定：授权转致，恒未定。 -/
@[legal_model] def exportRefundMeasureUndetermined : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt33Measure
     methods := [.literal, .systematic]
     conclusion := "出口退（免）税的具体办法由国务院制定；本法文本不含具体退税率与流程。"
     scopeNote := "输入 query 为任意待核事实。具体退税率与流程由国务院制定，属范围外授权转致；对任何查询恒返回未定，不得臆造退税率或编码为无办法。" },
   fun _ => .undetermined⟩

theorem exportRefundMeasure_always_undetermined (a : FactStatus) :
    exportRefundMeasureUndetermined.expected a = .undetermined := by
  cases a <;> decide

-- ==================== 第34条 发票 ====================

/-- 第34条第一款：纳税人应当依法开具和使用增值税发票。 -/
@[legal_source] def srcArt34p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 34, "1"⟩
  quotation := "纳税人应当依法开具和使用增值税发票。"

/-- 第34条第二款：国家积极推广使用电子发票。 -/
@[legal_source] def srcArt34p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2026-01-01", 34, "2"⟩
  quotation := "国家积极推广使用电子发票。"

/-- 依法开具和使用发票义务是否成立（羁束义务，恒等映射）。 -/
@[legal_model] def invoiceDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt34p1
     methods := [.literal]
     conclusion := "纳税人应当依法开具和使用增值税发票。"
     scopeNote := "输入 isTaxpayer 表示是否为纳税人。established 表示开具和使用发票义务成立（「应当」羁束义务）；negated 表示非纳税人、本条义务不适用；undetermined 保持未定。具体开具规则由发票管理办法规定，属范围外。" },
   fun isTaxpayer => isTaxpayer⟩

theorem invoiceDuty_established_iff (a : FactStatus) :
    invoiceDuty.expected a = .established ↔ a = .established := by
  cases a <;> decide

/-- 国家推广电子发票是否为纳税人义务：倡导性政策，不编码为义务（恒等映射于政策事实）。 -/
@[legal_model] def electronicInvoicePromotion : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt34p2
     methods := [.literal]
     conclusion := "国家积极推广使用电子发票。"
     scopeNote := "输入 promotionPolicy 表示是否存在推广电子发票的政策事实。established 表示存在该倡导性政策事实，但不产生纳税人使用电子发票的羁束义务（倡导≠义务）；negated 表示不存在该政策事实；undetermined 保持未定。与第34条第一款开具义务分列。" },
   fun promotionPolicy => promotionPolicy⟩

theorem electronicInvoicePromotion_established_iff (a : FactStatus) :
    electronicInvoicePromotion.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem electronicInvoicePromotion_negated_stays :
    electronicInvoicePromotion.expected .negated = .negated := by decide

end CnLaw.Semantics.Economic.ValueAddedTax.CollectionAdministration
