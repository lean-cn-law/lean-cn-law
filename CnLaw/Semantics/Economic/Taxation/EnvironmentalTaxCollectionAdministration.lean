import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国环境保护税法 — 征收管理（第14、15、16、17、21条）

2016-12-25 第十二届全国人大常委会第二十五次会议通过（主席令第六十一号）；
2018-01-01 施行。2025-10-28 第十四届全国人大常委会第十八次会议《关于修改
〈中华人民共和国环境保护税法〉的决定》（主席令第六十二号）修正，自公布之日起施行，
现行版本全法 29 条。

本专题为第四章「征收管理」第14、15、16、17条及第21条，共五条。官方全文经
国家税务总局政策法规库（fgk.chinatax.gov.cn/c5193032）、国家税务总局税费服务平台
（12366.chinatax.gov.cn）、生态环境部（mee.gov.cn）三处逐字双向核对；逐字原文核对
仓库固定镜像 CnLawNational.N.Economic.S049（Layer-1 骨架 29 条 + Layer-2 霍菲尔德
规范层 43 款，施行日 2025-10-28，锚点 lexifina/china-law@8cfb75cfc5），三源与镜像一致。

版本陷阱提示：2025-10-28 修正决定新增第27条（授权国务院对挥发性有机物开展征收
环境保护税试点），并将原第27条「不再征收排污费」顺延为第28条、原第28条施行日期
顺延为第29条；本次修正未触及第14、15、16、17、21条，本专题五条自 2018 制定以来
条号无位移。第2、4、5、12、20、26条已有独立专题（非直接排放、超标缴税、达标暂免、
免税减征、数据比对、责任转致），本专题不重证；第3、6、8、9、13、18、19条由在审
专题另核，本专题不触及。

本专题只核五条：第14条征收管理与监测管理主体分工、地方政府协作义务；
第15条涉税信息共享平台与双向定期交送义务；第16条纳税义务发生时间锚定；
第17条申报缴纳地点与羁束义务；第21条依第10条第4项核定计算排放量时的两机关会同核定。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第14条第1款「由税务机关……征收管理」与第2款「生态环境主管部门……负责对污染物
   的监测管理」是征收主体与监测主体两项分列职责，术语相对性：征收管辖 ≠ 监测职责，
   两模型各自以外部核定的主体身份状态为输入，恒等映射表达管辖/职责归属，不合并为
   单一全局谓词，也不静默把监测职责编码为征收义务。
2. 第14条第3款「应当建立……分工协作工作机制」为羁束义务（应当），恒等映射表达义务
   成立状态；不编码为裁量授权；义务是否实际履行由外部核定，范围外保持未定。
3. 第15条第1款「生态环境主管部门和税务机关应当建立涉税信息共享平台和工作配合机制」
   是两主体共同羁束义务，两项合取（negated 主导，fail-closed）；任一主体未履职则不
   成立，不静默以单方履职推定共同机制成立。
4. 第15条第2款生态环境主管部门向税务机关交送环境信息、第3款税务机关向生态环境
   主管部门交送涉税信息，是方向相反的两项对偶义务，术语相对性：交送主体与接收主体
   在两款中互换，分列建模，不合并为单一「信息共享」布尔量。
5. 第16条「纳税义务发生时间为纳税人排放应税污染物的当日」为时点锚定规则：输入为
   外部核定的「排放应税污染物」事实状态，恒等映射表达「排放当日即义务发生日」的
   锚定；具体日期数值由外部核定，模型不臆断；未排放（范围外）保持未定，不编码为
   禁止或义务否定。
6. 第17条「应当向应税污染物排放地的税务机关申报缴纳」为羁束义务，以「排放地已核定」
   与「申报缴纳义务成立」两项合取为要件（fail-closed）；地点未核定则不成立，不静默
   允许向任意税务机关申报；「排放地」依实施条例第17条为排放口所在地/固废产生地/
   噪声产生地，属外部核定事实。
7. 第21条「依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态
   环境主管部门核定……」以「触发条件（依第10条第4项核定计算排放量）」与「两机关
   会同」两项合取为要件（fail-closed）；触发条件不成立（非依第10条第4项核定）则
   本条核定规则不适用，保持未定而非禁止。术语相对性：第10条第4项「核定计算排放量」
   为排放量计算方法（抽样测算），第21条「核定」为由两机关核定种类/数量/应纳税额，
   同一专题内两个环节分列，不共享全局谓词。

三值语义一律复用 Organization.FactStatus 强克莱尼：negated 主导 and、established
主导 or、not 保持 undetermined；范围外返回未定（undetermined），不得编码为禁止或
义务否定。所有主体身份、排放事实、排放地、履职状态、触发条件均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCollectionAdministration
open CnLaw CnLaw.Organization

-- ============ 第14条 征收管理、监测管理与地方协作 ============

@[legal_source] def srcArt14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 14, "1"⟩
  quotation := "环境保护税由税务机关依照《中华人民共和国税收征收管理法》和本法的有关规定征收管理。"

@[legal_source] def srcArt14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 14, "2"⟩
  quotation := "生态环境主管部门依照本法和有关环境保护法律法规的规定负责对污染物的监测管理。"

@[legal_source] def srcArt14p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 14, "3"⟩
  quotation := "县级以上地方人民政府应当建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制，加强环境保护税征收管理，保障税款及时足额入库。"

/-- 第14条第1款：环境保护税由税务机关征收管理（征收管辖归属）。输入为外部核定的『主体是否为税务机关』状态。 -/
@[legal_model] def taxCollectionByAuthority : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p1
     methods := [.literal]
     conclusion := "环境保护税由税务机关依照《税收征收管理法》和本法的有关规定征收管理。"
     scopeNote := "征收管辖归属：输入 established 表示主体为税务机关→征收管辖成立；negated 表示非税务机关→征收管辖不成立；undetermined 保持未定。术语相对性：征收管辖与第2款监测职责分列，不合并。"
     externalFacts := ["待判定主体是否为税务机关"] },
   fun isTaxAuthority => isTaxAuthority⟩

theorem taxCollectionByAuthority_identity (a : FactStatus) :
    taxCollectionByAuthority.expected a = a := by rfl

theorem taxCollectionByAuthority_established :
    taxCollectionByAuthority.expected .established = .established := by decide

theorem taxCollectionByAuthority_undetermined :
    taxCollectionByAuthority.expected .undetermined = .undetermined := by decide

/-- 第14条第2款：生态环境主管部门负责对污染物的监测管理（监测职责归属）。 -/
@[legal_model] def pollutantMonitoringByAuthority : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p2
     methods := [.literal]
     conclusion := "生态环境主管部门依照本法和有关环境保护法律法规的规定负责对污染物的监测管理。"
     scopeNote := "监测职责归属：输入 established 表示主体为生态环境主管部门→监测职责成立；negated→不成立；undetermined 保持未定。与第1款征收管辖分列：监测职责 ≠ 征收义务，不静默互相推导。"
     externalFacts := ["待判定主体是否为生态环境主管部门"] },
   fun isEcoAuthority => isEcoAuthority⟩

theorem pollutantMonitoringByAuthority_identity (a : FactStatus) :
    pollutantMonitoringByAuthority.expected a = a := by rfl

theorem pollutantMonitoringByAuthority_established :
    pollutantMonitoringByAuthority.expected .established = .established := by decide

theorem pollutantMonitoringByAuthority_undetermined :
    pollutantMonitoringByAuthority.expected .undetermined = .undetermined := by decide

/-- 第14条第3款：县级以上地方人民政府应当建立分工协作工作机制（羁束义务）。 -/
@[legal_model] def localCoordinationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p3
     methods := [.literal]
     conclusion := "县级以上地方人民政府应当建立税务机关、生态环境主管部门和其他相关单位分工协作工作机制，加强环境保护税征收管理，保障税款及时足额入库。"
     scopeNote := "『应当』为羁束义务，非裁量授权。输入为该协作义务成立状态，恒等映射表达义务归属；义务是否实际履行由外部核定，范围外保持未定。"
     externalFacts := ["县级以上地方政府建立分工协作工作机制的义务是否成立"] },
   fun duty => duty⟩

theorem localCoordinationDuty_identity (a : FactStatus) :
    localCoordinationDuty.expected a = a := by rfl

theorem localCoordinationDuty_established :
    localCoordinationDuty.expected .established = .established := by decide

theorem localCoordinationDuty_undetermined :
    localCoordinationDuty.expected .undetermined = .undetermined := by decide

-- ============ 第15条 涉税信息共享与双向交送 ============

@[legal_source] def srcArt15p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 15, "1"⟩
  quotation := "生态环境主管部门和税务机关应当建立涉税信息共享平台和工作配合机制。"

@[legal_source] def srcArt15p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 15, "2"⟩
  quotation := "生态环境主管部门应当将排污单位的排污许可、污染物排放数据、环境违法和受行政处罚情况等环境保护相关信息，定期交送税务机关。"

@[legal_source] def srcArt15p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 15, "3"⟩
  quotation := "税务机关应当将纳税人的纳税申报、税款入库、减免税额、欠缴税款以及风险疑点等环境保护税涉税信息，定期交送生态环境主管部门。"

/-- 第15条第1款：两主体应当建立涉税信息共享平台和工作配合机制（共同羁束义务，合取）。 -/
@[legal_model] def sharedPlatformDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15p1
     methods := [.literal]
     conclusion := "生态环境主管部门和税务机关应当建立涉税信息共享平台和工作配合机制。"
     scopeNote := "两主体共同羁束义务：输入一为生态环境主管部门履职状态，输入二为税务机关履职状态；两项合取，negated 主导；任一主体未履职则共同机制不成立（fail-closed），不静默以单方履职推定共同机制。"
     externalFacts := ["生态环境主管部门是否履职", "税务机关是否履职"] },
   fun ecoRole taxRole => ecoRole.and taxRole⟩

theorem sharedPlatformDuty_established_iff (a b : FactStatus) :
    sharedPlatformDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem sharedPlatformDuty_fail_closed (a b : FactStatus) :
    sharedPlatformDuty.expected .negated b = .negated ∧
      sharedPlatformDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem sharedPlatformDuty_one_undetermined :
    sharedPlatformDuty.expected .established .undetermined = .undetermined := by decide

/-- 第15条第2款：生态环境主管部门应当将环境信息定期交送税务机关（方向：生态环境→税务）。 -/
@[legal_model] def ecologyToTaxInfoDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt15p2
     methods := [.literal]
     conclusion := "生态环境主管部门应当将排污单位的环境保护相关信息定期交送税务机关。"
     scopeNote := "交送义务（应当，羁束）：输入为该交送义务成立状态，恒等映射。术语相对性：本款交送主体为生态环境主管部门、接收方为税务机关，与第3款方向相反，两模型分列不合并。『定期』具体期间由配套规范与外部核定。"
     externalFacts := ["生态环境主管部门向税务机关交送环境信息的义务是否成立"] },
   fun duty => duty⟩

theorem ecologyToTaxInfoDuty_identity (a : FactStatus) :
    ecologyToTaxInfoDuty.expected a = a := by rfl

theorem ecologyToTaxInfoDuty_established :
    ecologyToTaxInfoDuty.expected .established = .established := by decide

theorem ecologyToTaxInfoDuty_undetermined :
    ecologyToTaxInfoDuty.expected .undetermined = .undetermined := by decide

/-- 第15条第3款：税务机关应当将涉税信息定期交送生态环境主管部门（方向：税务→生态环境）。 -/
@[legal_model] def taxToEcologyInfoDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt15p3
     methods := [.literal]
     conclusion := "税务机关应当将纳税人的环境保护税涉税信息定期交送生态环境主管部门。"
     scopeNote := "交送义务（应当，羁束）：输入为该交送义务成立状态，恒等映射。术语相对性：本款交送主体为税务机关、接收方为生态环境主管部门，与第2款方向相反；两款同为信息共享但主体互换，不合并为单一布尔量。"
     externalFacts := ["税务机关向生态环境主管部门交送涉税信息的义务是否成立"] },
   fun duty => duty⟩

theorem taxToEcologyInfoDuty_identity (a : FactStatus) :
    taxToEcologyInfoDuty.expected a = a := by rfl

theorem taxToEcologyInfoDuty_established :
    taxToEcologyInfoDuty.expected .established = .established := by decide

theorem taxToEcologyInfoDuty_undetermined :
    taxToEcologyInfoDuty.expected .undetermined = .undetermined := by decide

-- ============ 第16条 纳税义务发生时间 ============

@[legal_source] def srcArt16 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 16, "1"⟩
  quotation := "纳税义务发生时间为纳税人排放应税污染物的当日。"

/-- 第16条：纳税义务发生时间为排放应税污染物的当日（时点锚定）。 -/
@[legal_model] def taxObligationTiming : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt16
     methods := [.literal]
     conclusion := "纳税义务发生时间为纳税人排放应税污染物的当日。"
     scopeNote := "时点锚定规则：输入为外部核定的『排放应税污染物』事实状态，恒等映射表达『排放当日即义务发生日』的锚定。具体日期数值由外部核定，模型不臆断；未排放（范围外）保持未定，不编码为禁止或义务否定。"
     externalFacts := ["是否发生排放应税污染物的事实及其日期"] },
   fun dischargeFact => dischargeFact⟩

theorem taxObligationTiming_identity (a : FactStatus) :
    taxObligationTiming.expected a = a := by rfl

theorem taxObligationTiming_established :
    taxObligationTiming.expected .established = .established := by decide

theorem taxObligationTiming_undetermined :
    taxObligationTiming.expected .undetermined = .undetermined := by decide

-- ============ 第17条 申报缴纳地点与义务 ============

@[legal_source] def srcArt17 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 17, "1"⟩
  quotation := "纳税人应当向应税污染物排放地的税务机关申报缴纳环境保护税。"

/-- 第17条：应当向应税污染物排放地的税务机关申报缴纳（排放地已核定 ∧ 义务成立）。 -/
@[legal_model] def filingAndPaymentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt17
     methods := [.literal]
     conclusion := "纳税人应当向应税污染物排放地的税务机关申报缴纳环境保护税。"
     scopeNote := "羁束义务（应当）＋地点限定：输入一为『排放地已核定』，输入二为『申报缴纳义务成立』；两项合取，negated 主导；地点未核定则不成立（fail-closed），不静默允许向任意税务机关申报。『排放地』依实施条例第17条为排放口所在地/固废产生地/噪声产生地，属外部核定。"
     assumptions := ["排放地是否已核定由外部判定；本模型不计算具体地点"]
     externalFacts := ["应税污染物排放地是否已核定", "申报缴纳义务是否成立"] },
   fun locationKnown dutyEstablished => locationKnown.and dutyEstablished⟩

theorem filingAndPaymentDuty_established_iff (a b : FactStatus) :
    filingAndPaymentDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem filingAndPaymentDuty_fail_closed (a b : FactStatus) :
    filingAndPaymentDuty.expected .negated b = .negated ∧
      filingAndPaymentDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem filingAndPaymentDuty_location_unknown :
    filingAndPaymentDuty.expected .undetermined .established = .undetermined := by decide

-- ============ 第21条 两机关会同核定 ============

@[legal_source] def srcArt21 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_049", "2025-10-28", 21, "1"⟩
  quotation := "依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额。"

/-- 第21条：依第10条第4项核定计算排放量时，由税务机关会同生态环境主管部门核定（合取）。 -/
@[legal_model] def jointAssessment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt21
     methods := [.literal, .systematic]
     conclusion := "依照本法第十条第四项的规定核定计算污染物排放量的，由税务机关会同生态环境主管部门核定污染物排放种类、数量和应纳税额。"
     scopeNote := "核定规则：输入一为触发条件『依第10条第4项核定计算排放量』，输入二为『税务机关会同生态环境主管部门』；两项合取，negated 主导（fail-closed）。触发条件不成立（非依第10条第4项核定）则本条规则不适用，保持未定而非禁止。术语相对性：第10条第4项『核定计算排放量』为排放量计算方法（抽样测算），本条『核定』为两机关核定种类/数量/应纳税额，同专题两环节分列。"
     externalFacts := ["是否依第10条第4项核定计算污染物排放量", "税务机关与生态环境主管部门是否会同"] },
   fun trigger joint => trigger.and joint⟩

theorem jointAssessment_established_iff (a b : FactStatus) :
    jointAssessment.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem jointAssessment_fail_closed (a b : FactStatus) :
    jointAssessment.expected .negated b = .negated ∧
      jointAssessment.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem jointAssessment_trigger_not_met :
    jointAssessment.expected .negated .established = .negated := by decide

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCollectionAdministration
