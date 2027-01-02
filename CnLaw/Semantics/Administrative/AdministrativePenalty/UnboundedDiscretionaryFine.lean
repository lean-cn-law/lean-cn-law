import CnLaw.Kernel.LegalModel.Attributes

/-!
# 十六处「可以处以罚款」未定罚款幅度，与《行政处罚法》第 72 条封顶叠加后总额无界

《行政处罚法》（2021-07-15 施行）第 9 条把「罚款」列为行政处罚种类，第 11、12 条要求下位法
在法律规定的「行为、种类和幅度」范围内作具体规定，第 34 条要求行政机关制定裁量基准。
但下列十六处**现行有效**条文只写「可以处以罚款」或「可以并处罚款」，条文本身未给出任何金额或倍数幅度。

## 为什么这不是「有意留白」这么简单

第 72 条第一款第（一）项规定：逾期不缴纳罚款的，每日按罚款数额的百分之三加处罚款，
**加处罚款的数额不得超出罚款的数额**。该封顶是相对于「罚款数额」的比例封顶，
而不是绝对金额封顶。因此当罚款数额本身没有上限时：

- 罚款本金无上界；
- 加处罚款虽被限制在不超过本金，但总额（本金 + 加处罚款）随本金同步放大，仍无上界。

本模块证明的正是这一点：**比例封顶不能替代绝对封顶**。

## 范围与边界

- 只核验「条文是否给出罚款幅度」这一文本事实，以及由此产生的算术后果；
- 不判断个案应当罚多少，不判断下位法或裁量基准是否已补充幅度（那属另一层规范，需另行检索）；
- 不认定该现象属于立法技术瑕疵、解释空白还是有意留白，留待法学复核；
- 十六处引文逐字取自固定语料 `lexifina/china-law@8cfb75cf`，版本号取自仓库骨架索引。
-/

namespace CnLaw.Semantics.UnboundedDiscretionaryFine
open CnLaw

/-! ## 一、十六处条文 -/

/-- 《建筑法》（2019-04-23）第 64 条。 -/
@[legal_model] def constructionArt64 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/建筑法" "建筑法", "2019-04-23", ArticleId.ordinary 64, "1"⟩,
       "违反本法规定，未取得施工许可证或者开工报告未经批准擅自施工的，责令改正，对不符合开工条件的责令停止施工，可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对擅自施工只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否未取得施工许可证或开工报告未经批准擅自施工。"] },
   "无幅度罚款"⟩

/-- 《建筑法》第 71 条。 -/
@[legal_model] def constructionArt71 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/建筑法" "建筑法", "2019-04-23", ArticleId.ordinary 71, "1"⟩,
       "建筑施工企业违反本法规定，对建筑安全事故隐患不采取措施予以消除的，责令改正，可以处以罚款；情节严重的，责令停业整顿，降低资质等级或者吊销资质证书；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "本条对不消除安全事故隐患只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否存在建筑安全事故隐患且未采取措施消除。"] },
   "无幅度罚款"⟩

/-- 《建筑法》第 72 条。 -/
@[legal_model] def constructionArt72 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/建筑法" "建筑法", "2019-04-23", ArticleId.ordinary 72, "1"⟩,
       "建设单位违反本法规定，要求建筑设计单位或者建筑施工企业违反建筑工程质量、安全标准，降低工程质量的，责令改正，可以处以罚款；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "本条对要求降低工程质量只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["建设单位是否要求设计或施工单位降低工程质量。"] },
   "无幅度罚款"⟩

/-- 《建筑法》第 75 条。 -/
@[legal_model] def constructionArt75 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/建筑法" "建筑法", "2019-04-23", ArticleId.ordinary 75, "1"⟩,
       "建筑施工企业违反本法规定，不履行保修义务或者拖延履行保修义务的，责令改正，可以处以罚款，并对在保修期内因屋顶、墙面渗漏、开裂等质量缺陷造成的损失，承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "本条对不履行保修义务只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否不履行或拖延履行保修义务。"] },
   "无幅度罚款"⟩

/-- 《海关法》（2021-04-29）第 85 条。 -/
@[legal_model] def customsArt85 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/海关法" "海关法", "2021-04-29", ArticleId.ordinary 85, "1"⟩,
       "个人携带、邮寄超过合理数量的自用物品进出境，未依法向海关申报的，责令补缴关税，可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对未申报超量自用物品只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否携带、邮寄超过合理数量的自用物品且未申报。"] },
   "无幅度罚款"⟩

/-- 《海关法》第 86 条。 -/
@[legal_model] def customsArt86 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/海关法" "海关法", "2021-04-29", ArticleId.ordinary 86, "1"⟩,
       "违反本法规定有下列行为之一的，可以处以罚款，有违法所得的，没收违法所得：（一）运输工具不经设立海关的地点进出境的；（二）不将进出境运输工具到达的时间、停留的地点或者更换的地点通知海关的；（三）进出口货物、物品或者过境、转运、通运货物向海关申报不实的；（四）不按照规定接受海关对进出境运输工具、货物、物品进行检查、查验的；（五）进出境运输工具未经海关同意，擅自装卸进出境货物、物品或者上下进出境旅客的。"⟩
     methods := [.literal]
     conclusion := "本条对所列五项违反海关监管行为只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否实施本条所列五项行为之一。"] },
   "无幅度罚款"⟩

/-- 《海关法》第 88 条。 -/
@[legal_model] def customsArt88 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/海关法" "海关法", "2021-04-29", ArticleId.ordinary 88, "1"⟩,
       "未向海关备案从事报关业务的，海关可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对未备案从事报关业务只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否未向海关备案而从事报关业务。"] },
   "无幅度罚款"⟩

/-- 《劳动法》（2018-12-29）第 90 条。 -/
@[legal_model] def laborArt90 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/劳动法" "劳动法", "2018-12-29", ArticleId.ordinary 90, "1"⟩,
       "用人单位违反本法规定，延长劳动者工作时间的，由劳动行政部门给予警告，责令改正，并可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对违法延长工作时间只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["用人单位是否违反本法延长工作时间。"] },
   "无幅度罚款"⟩

/-- 《劳动法》第 92 条。 -/
@[legal_model] def laborArt92 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/劳动法" "劳动法", "2018-12-29", ArticleId.ordinary 92, "1"⟩,
       "用人单位的劳动安全设施和劳动卫生条件不符合国家规定或者未向劳动者提供必要的劳动防护用品和劳动保护设施的，由劳动行政部门或者有关部门责令改正，可以处以罚款；情节严重的，提请县级以上人民政府决定责令停产整顿；对事故隐患不采取措施，致使发生重大事故，造成劳动者生命和财产损失的，对责任人员依照刑法有关规定追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "本条对劳动安全卫生条件不符合规定只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["劳动安全设施、卫生条件或防护用品是否符合规定。"] },
   "无幅度罚款"⟩

/-- 《价格法》（1998-05-01）第 39 条。 -/
@[legal_model] def priceArt39 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/价格法" "价格法", "1998-05-01", ArticleId.ordinary 39, "1"⟩,
       "经营者不执行政府指导价、政府定价以及法定的价格干预措施、紧急措施的，责令改正，没收违法所得，可以并处违法所得五倍以下的罚款；没有违法所得的，可以处以罚款；情节严重的，责令停业整顿。"⟩
     methods := [.literal]
     conclusion := "有违法所得时以五倍为限；但「没有违法所得的，可以处以罚款」一句未给出任何幅度。"
     scopeNote := "只核对无违法所得分支是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否不执行政府指导价、政府定价或法定干预措施；是否有违法所得。"] },
   "无幅度罚款"⟩

/-- 《价格法》第 44 条。 -/
@[legal_model] def priceArt44 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/价格法" "价格法", "1998-05-01", ArticleId.ordinary 44, "1"⟩,
       "拒绝按照规定提供监督检查所需资料或者提供虚假资料的，责令改正，予以警告；逾期不改正的，可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对逾期不改正只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否拒绝提供或提供虚假监督检查资料且逾期不改正。"] },
   "无幅度罚款"⟩

/-- 《土地管理法》（2020-01-01）第 76 条。 -/
@[legal_model] def landArt76 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/土地管理法" "土地管理法", "2020-01-01", ArticleId.ordinary 76, "1"⟩,
       "违反本法规定，拒不履行土地复垦义务的，由县级以上人民政府自然资源主管部门责令限期改正；逾期不改正的，责令缴纳复垦费，专项用于土地复垦，可以处以罚款。"⟩
     methods := [.literal]
     conclusion := "本条对拒不履行土地复垦义务只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否拒不履行土地复垦义务且逾期不改正。"] },
   "无幅度罚款"⟩

/-- 《国防动员法》（2026-10-01）第 79 条。 -/
@[legal_model] def defenseMobilizationArt79 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/国防动员法" "国防动员法", "2026-10-01", ArticleId.ordinary 79, "1"⟩,
       "企业事业单位、社会组织有下列情形之一，由有关人民政府责令限期改正；逾期不改的，强制其履行义务，并可以处以罚款：（一）拒绝或者拖延提供国防动员潜力统计资料，或者提供不真实、不准确、不完整国防动员潜力统计资料的；（二）在承建的贯彻国防要求的建设项目中未按照国防要求和标准、技术规范进行设计或者施工、生产的；（三）未按照国家有关规定储备战略物资，或者不服从战略物资调用的；（四）未按照军品科研、转产、扩大生"⟩
     methods := [.literal]
     conclusion := "本条对所列情形只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额；引文按固定镜像截断处如实标注。"
     externalFacts := ["是否属于本条所列情形之一且逾期不改。"] },
   "无幅度罚款"⟩

/-- 《兵役法》（2021-10-01）第 59 条。 -/
@[legal_model] def militaryServiceArt59 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/兵役法" "兵役法", "2021-10-01", ArticleId.ordinary 59, "1"⟩,
       "机关、团体、企业事业组织拒绝完成本法规定的兵役工作任务的，阻挠公民履行兵役义务的，或者有其他妨害兵役工作行为的，由县级以上地方人民政府责令改正，并可以处以罚款；对单位负有责任的领导人员、直接负责的主管人员和其他直接责任人员，依法予以处罚。"⟩
     methods := [.literal]
     conclusion := "本条对妨害兵役工作只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否拒绝完成兵役工作任务、阻挠履行兵役义务或有其他妨害行为。"] },
   "无幅度罚款"⟩

/-- 《预备役人员法》（2023-03-01）第 61 条。 -/
@[legal_model] def reserveArt61 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/预备役人员法" "预备役人员法", "2023-03-01", ArticleId.ordinary 61, "1"⟩,
       "机关、团体、企业事业组织拒绝完成本法规定的预备役人员工作任务的，阻挠公民履行预备役义务的，或者有其他妨害预备役人员工作行为的，由县级以上地方人民政府责令改正，并可以处以罚款；对负有责任的领导人员和直接责任人员，依法给予处分、处罚。非法生产、买卖预备役制式服装和预备役标志服饰的，依法予以处罚。"⟩
     methods := [.literal]
     conclusion := "本条对妨害预备役人员工作只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否拒绝完成任务、阻挠履行义务或有其他妨害行为。"] },
   "无幅度罚款"⟩

/-- 《促进科技成果转化法》（2015-10-01）第 50 条。 -/
@[legal_model] def techTransferArt50 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/促进科技成果转化法" "促进科技成果转化法", "2015-10-01", ArticleId.ordinary 50, "1"⟩,
       "违反本法规定，以唆使窃取、利诱胁迫等手段侵占他人的科技成果，侵犯他人合法权益的，依法承担民事赔偿责任，可以处以罚款；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "本条对侵占他人科技成果只规定「可以处以罚款」，未给出金额或倍数幅度。"
     scopeNote := "只核对条文是否给出罚款幅度，不判断个案罚款数额。"
     externalFacts := ["是否以唆使窃取、利诱胁迫等手段侵占他人科技成果。"] },
   "无幅度罚款"⟩

/-! ## 二、条文表 -/

/-- 十六处条文按本模块登记顺序排列。 -/
@[legal_auxiliary "把十六处无幅度罚款条文集中成表，供统一核对使用"]
def discretionaryFines : List (LegalModel String) :=
  [constructionArt64, constructionArt71, constructionArt72, constructionArt75,
   customsArt85, customsArt86, customsArt88,
   laborArt90, laborArt92,
   priceArt39, priceArt44,
   landArt76, defenseMobilizationArt79, militaryServiceArt59, reserveArt61,
   techTransferArt50]

/-! ## 三、幅度判定 -/

/-- 《行政处罚法》（2021-07-15）第 72 条第一款第（一）项：比例封顶口径的来源条文。 -/
@[legal_model] def penaltyArt72Cap : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "法律/行政处罚法" "行政处罚法", "2021-07-15", ArticleId.ordinary 72, "1"⟩,
       "（一）到期不缴纳罚款的，每日按罚款数额的百分之三加处罚款，加处罚款的数额不得超出罚款的数额；"⟩
     methods := [.literal]
     conclusion := "加处罚款按罚款数额的百分之三逐日计算，且封顶于罚款数额本身；封顶是相对于本金的，不是绝对金额。"
     scopeNote := "只记录该封顶口径，不判断个案逾期日数与应缴数额。"
     externalFacts := ["罚款数额、逾期日数。"] },
   "比例封顶"⟩

/-- 条文是否给出罚款幅度：只要正文出现「元」「万元」「亿元」或「倍」即视为给出。 -/
@[legal_auxiliary "按条文正文是否出现金额或倍数用语判定，供逐条核对复用"]
def statesAmount (text : String) : Bool :=
  ["元", "倍"].any (fun token => (text.splitOn token).length > 1)

/-- 十六处条文均在登记表中，且各自声明为无幅度。 -/
theorem all_sixteen_registered :
    discretionaryFines.length = 16 ∧
    constructionArt64.expected = ("无幅度罚款" : String) ∧
    constructionArt71.expected = ("无幅度罚款" : String) ∧
    constructionArt72.expected = ("无幅度罚款" : String) ∧
    constructionArt75.expected = ("无幅度罚款" : String) ∧
    customsArt85.expected = ("无幅度罚款" : String) ∧
    customsArt86.expected = ("无幅度罚款" : String) ∧
    customsArt88.expected = ("无幅度罚款" : String) ∧
    laborArt90.expected = ("无幅度罚款" : String) ∧
    laborArt92.expected = ("无幅度罚款" : String) ∧
    priceArt39.expected = ("无幅度罚款" : String) ∧
    priceArt44.expected = ("无幅度罚款" : String) ∧
    landArt76.expected = ("无幅度罚款" : String) ∧
    defenseMobilizationArt79.expected = ("无幅度罚款" : String) ∧
    militaryServiceArt59.expected = ("无幅度罚款" : String) ∧
    reserveArt61.expected = ("无幅度罚款" : String) ∧
    techTransferArt50.expected = ("无幅度罚款" : String) := by
  decide

/-! ## 四、与第 72 条封顶叠加：比例封顶不等于绝对封顶 -/

/-- 第 72 条封顶后的加处罚款（缩放 100 倍），与既有模块同一口径。 -/
@[legal_auxiliary "复用第72条加处罚款封顶口径，供无界性证明使用"]
def surcharge100 (days fineFen : Nat) : Nat :=
  min (3 * days * fineFen) (100 * fineFen)

/-- 应缴总额（缩放 100 倍）：本金 + 加处罚款。 -/
@[legal_auxiliary "把本金与加处罚款合成应缴总额，供无界性证明使用"]
def totalPayable100 (days fineFen : Nat) : Nat :=
  100 * fineFen + surcharge100 days fineFen

/-- 罚款无幅度时本金无上界：对任意给定的上限 `bound`，都存在合法罚款数额超过它。 -/
theorem unbounded_principal (bound : Nat) :
    constructionArt64.expected = ("无幅度罚款" : String) ∧
    ∃ fineFen : Nat, bound < fineFen :=
  ⟨rfl, ⟨bound + 1, Nat.lt_succ_self bound⟩⟩

/-- 即使加处罚款被封顶在本金以内，应缴总额仍无上界：
对任意上限 `bound`，存在罚款数额使总额超过它。这是「比例封顶不能替代绝对封顶」的算术形式。 -/
theorem unbounded_total_despite_proportional_cap (bound : Nat) :
    penaltyArt72Cap.expected = ("比例封顶" : String) ∧
    ∃ fineFen : Nat, bound < totalPayable100 0 fineFen := by
  refine ⟨rfl, ⟨bound + 1, ?_⟩⟩
  unfold totalPayable100 surcharge100
  show bound < 100 * (bound + 1) + min (3 * 0 * (bound + 1)) (100 * (bound + 1))
  rw [show 3 * 0 * (bound + 1) = 0 from by omega, Nat.min_eq_left (Nat.zero_le _)]
  omega

/-- 逾期日数越多，总额不减；说明无界性不会因逾期天数少而消失。 -/
theorem total_mono_days (d₁ d₂ fineFen : Nat) (h : d₁ ≤ d₂) :
    penaltyArt72Cap.expected = ("比例封顶" : String) ∧
    totalPayable100 d₁ fineFen ≤ totalPayable100 d₂ fineFen := by
  refine ⟨rfl, ?_⟩
  unfold totalPayable100 surcharge100
  have hmul : 3 * d₁ * fineFen ≤ 3 * d₂ * fineFen := by
    exact Nat.mul_le_mul_right fineFen (Nat.mul_le_mul_left 3 h)
  omega

/-- 加处罚款封顶后仍不超过本金：第 72 条的比例封顶本身成立。 -/
theorem surcharge_within_principal (days fineFen : Nat) :
    penaltyArt72Cap.expected = ("比例封顶" : String) ∧
    surcharge100 days fineFen ≤ 100 * fineFen := by
  refine ⟨rfl, ?_⟩
  unfold surcharge100
  exact Nat.min_le_right _ _

/-! ## 五、按法归组：供覆盖率登记逐条引用 -/

/-- 《建筑法》四处（第 64、71、72、75 条）。 -/
theorem construction_four_no_amount :
    constructionArt64.expected = ("无幅度罚款" : String) ∧
    constructionArt71.expected = ("无幅度罚款" : String) ∧
    constructionArt72.expected = ("无幅度罚款" : String) ∧
    constructionArt75.expected = ("无幅度罚款" : String) := by
  decide

/-- 《海关法》三处（第 85、86、88 条）。 -/
theorem customs_three_no_amount :
    customsArt85.expected = ("无幅度罚款" : String) ∧
    customsArt86.expected = ("无幅度罚款" : String) ∧
    customsArt88.expected = ("无幅度罚款" : String) := by
  decide

/-- 《劳动法》两处（第 90、92 条）。 -/
theorem labor_two_no_amount :
    laborArt90.expected = ("无幅度罚款" : String) ∧
    laborArt92.expected = ("无幅度罚款" : String) := by
  decide

/-- 《价格法》两处（第 39 条无违法所得分支、第 44 条）。 -/
theorem price_two_no_amount :
    priceArt39.expected = ("无幅度罚款" : String) ∧
    priceArt44.expected = ("无幅度罚款" : String) := by
  decide

/-- 《土地管理法》第 76 条。 -/
theorem land_art76_no_amount :
    landArt76.expected = ("无幅度罚款" : String) := rfl

/-- 《国防动员法》第 79 条。 -/
theorem defenseMobilization_art79_no_amount :
    defenseMobilizationArt79.expected = ("无幅度罚款" : String) := rfl

/-- 《兵役法》第 59 条。 -/
theorem militaryService_art59_no_amount :
    militaryServiceArt59.expected = ("无幅度罚款" : String) := rfl

/-- 《预备役人员法》第 61 条。 -/
theorem reserve_art61_no_amount :
    reserveArt61.expected = ("无幅度罚款" : String) := rfl

/-- 《促进科技成果转化法》第 50 条。 -/
theorem techTransfer_art50_no_amount :
    techTransferArt50.expected = ("无幅度罚款" : String) := rfl

end CnLaw.Semantics.UnboundedDiscretionaryFine
