import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国关税法》第31—43条 · 关税减免、保税与暂时进出境、申报缴纳
2024-04-26 第十四届全国人大常委会第九次会议通过，2024-12-01 施行，共72条。
财政部公布的官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S066
（i_63—i_86 对应 s_31—s_43）及 corpus/national/cn_05_066/articles 逐字双向核对。

本模块落入既有权威目录 CnLaw/Semantics/Economic/CustomsDuty，覆盖第31条海关确定权与化验检验、
第32条七项免征、第33条三项减征与受损程度、第34条专项优惠政策、第35条减免税货物监管与补税、
第36条保税货物、第37条暂时进出境与逾期缴纳、第38条其他暂时进出境、第39条原状复运与期限延长、
第40条免费补偿更换与申报窗口、第41条放行与税额确定分离、第42条选择海关与如实申报、
第43条缴纳期限、汇总缴纳、延期缴纳、滞纳金与担保放行。
第41条第2款适应新业态与提升信息化水平的倡导性规定、第35条第2款与第39条第2款后半段等授权转致、
以及第38条第1款比例计算与第43条第2款滞纳金数额计算不单独立语义模型，含义在相应范围说明中限定。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范与豁免后果不以 .not 倒置，许可、审批、认定与期间事实作必要条失败关闭，
开放列举与兜底由外部事实核定，范围外保持未定。公历月、年期间是否在期间内由外部事实核定，
本模块不硬编码 180/365/1095 天等天数近似。
-/

namespace CnLaw.Semantics.CustomsDuty.ExemptionsAndTemporaryAdmission
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的确证条件，无部门法含义"]
private theorem or_established_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "只展开三值合取的确证条件，无部门法含义"]
private theorem and_established_iff (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

/-- 海关可以依申请或者依职权确定计税价格、商品归类和原产地，两条启动路径择一即可。 -/
@[legal_model] def art31Authority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 31) "1"
       "海关可以依申请或者依职权，对进出口货物、进境物品的计税价格、商品归类和原产地依法进行确定。"
     methods := [.literal, .systematic]
     conclusion := "海关可以依申请或者依职权确定计税价格、商品归类和原产地，两条启动路径择一即可。"
     scopeNote := "「可以」为裁量授权而非羁束义务；依申请与依职权是两条择一路径，不合并为单一谓词；三项确定对象另由下一模型分列。"
     externalFacts := ["海关是否依申请启动确定程序", "海关是否依职权启动确定程序"] },
   fun onApplication exOfficio => (onApplication).or (exOfficio)⟩

/-- 确定权限及于计税价格、商品归类与原产地三类对象，第一分量核计税价格，第二分量核归类或原产地。 -/
@[legal_model] def art31Objects : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 31) "1"
       "海关可以依申请或者依职权，对进出口货物、进境物品的计税价格、商品归类和原产地依法进行确定。"
     methods := [.literal, .systematic]
     conclusion := "确定权限及于计税价格、商品归类与原产地三类对象，第一分量核计税价格，第二分量核归类或原产地。"
     scopeNote := "三类对象按法律术语相对性分列，不与本法第11条原产地规则或第9条商品归类规则合并为全局谓词；第二分量只表示权限范围，不推断归类或原产地结论。"
     externalFacts := ["海关确定权限是否成立", "所涉对象是否为计税价格", "所涉对象是否为商品归类", "所涉对象是否为原产地"] },
   fun authority price classification origin => ((authority).and (price), (authority).and ((classification).or (origin)))⟩

/-- 「必要时」为化验检验裁量授权的前提；组织化验检验后，海关认定的结果作为确定依据。 -/
@[legal_model] def art31LabTesting : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 31) "2"
       "必要时，海关可以组织化验、检验，并将海关认定的化验、检验结果作为确定计税价格、商品归类和原产地的依据。"
     methods := [.literal, .systematic]
     conclusion := "「必要时」为化验检验裁量授权的前提；组织化验检验后，海关认定的结果作为确定依据。"
     scopeNote := "第一分量为裁量授权触发，第二分量为结果作为依据的羁束后果；「必要时」未核实时不越级，结果认定由外部核定。"
     externalFacts := ["是否属于必要情形", "海关是否组织化验、检验", "海关是否认定化验、检验结果"] },
   fun necessary organised recognised => ((necessary).and (organised), ((necessary).and (organised)).and (recognised))⟩

/-- 第32条七项免征关税情形择一即可触发，含条约协定免征与「其他」法定兜底。 -/
@[legal_model] def art32Exemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 32) "1"
       "下列进出口货物、进境物品，免征关税："
     methods := [.literal, .systematic]
     conclusion := "第32条七项免征关税情形择一即可触发，含条约协定免征与「其他」法定兜底。"
     scopeNote := "镜像仅存引导句记录，七项列举按官方逐条全文核对并由外部事实核定；第（六）项国际条约协定与第（七）项「依照有关法律规定免征关税的其他货物、进境物品」为开放兜底，不硬编码为封闭必选合取。"
     externalFacts := ["是否属于国务院规定免征额度内的一票货物", "是否为无商业价值的广告品和货样", "是否为进出境运输工具装载的途中必需的燃料、物料和饮食用品", "是否在海关放行前损毁或者灭失", "是否为外国政府、国际组织无偿赠送的物资", "是否为国际条约、协定规定免征关税的货物、进境物品", "是否属于依照有关法律规定免征关税的其他货物、进境物品"] },
   fun withinQuota noCommercialValue transportNecessities lostBeforeRelease foreignGift treatyExemption otherLawExemption => ((((((withinQuota).or (noCommercialValue)).or (transportNecessities)).or (lostBeforeRelease)).or (foreignGift)).or (treatyExemption)).or (otherLawExemption)⟩

/-- 第33条三项减征关税情形择一即可触发，含条约协定减征与「其他」法定兜底。 -/
@[legal_model] def art33Reduction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 33) "1"
       "下列进出口货物、进境物品，减征关税："
     methods := [.literal, .systematic]
     conclusion := "第33条三项减征关税情形择一即可触发，含条约协定减征与「其他」法定兜底。"
     scopeNote := "镜像仅存引导句记录，三项列举按官方逐条全文核对并由外部事实核定；第（三）项为开放兜底，不收窄为封闭穷尽集。"
     externalFacts := ["是否为海关放行前遭受损坏的货物、进境物品", "是否为国际条约、协定规定减征关税的货物、进境物品", "是否属于依照有关法律规定减征关税的其他货物、进境物品"] },
   fun damagedBeforeRelease treatyReduction otherLawReduction => ((damagedBeforeRelease).or (treatyReduction)).or (otherLawReduction)⟩

/-- 前款第一项减征关税应当根据海关认定的受损程度办理，两项事实合取锁死。 -/
@[legal_model] def art33DamageDegree : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 33) "2"
       "前款第一项减征关税，应当根据海关认定的受损程度办理。"
     methods := [.literal, .systematic]
     conclusion := "前款第一项减征关税应当根据海关认定的受损程度办理，两项事实合取锁死。"
     scopeNote := "羁束义务以「属于第一项」与「海关认定受损程度」两项为必要条，任一未核保持未定，不越级办理。"
     externalFacts := ["是否属于第33条前款第一项减征情形", "海关是否已认定受损程度"] },
   fun firstItem assessed => (firstItem).and (assessed)⟩

/-- 国务院因法定需要可以制定关税专项优惠政策，并报全国人大常委会备案。 -/
@[legal_model] def art34SpecialPolicy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 34) "1"
       "根据维护国家利益、促进对外交往、经济社会发展、科技创新需要或者由于突发事件等原因，国务院可以制定关税专项优惠政策，报全国人民代表大会常务委员会备案。"
     methods := [.literal, .systematic]
     conclusion := "国务院因法定需要可以制定关税专项优惠政策，并报全国人大常委会备案。"
     scopeNote := "第一分量为「可以制定」的裁量授权，第二分量为「报备案」的羁束程序；五类需要按官方原文择一由外部核定，政策内容不臆造。"
     externalFacts := ["是否属于维护国家利益、促进对外交往、经济社会发展、科技创新需要或者突发事件等原因", "国务院是否制定专项优惠政策", "是否报全国人民代表大会常务委员会备案"] },
   fun needs formulated filing => ((needs).and (formulated), ((needs).and (formulated)).and (filing))⟩

/-- 需由海关监管使用的减免税货物应当接受监管；监管年限内处置且按国家有关规定需要补税的，应当补缴关税。 -/
@[legal_model] def art35Supervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 35) "1"
       "减免税货物应当依法办理手续。需由海关监管使用的减免税货物应当接受海关监管，在监管年限内转让、移作他用或者进行其他处置，按照国家有关规定需要补税的，应当补缴关税。"
     methods := [.literal, .systematic]
     conclusion := "需由海关监管使用的减免税货物应当接受监管；监管年限内处置且按国家有关规定需要补税的，应当补缴关税。"
     scopeNote := "「应当依法办理手续」为独立羁束义务，见范围说明；第一分量核监管与处置，第二分量以「按国家有关规定需要补税」为必要条失败关闭；第35条第2款对减免税进境物品参照执行属转致，不在本模型内臆造新条件。"
     externalFacts := ["减免税货物是否需由海关监管使用并接受监管", "是否在监管年限内转让、移作他用或者进行其他处置", "按照国家有关规定是否需要补税"] },
   fun supervised disposed needsPayment => ((supervised).and (disposed), ((supervised).and (disposed)).and (needsPayment))⟩

/-- 保税货物不复运出境转为内销的按照规定征收关税；加工贸易保税料件或其制成品内销还应征收缓税利息。 -/
@[legal_model] def art36Bonded : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 36) "1"
       "不复运出境转为内销的，按照规定征收关税。加工贸易保税进口料件或者其制成品内销的，除按照规定征收关税外，还应当征收缓税利息。"
     methods := [.literal, .systematic]
     conclusion := "保税货物不复运出境转为内销的按照规定征收关税；加工贸易保税料件或其制成品内销还应征收缓税利息。"
     scopeNote := "第一分量为征收关税触发，第二分量以加工贸易内销为附加必要条；「复运出境的免征关税」为另一分支，本模型不把范围外未定编码为禁止或免征。"
     externalFacts := ["保税货物是否不复运出境", "是否转为内销", "是否为加工贸易保税进口料件或者其制成品内销"] },
   fun notReexported converted processing => ((notReexported).and (converted), ((notReexported).and (converted)).and (processing))⟩

/-- 暂时进境或出境的列举货物可以暂不缴纳关税，以六个月内复运出境或复运进境为必要条；延长复运期限须办理延期手续。 -/
@[legal_model] def art37Temporary : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 37) "1"
       "但该货物、物品应当自进境或者出境之日起六个月内复运出境或者复运进境；需要延长复运出境或者复运进境期限的，应当根据海关总署的规定向海关办理延期手续"
     methods := [.literal, .systematic]
     conclusion := "暂时进境或出境的列举货物可以暂不缴纳关税，以六个月内复运出境或复运进境为必要条；延长复运期限须办理延期手续。"
     scopeNote := "「可以依法暂不缴纳关税」为裁量授权，与「应当……六个月内复运」羁束义务分列；九项列举与「其他用于非商业目的」兜底由外部核定；六个月为公历月期间，是否在期间内由外部事实核定，本模块不硬编码天数近似。"
     externalFacts := ["货物、物品是否属于第37条列举的暂时进境或暂时出境情形", "是否依法暂不缴纳关税", "是否自进境或者出境之日起六个月内复运出境或者复运进境", "是否需要根据海关总署规定向海关办理延期手续"] },
   fun listed temporary withinSixMonths extension => ((listed).and ((temporary).and (withinSixMonths)), ((listed).and ((temporary).and (withinSixMonths))).and (extension))⟩

/-- 第37条列举货物、物品在规定期限内未复运出境或未复运进境的，应当依法缴纳关税。 -/
@[legal_model] def art37Overdue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 37) "2"
       "前款所列货物、物品在规定期限内未复运出境或者未复运进境的，应当依法缴纳关税。"
     methods := [.literal, .systematic]
     conclusion := "第37条列举货物、物品在规定期限内未复运出境或未复运进境的，应当依法缴纳关税。"
     scopeNote := "羁束义务以「属于前款列举」与「规定期限内未复运」两项为必要条，任一未核不越级；规定期限由海关总署规定与延期手续外部核定。"
     externalFacts := ["货物、物品是否属于第37条前款列举范围", "在规定期限内是否未复运出境或者未复运进境"] },
   fun listed overdue => (listed).and (overdue)⟩

/-- 第37条规定以外的其他暂时进境货物、物品在规定期限届满后未复运出境的，应当补足依法应缴纳的关税。 -/
@[legal_model] def art38OtherTemporary : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 38) "1"
       "该货物、物品在规定期限届满后未复运出境的，应当补足依法应缴纳的关税。"
     methods := [.literal, .systematic]
     conclusion := "第37条规定以外的其他暂时进境货物、物品在规定期限届满后未复运出境的，应当补足依法应缴纳的关税。"
     scopeNote := "补足关税羁束义务以「不属于第37条范围」与「期限届满未复运出境」两项为必要条；按计税价格及滞留时间与折旧时间比例计算进口关税的数额由外部核定，本模块不臆造整数除法或费率。"
     externalFacts := ["货物、物品是否属于第37条规定以外的其他暂时进境货物、物品", "规定期限届满后是否未复运出境"] },
   fun outsideArt37 notReexported => (outsideArt37).and (notReexported)⟩

/-- 第37条规定以外的其他暂时出境货物在规定期限届满后未复运进境的，应当依法缴纳关税。 -/
@[legal_model] def art38OtherExit : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 38) "2"
       "本法第三十七条规定以外的其他暂时出境货物，在规定期限届满后未复运进境的，应当依法缴纳关税。"
     methods := [.literal, .systematic]
     conclusion := "第37条规定以外的其他暂时出境货物在规定期限届满后未复运进境的，应当依法缴纳关税。"
     scopeNote := "羁束义务两项必要条缺一不可；与第38条第1款的其他暂时进境货物分列，不合并为同一类型。"
     externalFacts := ["货物是否属于第37条规定以外的其他暂时出境货物", "规定期限届满后是否未复运进境"] },
   fun outsideArt37 notReimported => (outsideArt37).and (notReimported)⟩

/-- 因品质、规格原因或者不可抗力，一年内原状复运进境或复运出境的，不征收对应的进口关税或出口关税。 -/
@[legal_model] def art39Reimport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 39) "1"
       "因品质、规格原因或者不可抗力，进口货物自进口之日起一年内原状复运出境的，不征收出口关税。"
     methods := [.literal, .systematic]
     conclusion := "因品质、规格原因或者不可抗力，一年内原状复运进境或复运出境的，不征收对应的进口关税或出口关税。"
     scopeNote := "不征收关税为豁免后果，以「原因择一」与「一年期间内且原状」合取为必要条失败关闭；一年为公历年期间，是否在期间内由外部事实核定，不硬编码天数近似。"
     externalFacts := ["是否因品质、规格原因", "是否因不可抗力", "是否自出口或进口之日起一年内", "是否原状复运进境或者原状复运出境"] },
   fun reason forceMajeure withinOneYear unchanged => ((reason).or (forceMajeure)).and ((withinOneYear).and (unchanged))⟩

/-- 特殊情形下经海关批准可以适当延长第39条前款规定的期限。 -/
@[legal_model] def art39Extension : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 39) "2"
       "特殊情形下，经海关批准，可以适当延长前款规定的期限，具体办法由海关总署规定。"
     methods := [.literal, .systematic]
     conclusion := "特殊情形下经海关批准可以适当延长第39条前款规定的期限。"
     scopeNote := "「可以适当延长」为裁量授权，以「经海关批准」为许可必要条失败关闭；具体办法由海关总署规定属授权转致，本模块不臆造延长幅度。"
     externalFacts := ["是否属于特殊情形", "是否经海关批准"] },
   fun special approved => (special).and (approved)⟩

/-- 因残损、短少、品质不良或规格不符而免费补偿或更换的相同货物进出口时不征收关税；被免费更换的原货物不退运的，重新征收关税。 -/
@[legal_model] def art40FreeReplacement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 40) "1"
       "被免费更换的原进口货物不退运出境或者原出口货物不退运进境的，海关应当对原进出口货物重新按照规定征收关税。"
     methods := [.literal, .systematic]
     conclusion := "因残损、短少、品质不良或规格不符而免费补偿或更换的相同货物进出口时不征收关税；被免费更换的原货物不退运的，重新征收关税。"
     scopeNote := "第一分量为不征收关税的豁免，第二分量为重新征收关税的羁束后果；「原进口货物不退运出境或者原出口货物不退运进境」为必要条，两项后果分列不互推。"
     externalFacts := ["是否因残损、短少、品质不良或者规格不符原因", "是否为发货人、承运人或者保险公司免费补偿或者更换的相同货物", "被免费更换的原进口货物是否不退运出境或原出口货物是否不退运进境"] },
   fun reasonIdentified freeReplacement originalNotReturned => ((reasonIdentified).and (freeReplacement), ((reasonIdentified).and (freeReplacement)).and (originalNotReturned))⟩

/-- 纳税人应当在合同约定的请求赔偿期限内且不超过原进出口放行之日起三年内申报办理免费补偿或更换货物的进出口手续。 -/
@[legal_model] def art40ClaimWindow : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 40) "2"
       "纳税人应当在原进出口合同约定的请求赔偿期限内且不超过原进出口放行之日起三年内，向海关申报办理免费补偿或者更换货物的进出口手续。"
     methods := [.literal, .systematic]
     conclusion := "纳税人应当在合同约定的请求赔偿期限内且不超过原进出口放行之日起三年内申报办理免费补偿或更换货物的进出口手续。"
     scopeNote := "羁束义务以两项期间事实与申报事实三项合取；三年为公历年期间，是否在期间内由外部事实核定，不硬编码天数近似。"
     externalFacts := ["是否在原进出口合同约定的请求赔偿期限内", "是否不超过原进出口放行之日起三年内", "是否向海关申报办理进出口手续"] },
   fun withinClaim withinThreeYears declared => ((withinClaim).and (withinThreeYears)).and (declared)⟩

/-- 关税征收管理可以实施货物放行与税额确定相分离的模式。 -/
@[legal_model] def art41Separation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 41) "1"
       "关税征收管理可以实施货物放行与税额确定相分离的模式。"
     methods := [.literal, .systematic]
     conclusion := "关税征收管理可以实施货物放行与税额确定相分离的模式。"
     scopeNote := "「可以实施」为裁量授权，不编码为必须实施的羁束义务；第41条第2款关于适应新业态与提升信息化水平属倡导性规定，不单独立语义模型。"
     externalFacts := ["是否实施货物放行与税额确定相分离的模式", "货物放行与税额确定是否分别办理"] },
   fun separationMode releaseAndDetermination => (separationMode).and (releaseAndDetermination)⟩

/-- 纳税人、扣缴义务人可以按照规定选择海关办理申报纳税。 -/
@[legal_model] def art42Choice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 42) "1"
       "进出口货物的纳税人、扣缴义务人可以按照规定选择海关办理申报纳税。"
     methods := [.literal, .systematic]
     conclusion := "纳税人、扣缴义务人可以按照规定选择海关办理申报纳税。"
     scopeNote := "「可以」为裁量授权，以「按照规定」为必要条；与第42条第2款如实申报的羁束义务分列，不由此推出必须选择某一海关。"
     externalFacts := ["选择海关是否符合规定", "纳税人、扣缴义务人是否选择海关办理申报纳税"] },
   fun asPrescribed chosenCustoms => (asPrescribed).and (chosenCustoms)⟩

/-- 纳税人、扣缴义务人应当按照规定的期限和要求如实申报税额并提供相关资料；必要时海关可以要求补充申报。 -/
@[legal_model] def art42Declaration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 42) "2"
       "必要时，海关可以要求纳税人、扣缴义务人补充申报。"
     methods := [.literal, .systematic]
     conclusion := "纳税人、扣缴义务人应当按照规定的期限和要求如实申报税额并提供相关资料；必要时海关可以要求补充申报。"
     scopeNote := "第一分量为如实申报并提供资料的羁束义务，第二分量为「必要时」门控的补充申报裁量授权；两项后果分列，不以补充申报替代原申报义务。"
     externalFacts := ["是否按照规定的期限和要求", "是否如实向海关申报税额", "是否提供相关资料", "是否属于必要情形", "海关是否要求补充申报"] },
   fun prescribed truthful materials necessary supplementary => ((prescribed).and ((truthful).and (materials)), (necessary).and (supplementary))⟩

/-- 应当自完成申报之日起十五日内缴纳税款；符合海关规定条件并提供担保的，可以于次月第五个工作日结束前汇总缴纳。 -/
@[legal_model] def art43DeadlineAndConsolidation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 43) "1"
       "因不可抗力或者国家税收政策调整，不能按期缴纳的，经向海关申请并提供担保，可以延期缴纳，但最长不得超过六个月。"
     methods := [.literal, .systematic]
     conclusion := "应当自完成申报之日起十五日内缴纳税款；符合海关规定条件并提供担保的，可以于次月第五个工作日结束前汇总缴纳。"
     scopeNote := "第一分量为按期缴纳的羁束义务，第二分量为汇总缴纳的裁量授权，两者分列；十五日为法定日历期间，是否在期间内由外部事实核定，不硬编码天数。"
     externalFacts := ["是否发生完成申报之日", "是否自完成申报之日起十五日内缴纳税款", "是否符合海关规定条件", "是否提供担保"] },
   fun paymentDue withinFifteenDays conditions guaranteed => ((paymentDue).and (withinFifteenDays), (paymentDue).and ((conditions).and (guaranteed)))⟩

/-- 因不可抗力或者国家税收政策调整不能按期缴纳的，经申请并提供担保可以延期缴纳，但最长不得超过六个月。 -/
@[legal_model] def art43Deferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 43) "1"
       "因不可抗力或者国家税收政策调整，不能按期缴纳的，经向海关申请并提供担保，可以延期缴纳，但最长不得超过六个月。"
     methods := [.literal, .systematic]
     conclusion := "因不可抗力或者国家税收政策调整不能按期缴纳的，经申请并提供担保可以延期缴纳，但最长不得超过六个月。"
     scopeNote := "第一分量为延期缴纳裁量授权，第二分量以「最长不得超过六个月」的上限事实为必要条失败关闭；六个月为公历月期间，上限由外部事实核定，不硬编码天数近似。"
     externalFacts := ["是否因不可抗力或者国家税收政策调整不能按期缴纳", "是否向海关申请", "是否提供担保", "延期是否不超过六个月"] },
   fun cause applied guaranteed withinSixMonths => ((cause).and ((applied).and (guaranteed)), ((cause).and ((applied).and (guaranteed))).and (withinSixMonths))⟩

/-- 未在规定纳税期限内缴纳税款的，自期限届满之日起按日加收滞纳税款万分之五的滞纳金。 -/
@[legal_model] def art43LateFee : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 43) "2"
       "纳税人、扣缴义务人未在前款规定的纳税期限内缴纳税款的，自规定的期限届满之日起，按日加收滞纳税款万分之五的滞纳金。"
     methods := [.literal, .systematic]
     conclusion := "未在规定纳税期限内缴纳税款的，自期限届满之日起按日加收滞纳税款万分之五的滞纳金。"
     scopeNote := "羁束罚则以「未缴纳」与「期限届满」两项为必要条；按日万分之五的滞纳金数额计算由外部核定，本模块不臆造整数除法截断或费率换算。"
     externalFacts := ["是否未在前款规定的纳税期限内缴纳税款", "规定的期限是否已经届满"] },
   fun notPaid expired => (notPaid).and (expired)⟩

/-- 税款尚未缴纳且依法申请提供担保要求放行货物的，海关应当依法办理担保手续。 -/
@[legal_model] def art43GuaranteeRelease : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 43) "3"
       "税款尚未缴纳，纳税人、扣缴义务人依照有关法律、行政法规的规定申请提供担保要求放行货物的，海关应当依法办理担保手续。"
     methods := [.literal, .systematic]
     conclusion := "税款尚未缴纳且依法申请提供担保要求放行货物的，海关应当依法办理担保手续。"
     scopeNote := "羁束义务以三项事实合取锁死；「依照有关法律、行政法规的规定」为适用范围限定，相关规范由外部核定，本模块不添设原文之外的前置条件。"
     externalFacts := ["税款是否尚未缴纳", "是否依照有关法律、行政法规的规定申请提供担保", "是否要求放行货物"] },
   fun unpaid applied requested => (unpaid).and ((applied).and (requested))⟩

theorem art31_authority_states :
    art31Authority.expected .established .established = .established ∧
    art31Authority.expected .negated .negated = .negated ∧
    art31Authority.expected .negated .undetermined = .undetermined ∧
    art31Authority.expected .established .undetermined = .established := by decide

theorem art31_authority_established_iff (onApplication : FactStatus) (exOfficio : FactStatus) :
    art31Authority.expected onApplication exOfficio = .established ↔ (onApplication = .established ∨ exOfficio = .established) := by
  cases onApplication <;> cases exOfficio <;> decide

theorem art31_authority_negated_iff (onApplication : FactStatus) (exOfficio : FactStatus) :
    art31Authority.expected onApplication exOfficio = .negated ↔ (onApplication = .negated ∧ exOfficio = .negated) := by
  cases onApplication <;> cases exOfficio <;> decide

theorem art31_authority_provision_article : art31Authority.provision.article = .ordinary 31 := by decide

theorem art31_objects_states :
    (art31Objects.expected .established .established .established .established).1 = .established ∧ (art31Objects.expected .established .established .established .established).2 = .established ∧
    (art31Objects.expected .established .negated .established .established).1 = .negated ∧ (art31Objects.expected .established .negated .established .established).2 = .established ∧
    (art31Objects.expected .established .undetermined .established .established).1 = .undetermined ∧ (art31Objects.expected .established .undetermined .established .established).2 = .established ∧
    (art31Objects.expected .established .established .established .undetermined).1 = .established ∧ (art31Objects.expected .established .established .established .undetermined).2 = .established := by decide

theorem art31_objects_components_distinct :
    (art31Objects.expected .established .established .negated .negated).1 = .established ∧ (art31Objects.expected .established .established .negated .negated).2 = .negated := by decide

theorem art31_objects_provision_article : art31Objects.provision.article = .ordinary 31 := by decide

theorem art31_lab_testing_states :
    (art31LabTesting.expected .established .established .established).1 = .established ∧ (art31LabTesting.expected .established .established .established).2 = .established ∧
    (art31LabTesting.expected .established .negated .established).1 = .negated ∧ (art31LabTesting.expected .established .negated .established).2 = .negated ∧
    (art31LabTesting.expected .established .undetermined .established).1 = .undetermined ∧ (art31LabTesting.expected .established .undetermined .established).2 = .undetermined ∧
    (art31LabTesting.expected .established .established .undetermined).1 = .established ∧ (art31LabTesting.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art31_lab_testing_components_distinct :
    (art31LabTesting.expected .established .established .negated).1 = .established ∧ (art31LabTesting.expected .established .established .negated).2 = .negated := by decide

theorem art31_lab_testing_provision_article : art31LabTesting.provision.article = .ordinary 31 := by decide

theorem art32_exemption_states :
    art32Exemption.expected .established .established .established .established .established .established .established = .established ∧
    art32Exemption.expected .negated .negated .negated .negated .negated .negated .negated = .negated ∧
    art32Exemption.expected .negated .negated .negated .negated .negated .negated .undetermined = .undetermined ∧
    art32Exemption.expected .established .established .established .established .established .established .undetermined = .established := by decide

theorem art32_exemption_provision_article : art32Exemption.provision.article = .ordinary 32 := by decide

theorem art33_reduction_states :
    art33Reduction.expected .established .established .established = .established ∧
    art33Reduction.expected .negated .negated .negated = .negated ∧
    art33Reduction.expected .negated .negated .undetermined = .undetermined ∧
    art33Reduction.expected .established .established .undetermined = .established := by decide

theorem art33_reduction_established_iff (damagedBeforeRelease : FactStatus) (treatyReduction : FactStatus) (otherLawReduction : FactStatus) :
    art33Reduction.expected damagedBeforeRelease treatyReduction otherLawReduction = .established ↔ ((damagedBeforeRelease = .established ∨ treatyReduction = .established) ∨ otherLawReduction = .established) := by
  cases damagedBeforeRelease <;> cases treatyReduction <;> cases otherLawReduction <;> decide

theorem art33_reduction_negated_iff (damagedBeforeRelease : FactStatus) (treatyReduction : FactStatus) (otherLawReduction : FactStatus) :
    art33Reduction.expected damagedBeforeRelease treatyReduction otherLawReduction = .negated ↔ ((damagedBeforeRelease = .negated ∧ treatyReduction = .negated) ∧ otherLawReduction = .negated) := by
  cases damagedBeforeRelease <;> cases treatyReduction <;> cases otherLawReduction <;> decide

theorem art33_reduction_provision_article : art33Reduction.provision.article = .ordinary 33 := by decide

theorem art33_damage_degree_states :
    art33DamageDegree.expected .established .established = .established ∧
    art33DamageDegree.expected .established .negated = .negated ∧
    art33DamageDegree.expected .established .undetermined = .undetermined := by decide

theorem art33_damage_degree_established_iff (firstItem : FactStatus) (assessed : FactStatus) :
    art33DamageDegree.expected firstItem assessed = .established ↔ (firstItem = .established ∧ assessed = .established) := by
  cases firstItem <;> cases assessed <;> decide

theorem art33_damage_degree_negated_iff (firstItem : FactStatus) (assessed : FactStatus) :
    art33DamageDegree.expected firstItem assessed = .negated ↔ (firstItem = .negated ∨ assessed = .negated) := by
  cases firstItem <;> cases assessed <;> decide

theorem art33_damage_degree_provision_article : art33DamageDegree.provision.article = .ordinary 33 := by decide

theorem art34_special_policy_states :
    (art34SpecialPolicy.expected .established .established .established).1 = .established ∧ (art34SpecialPolicy.expected .established .established .established).2 = .established ∧
    (art34SpecialPolicy.expected .established .negated .established).1 = .negated ∧ (art34SpecialPolicy.expected .established .negated .established).2 = .negated ∧
    (art34SpecialPolicy.expected .established .undetermined .established).1 = .undetermined ∧ (art34SpecialPolicy.expected .established .undetermined .established).2 = .undetermined ∧
    (art34SpecialPolicy.expected .established .established .undetermined).1 = .established ∧ (art34SpecialPolicy.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art34_special_policy_components_distinct :
    (art34SpecialPolicy.expected .established .established .negated).1 = .established ∧ (art34SpecialPolicy.expected .established .established .negated).2 = .negated := by decide

theorem art34_special_policy_provision_article : art34SpecialPolicy.provision.article = .ordinary 34 := by decide

theorem art35_supervision_states :
    (art35Supervision.expected .established .established .established).1 = .established ∧ (art35Supervision.expected .established .established .established).2 = .established ∧
    (art35Supervision.expected .established .negated .established).1 = .negated ∧ (art35Supervision.expected .established .negated .established).2 = .negated ∧
    (art35Supervision.expected .established .undetermined .established).1 = .undetermined ∧ (art35Supervision.expected .established .undetermined .established).2 = .undetermined ∧
    (art35Supervision.expected .established .established .undetermined).1 = .established ∧ (art35Supervision.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art35_supervision_components_distinct :
    (art35Supervision.expected .established .established .negated).1 = .established ∧ (art35Supervision.expected .established .established .negated).2 = .negated := by decide

theorem art35_supervision_provision_article : art35Supervision.provision.article = .ordinary 35 := by decide

theorem art36_bonded_states :
    (art36Bonded.expected .established .established .established).1 = .established ∧ (art36Bonded.expected .established .established .established).2 = .established ∧
    (art36Bonded.expected .established .negated .established).1 = .negated ∧ (art36Bonded.expected .established .negated .established).2 = .negated ∧
    (art36Bonded.expected .established .undetermined .established).1 = .undetermined ∧ (art36Bonded.expected .established .undetermined .established).2 = .undetermined ∧
    (art36Bonded.expected .established .established .undetermined).1 = .established ∧ (art36Bonded.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art36_bonded_components_distinct :
    (art36Bonded.expected .established .established .negated).1 = .established ∧ (art36Bonded.expected .established .established .negated).2 = .negated := by decide

theorem art36_bonded_provision_article : art36Bonded.provision.article = .ordinary 36 := by decide

theorem art37_temporary_states :
    (art37Temporary.expected .established .established .established .established).1 = .established ∧ (art37Temporary.expected .established .established .established .established).2 = .established ∧
    (art37Temporary.expected .established .established .negated .established).1 = .negated ∧ (art37Temporary.expected .established .established .negated .established).2 = .negated ∧
    (art37Temporary.expected .established .established .undetermined .established).1 = .undetermined ∧ (art37Temporary.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art37Temporary.expected .established .established .established .undetermined).1 = .established ∧ (art37Temporary.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art37_temporary_components_distinct :
    (art37Temporary.expected .established .established .established .negated).1 = .established ∧ (art37Temporary.expected .established .established .established .negated).2 = .negated := by decide

theorem art37_temporary_provision_article : art37Temporary.provision.article = .ordinary 37 := by decide

theorem art37_overdue_states :
    art37Overdue.expected .established .established = .established ∧
    art37Overdue.expected .established .negated = .negated ∧
    art37Overdue.expected .established .undetermined = .undetermined := by decide

theorem art37_overdue_established_iff (listed : FactStatus) (overdue : FactStatus) :
    art37Overdue.expected listed overdue = .established ↔ (listed = .established ∧ overdue = .established) := by
  cases listed <;> cases overdue <;> decide

theorem art37_overdue_negated_iff (listed : FactStatus) (overdue : FactStatus) :
    art37Overdue.expected listed overdue = .negated ↔ (listed = .negated ∨ overdue = .negated) := by
  cases listed <;> cases overdue <;> decide

theorem art37_overdue_provision_article : art37Overdue.provision.article = .ordinary 37 := by decide

theorem art38_other_temporary_states :
    art38OtherTemporary.expected .established .established = .established ∧
    art38OtherTemporary.expected .established .negated = .negated ∧
    art38OtherTemporary.expected .established .undetermined = .undetermined := by decide

theorem art38_other_temporary_established_iff (outsideArt37 : FactStatus) (notReexported : FactStatus) :
    art38OtherTemporary.expected outsideArt37 notReexported = .established ↔ (outsideArt37 = .established ∧ notReexported = .established) := by
  cases outsideArt37 <;> cases notReexported <;> decide

theorem art38_other_temporary_negated_iff (outsideArt37 : FactStatus) (notReexported : FactStatus) :
    art38OtherTemporary.expected outsideArt37 notReexported = .negated ↔ (outsideArt37 = .negated ∨ notReexported = .negated) := by
  cases outsideArt37 <;> cases notReexported <;> decide

theorem art38_other_temporary_provision_article : art38OtherTemporary.provision.article = .ordinary 38 := by decide

theorem art38_other_exit_states :
    art38OtherExit.expected .established .established = .established ∧
    art38OtherExit.expected .established .negated = .negated ∧
    art38OtherExit.expected .established .undetermined = .undetermined := by decide

theorem art38_other_exit_established_iff (outsideArt37 : FactStatus) (notReimported : FactStatus) :
    art38OtherExit.expected outsideArt37 notReimported = .established ↔ (outsideArt37 = .established ∧ notReimported = .established) := by
  cases outsideArt37 <;> cases notReimported <;> decide

theorem art38_other_exit_negated_iff (outsideArt37 : FactStatus) (notReimported : FactStatus) :
    art38OtherExit.expected outsideArt37 notReimported = .negated ↔ (outsideArt37 = .negated ∨ notReimported = .negated) := by
  cases outsideArt37 <;> cases notReimported <;> decide

theorem art38_other_exit_provision_article : art38OtherExit.provision.article = .ordinary 38 := by decide

theorem art39_reimport_states :
    art39Reimport.expected .established .established .established .established = .established ∧
    art39Reimport.expected .established .established .established .negated = .negated ∧
    art39Reimport.expected .established .established .established .undetermined = .undetermined := by decide

theorem art39_reimport_established_iff (reason : FactStatus) (forceMajeure : FactStatus) (withinOneYear : FactStatus) (unchanged : FactStatus) :
    art39Reimport.expected reason forceMajeure withinOneYear unchanged = .established ↔ ((reason = .established ∨ forceMajeure = .established) ∧ (withinOneYear = .established ∧ unchanged = .established)) := by
  cases reason <;> cases forceMajeure <;> cases withinOneYear <;> cases unchanged <;> decide

theorem art39_reimport_provision_article : art39Reimport.provision.article = .ordinary 39 := by decide

theorem art39_extension_states :
    art39Extension.expected .established .established = .established ∧
    art39Extension.expected .established .negated = .negated ∧
    art39Extension.expected .established .undetermined = .undetermined := by decide

theorem art39_extension_established_iff (special : FactStatus) (approved : FactStatus) :
    art39Extension.expected special approved = .established ↔ (special = .established ∧ approved = .established) := by
  cases special <;> cases approved <;> decide

theorem art39_extension_negated_iff (special : FactStatus) (approved : FactStatus) :
    art39Extension.expected special approved = .negated ↔ (special = .negated ∨ approved = .negated) := by
  cases special <;> cases approved <;> decide

theorem art39_extension_provision_article : art39Extension.provision.article = .ordinary 39 := by decide

theorem art40_free_replacement_states :
    (art40FreeReplacement.expected .established .established .established).1 = .established ∧ (art40FreeReplacement.expected .established .established .established).2 = .established ∧
    (art40FreeReplacement.expected .established .negated .established).1 = .negated ∧ (art40FreeReplacement.expected .established .negated .established).2 = .negated ∧
    (art40FreeReplacement.expected .established .undetermined .established).1 = .undetermined ∧ (art40FreeReplacement.expected .established .undetermined .established).2 = .undetermined ∧
    (art40FreeReplacement.expected .established .established .undetermined).1 = .established ∧ (art40FreeReplacement.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art40_free_replacement_components_distinct :
    (art40FreeReplacement.expected .established .established .negated).1 = .established ∧ (art40FreeReplacement.expected .established .established .negated).2 = .negated := by decide

theorem art40_free_replacement_provision_article : art40FreeReplacement.provision.article = .ordinary 40 := by decide

theorem art40_claim_window_states :
    art40ClaimWindow.expected .established .established .established = .established ∧
    art40ClaimWindow.expected .established .established .negated = .negated ∧
    art40ClaimWindow.expected .established .established .undetermined = .undetermined := by decide

theorem art40_claim_window_established_iff (withinClaim : FactStatus) (withinThreeYears : FactStatus) (declared : FactStatus) :
    art40ClaimWindow.expected withinClaim withinThreeYears declared = .established ↔ ((withinClaim = .established ∧ withinThreeYears = .established) ∧ declared = .established) := by
  cases withinClaim <;> cases withinThreeYears <;> cases declared <;> decide

theorem art40_claim_window_negated_iff (withinClaim : FactStatus) (withinThreeYears : FactStatus) (declared : FactStatus) :
    art40ClaimWindow.expected withinClaim withinThreeYears declared = .negated ↔ ((withinClaim = .negated ∨ withinThreeYears = .negated) ∨ declared = .negated) := by
  cases withinClaim <;> cases withinThreeYears <;> cases declared <;> decide

theorem art40_claim_window_provision_article : art40ClaimWindow.provision.article = .ordinary 40 := by decide

theorem art41_separation_states :
    art41Separation.expected .established .established = .established ∧
    art41Separation.expected .established .negated = .negated ∧
    art41Separation.expected .established .undetermined = .undetermined := by decide

theorem art41_separation_established_iff (separationMode : FactStatus) (releaseAndDetermination : FactStatus) :
    art41Separation.expected separationMode releaseAndDetermination = .established ↔ (separationMode = .established ∧ releaseAndDetermination = .established) := by
  cases separationMode <;> cases releaseAndDetermination <;> decide

theorem art41_separation_negated_iff (separationMode : FactStatus) (releaseAndDetermination : FactStatus) :
    art41Separation.expected separationMode releaseAndDetermination = .negated ↔ (separationMode = .negated ∨ releaseAndDetermination = .negated) := by
  cases separationMode <;> cases releaseAndDetermination <;> decide

theorem art41_separation_provision_article : art41Separation.provision.article = .ordinary 41 := by decide

theorem art42_choice_states :
    art42Choice.expected .established .established = .established ∧
    art42Choice.expected .established .negated = .negated ∧
    art42Choice.expected .established .undetermined = .undetermined := by decide

theorem art42_choice_established_iff (asPrescribed : FactStatus) (chosenCustoms : FactStatus) :
    art42Choice.expected asPrescribed chosenCustoms = .established ↔ (asPrescribed = .established ∧ chosenCustoms = .established) := by
  cases asPrescribed <;> cases chosenCustoms <;> decide

theorem art42_choice_negated_iff (asPrescribed : FactStatus) (chosenCustoms : FactStatus) :
    art42Choice.expected asPrescribed chosenCustoms = .negated ↔ (asPrescribed = .negated ∨ chosenCustoms = .negated) := by
  cases asPrescribed <;> cases chosenCustoms <;> decide

theorem art42_choice_provision_article : art42Choice.provision.article = .ordinary 42 := by decide

theorem art42_declaration_states :
    (art42Declaration.expected .established .established .established .established .established).1 = .established ∧ (art42Declaration.expected .established .established .established .established .established).2 = .established ∧
    (art42Declaration.expected .established .established .negated .established .established).1 = .negated ∧ (art42Declaration.expected .established .established .negated .established .established).2 = .established ∧
    (art42Declaration.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art42Declaration.expected .established .established .undetermined .established .established).2 = .established ∧
    (art42Declaration.expected .established .established .established .established .undetermined).1 = .established ∧ (art42Declaration.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art42_declaration_components_distinct :
    (art42Declaration.expected .established .established .established .established .negated).1 = .established ∧ (art42Declaration.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art42_declaration_provision_article : art42Declaration.provision.article = .ordinary 42 := by decide

theorem art43_deadline_and_consolidation_states :
    (art43DeadlineAndConsolidation.expected .established .established .established .established).1 = .established ∧ (art43DeadlineAndConsolidation.expected .established .established .established .established).2 = .established ∧
    (art43DeadlineAndConsolidation.expected .established .negated .established .established).1 = .negated ∧ (art43DeadlineAndConsolidation.expected .established .negated .established .established).2 = .established ∧
    (art43DeadlineAndConsolidation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art43DeadlineAndConsolidation.expected .established .undetermined .established .established).2 = .established ∧
    (art43DeadlineAndConsolidation.expected .established .established .established .undetermined).1 = .established ∧ (art43DeadlineAndConsolidation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art43_deadline_and_consolidation_components_distinct :
    (art43DeadlineAndConsolidation.expected .established .established .established .negated).1 = .established ∧ (art43DeadlineAndConsolidation.expected .established .established .established .negated).2 = .negated := by decide

theorem art43_deadline_and_consolidation_provision_article : art43DeadlineAndConsolidation.provision.article = .ordinary 43 := by decide

theorem art43_deferral_states :
    (art43Deferral.expected .established .established .established .established).1 = .established ∧ (art43Deferral.expected .established .established .established .established).2 = .established ∧
    (art43Deferral.expected .established .established .negated .established).1 = .negated ∧ (art43Deferral.expected .established .established .negated .established).2 = .negated ∧
    (art43Deferral.expected .established .established .undetermined .established).1 = .undetermined ∧ (art43Deferral.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art43Deferral.expected .established .established .established .undetermined).1 = .established ∧ (art43Deferral.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art43_deferral_components_distinct :
    (art43Deferral.expected .established .established .established .negated).1 = .established ∧ (art43Deferral.expected .established .established .established .negated).2 = .negated := by decide

theorem art43_deferral_provision_article : art43Deferral.provision.article = .ordinary 43 := by decide

theorem art43_late_fee_states :
    art43LateFee.expected .established .established = .established ∧
    art43LateFee.expected .established .negated = .negated ∧
    art43LateFee.expected .established .undetermined = .undetermined := by decide

theorem art43_late_fee_established_iff (notPaid : FactStatus) (expired : FactStatus) :
    art43LateFee.expected notPaid expired = .established ↔ (notPaid = .established ∧ expired = .established) := by
  cases notPaid <;> cases expired <;> decide

theorem art43_late_fee_negated_iff (notPaid : FactStatus) (expired : FactStatus) :
    art43LateFee.expected notPaid expired = .negated ↔ (notPaid = .negated ∨ expired = .negated) := by
  cases notPaid <;> cases expired <;> decide

theorem art43_late_fee_provision_article : art43LateFee.provision.article = .ordinary 43 := by decide

theorem art43_guarantee_release_states :
    art43GuaranteeRelease.expected .established .established .established = .established ∧
    art43GuaranteeRelease.expected .established .established .negated = .negated ∧
    art43GuaranteeRelease.expected .established .established .undetermined = .undetermined := by decide

theorem art43_guarantee_release_established_iff (unpaid : FactStatus) (applied : FactStatus) (requested : FactStatus) :
    art43GuaranteeRelease.expected unpaid applied requested = .established ↔ (unpaid = .established ∧ (applied = .established ∧ requested = .established)) := by
  cases unpaid <;> cases applied <;> cases requested <;> decide

theorem art43_guarantee_release_negated_iff (unpaid : FactStatus) (applied : FactStatus) (requested : FactStatus) :
    art43GuaranteeRelease.expected unpaid applied requested = .negated ↔ (unpaid = .negated ∨ (applied = .negated ∨ requested = .negated)) := by
  cases unpaid <;> cases applied <;> cases requested <;> decide

theorem art43_guarantee_release_provision_article : art43GuaranteeRelease.provision.article = .ordinary 43 := by decide

end CnLaw.Semantics.CustomsDuty.ExemptionsAndTemporaryAdmission
