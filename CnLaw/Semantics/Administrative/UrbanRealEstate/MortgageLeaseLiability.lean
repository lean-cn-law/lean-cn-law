import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城市房地产管理法》第42、43、44、46、47、48、49、50、53、54、55、56、57、58、64、65、67、69、70、71、72条 · 转让剩余年限、预售再转让、抵押与租赁、中介机构与法律责任分流

1994年7月5日通过、1995年1月1日起施行，2007年、2009年、
2019年三次修正（版本键 2020-01-01），全法共73条。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S021）。

本专题只核二十一条：第42条转让时出让合同权利义务随之转移；第43条转让后剩余年限的减法口径；第44条受让人改变土地用途的同意与合同调整；
第46条未竣工预售商品房再行转让由国务院规定；第47条
房地产抵押定义与优先受偿；第48条两款可以设定抵押权
的财产范围；第49条凭两证办理抵押；第50条书面抵押
合同；第53条房屋租赁定义；
第54条书面租赁合同与登记备案；第55条住宅租赁政策与
生产、经营租用协商议定；第56条划拨土地上房屋出租的
土地收益上缴；第57条中介服务机构范围；第58条第2款
设立登记领取营业执照后方可开业；第64条擅自批准或者
擅自出让的行政处分；第65条无照房地产开发业务处置；
第67条违反第四十条第一款转让房地产处置；第69条无照
房地产中介服务业务处置；第70条无依据收费退回与情节
严重处分；第71条两款工作人员刑事与行政处分分流；
第72条城市规划区外参照执行。既有登记第26、38、39、
40、41、45、51、52、62、68条不重证；
他人在审专题涉及的第38、39、40、45、66条不在本专题
内。第58条第1款设立条件的镜像引文止于列举前，本
专题收窄不建模并在此披露。第1条立法目的、第73条
施行不在本专题内，施行条款不另写本地日期比较。

多条引文在仓库固定镜像中分段或者止于分号前，本专题
逐条在范围说明中写明取段与后段的编码方式，不编造
镜像外文字。「可以」只核许可或者权限条件成立，不
编码为必须；剩余年限以整数年计并
如实给出负值、不钳制为零。

并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.UrbanRealEstate.MortgageLeaseLiability
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article43 :
    LegalModel (FactStatus → Int → Int → Option Int) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 43, "1"⟩, "以出让方式取得土地使用权的，转让房地产后，其土地使用权的使用年限为原土地使用权出让合同约定的使用年限减去原土地使用者已经使用年限后的剩余年限。"⟩
     methods := [.literal]
     conclusion := "以出让方式取得土地使用权并转让房地产后，剩余年限为原出让合同约定使用年限减去原土地使用者已经使用年限；已经使用年限超过约定年限时如实给出负值、不钳制为零，负的约定或者已经使用年限为非法输入返回无结果。"
     scopeNote := "只核第43条剩余年限的减法口径，年限以整数年计；以出让方式取得并转让房地产为三态门控，未确立时返回无结果、不编码为剩余年限为零，续期与收回不在本结论内。"
     externalFacts := ["是否以出让方式取得土地使用权并转让房地产", "原土地使用权出让合同约定的使用年限（整数年）", "原土地使用者已经使用年限（整数年）"] },
   fun grantedAndTransferred agreedYears usedYears =>
     if grantedAndTransferred = .established ∧ 0 ≤ agreedYears ∧ 0 ≤ usedYears
     then some (agreedYears - usedYears) else none⟩

theorem article43_established :
    article43.expected .established 70 20 = some 50 ∧
    article43.expected .established 20 20 = some 0 ∧
    article43.expected .established 20 21 = some (-1) := by
  decide

theorem article43_gates :
    article43.expected .undetermined 70 20 = none ∧
    article43.expected .negated 70 20 = none ∧
    article43.expected .established (-1) 0 = none ∧
    article43.expected .established 70 (-1) = none := by
  decide

theorem article43_characterization
    (g : FactStatus) (agreed used : Int) (r : Int) :
    article43.expected g agreed used = some r ↔
      g = .established ∧ 0 ≤ agreed ∧ 0 ≤ used ∧ r = agreed - used := by
  unfold article43
  by_cases h : g = .established ∧ 0 ≤ agreed ∧ 0 ≤ used
  · simp [h, eq_comm]
  · simp [h]
    intro hg ha hu
    exact (h ⟨hg, ha, hu⟩).elim


@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 42, "1"⟩, "房地产转让时，土地使用权出让合同载明的权利、义务随之转移。"⟩
     methods := [.literal]
     conclusion := "房地产转让时，土地使用权出让合同载明的权利与义务随之转移；权利转移与义务转移分列两项，转让未确立时两项均保留未定、不编码为不转移。"
     scopeNote := "只核第42条转让时出让合同权利、义务随之转移两项，结论依次对应权利、义务；出让合同载明内容与转让效力不在本结论内。"
     externalFacts := ["是否房地产转让", "是否土地使用权出让合同载明的权利", "是否土地使用权出让合同载明的义务"] },
   fun realEstateTransfer contractRights contractDuties => ⟨(realEstateTransfer.and contractRights), (realEstateTransfer.and contractDuties)⟩⟩

theorem article42_established :
    (article42.expected .established .established .established).firstTrigger = .established ∧ (article42.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .established .established).firstTrigger = .undetermined ∧ (article42.expected .undetermined .established .established).secondTrigger = .undetermined ∧ (article42.expected .negated .established .established).firstTrigger = .negated ∧ (article42.expected .negated .established .established).secondTrigger = .negated ∧ (article42.expected .established .undetermined .established).firstTrigger = .undetermined ∧ (article42.expected .established .undetermined .established).secondTrigger = .established ∧ (article42.expected .established .negated .established).firstTrigger = .negated ∧ (article42.expected .established .negated .established).secondTrigger = .established ∧ (article42.expected .established .established .undetermined).firstTrigger = .established ∧ (article42.expected .established .established .undetermined).secondTrigger = .undetermined ∧ (article42.expected .established .established .negated).firstTrigger = .established ∧ (article42.expected .established .established .negated).secondTrigger = .negated := by
  decide

theorem article42_characterization
    (realEstateTransfer contractRights contractDuties : FactStatus) :
    ((article42.expected realEstateTransfer contractRights contractDuties).firstTrigger = .established ∧ (article42.expected realEstateTransfer contractRights contractDuties).secondTrigger = .established) ↔
      (realEstateTransfer = .established ∧ contractRights = .established) ∧ (realEstateTransfer = .established ∧ contractDuties = .established) := by
  simp [article42, factStatus_and_established_iff]

@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 44, "1"⟩, "受让人改变原土地使用权出让合同约定的土地用途的，必须取得原出让方和市、县人民政府城市规划行政主管部门的同意，签订土地使用权出让合同变更协议或者重新签订土地使用权出让合同，相应调整土地使用权出让金。"⟩
     methods := [.literal]
     conclusion := "受让人改变原出让合同约定的土地用途时，必须取得原出让方和市、县人民政府城市规划行政主管部门的同意，签订变更协议或者重新签订出让合同，并相应调整土地使用权出让金；两方同意互不替代，变更协议与重新签订并列任一即可。"
     scopeNote := "只核第44条改变土地用途的同意、合同调整与出让金调整要求；受让人、改变约定用途、原出让方同意、规划主管部门同意、变更协议、重新签订、相应调整出让金逐项独立入参，调整数额不在本结论内。"
     externalFacts := ["主体是否为受让人", "是否改变原土地使用权出让合同约定的土地用途", "是否取得原出让方的同意", "是否取得市、县人民政府城市规划行政主管部门的同意", "是否签订土地使用权出让合同变更协议", "是否重新签订土地使用权出让合同", "是否相应调整土地使用权出让金"] },
   fun isTransferee changesAgreedUse grantorConsent planningConsent amendmentAgreement newGrantContract premiumAdjusted => (((((isTransferee.and changesAgreedUse).and grantorConsent).and planningConsent).and (amendmentAgreement.or newGrantContract)).and premiumAdjusted)⟩

theorem article44_established :
    article44.expected .established .established .established .established .established .established .established = .established := by
  decide

theorem article44_gates :
    article44.expected .undetermined .established .established .established .established .established .established = .undetermined ∧ article44.expected .negated .established .established .established .established .established .established = .negated ∧ article44.expected .established .undetermined .established .established .established .established .established = .undetermined ∧ article44.expected .established .negated .established .established .established .established .established = .negated ∧ article44.expected .established .established .undetermined .established .established .established .established = .undetermined ∧ article44.expected .established .established .negated .established .established .established .established = .negated ∧ article44.expected .established .established .established .undetermined .established .established .established = .undetermined ∧ article44.expected .established .established .established .negated .established .established .established = .negated ∧ article44.expected .established .established .established .established .undetermined .established .established = .established ∧ article44.expected .established .established .established .established .negated .established .established = .established ∧ article44.expected .established .established .established .established .established .undetermined .established = .established ∧ article44.expected .established .established .established .established .established .negated .established = .established := by
  decide

theorem article44_characterization
    (isTransferee changesAgreedUse grantorConsent planningConsent amendmentAgreement newGrantContract premiumAdjusted : FactStatus) :
    (article44.expected isTransferee changesAgreedUse grantorConsent planningConsent amendmentAgreement newGrantContract premiumAdjusted = .established) ↔
      (((((isTransferee = .established ∧ changesAgreedUse = .established) ∧ grantorConsent = .established) ∧ planningConsent = .established) ∧ (amendmentAgreement = .established ∨ newGrantContract = .established)) ∧ premiumAdjusted = .established) := by
  simp [article44, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff]

@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 46, "1"⟩, "商品房预售的，商品房预购人将购买的未竣工的预售商品房再行转让的问题，由国务院规定。"⟩
     methods := [.literal]
     conclusion := "商品房预售中，预购人将购买的未竣工的预售商品房再行转让时，该问题落入由国务院规定的范围；预售、预购人、未竣工与再行转让四项同时确立才触发。"
     scopeNote := "只核第46条再行转让问题由国务院规定的转致触发；国务院具体规定的内容、再行转让的效力与登记不在本结论内，未触发不编码为禁止再行转让。"
     externalFacts := ["是否商品房预售", "转让者是否为商品房预购人", "预售商品房是否未竣工", "是否将购买的预售商品房再行转让"] },
   fun presale isBuyer unfinished retransfers => (((presale.and isBuyer).and unfinished).and retransfers)⟩

theorem article46_established :
    article46.expected .established .established .established .established = .established := by
  decide

theorem article46_gates :
    article46.expected .undetermined .established .established .established = .undetermined ∧ article46.expected .negated .established .established .established = .negated ∧ article46.expected .established .undetermined .established .established = .undetermined ∧ article46.expected .established .negated .established .established = .negated ∧ article46.expected .established .established .undetermined .established = .undetermined ∧ article46.expected .established .established .negated .established = .negated ∧ article46.expected .established .established .established .undetermined = .undetermined ∧ article46.expected .established .established .established .negated = .negated := by
  decide

theorem article46_characterization
    (presale isBuyer unfinished retransfers : FactStatus) :
    (article46.expected presale isBuyer unfinished retransfers = .established) ↔
      (((presale = .established ∧ isBuyer = .established) ∧ unfinished = .established) ∧ retransfers = .established) := by
  simp [article46, factStatus_and_established_iff, and_assoc]

@[legal_model] def article47Definition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 47, "1"⟩, "房地产抵押，是指抵押人以其合法的房地产以不转移占有的方式向抵押权人提供债务履行担保的行为。"⟩
     methods := [.literal]
     conclusion := "抵押人以其合法的房地产以不转移占有的方式向抵押权人提供债务履行担保时，落入本条房地产抵押的定义；合法、不转移占有与提供担保互不替代。"
     scopeNote := "只核第47条房地产抵押的定义要件；抵押人、房地产合法、不转移占有、向抵押权人提供债务履行担保逐项独立入参，抵押权设立与登记效力不在本结论内。"
     externalFacts := ["主体是否为抵押人", "房地产是否合法", "是否以不转移占有的方式", "是否向抵押权人提供债务履行担保"] },
   fun isMortgagor lawfulRealEstate nonTransferPossession providesGuarantee => (((isMortgagor.and lawfulRealEstate).and nonTransferPossession).and providesGuarantee)⟩

theorem article47Definition_established :
    article47Definition.expected .established .established .established .established = .established := by
  decide

theorem article47Definition_gates :
    article47Definition.expected .undetermined .established .established .established = .undetermined ∧ article47Definition.expected .negated .established .established .established = .negated ∧ article47Definition.expected .established .undetermined .established .established = .undetermined ∧ article47Definition.expected .established .negated .established .established = .negated ∧ article47Definition.expected .established .established .undetermined .established = .undetermined ∧ article47Definition.expected .established .established .negated .established = .negated ∧ article47Definition.expected .established .established .established .undetermined = .undetermined ∧ article47Definition.expected .established .established .established .negated = .negated := by
  decide

theorem article47Definition_characterization
    (isMortgagor lawfulRealEstate nonTransferPossession providesGuarantee : FactStatus) :
    (article47Definition.expected isMortgagor lawfulRealEstate nonTransferPossession providesGuarantee = .established) ↔
      (((isMortgagor = .established ∧ lawfulRealEstate = .established) ∧ nonTransferPossession = .established) ∧ providesGuarantee = .established) := by
  simp [article47Definition, factStatus_and_established_iff, and_assoc]

@[legal_model] def article47Priority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 47, "1"⟩, "债务人不履行债务时，抵押权人有权依法以抵押的房地产拍卖所得的价款优先受偿。"⟩
     methods := [.literal]
     conclusion := "债务人不履行债务时，抵押权人依法以抵押的房地产拍卖所得的价款优先受偿的权利触发；债务人未履行、抵押权人主体与依法拍卖价款三项同时确立才触发。"
     scopeNote := "只核第47条优先受偿权利的触发条件；债务人不履行债务、主体为抵押权人、价款为依法拍卖抵押房地产所得逐项独立入参，受偿顺位与不足清偿部分不在本结论内。"
     externalFacts := ["债务人是否不履行债务", "主体是否为抵押权人", "价款是否为依法拍卖抵押的房地产所得"] },
   fun debtorDefaults isMortgagee lawfulAuctionProceeds => ((debtorDefaults.and isMortgagee).and lawfulAuctionProceeds)⟩

theorem article47Priority_established :
    article47Priority.expected .established .established .established = .established := by
  decide

theorem article47Priority_gates :
    article47Priority.expected .undetermined .established .established = .undetermined ∧ article47Priority.expected .negated .established .established = .negated ∧ article47Priority.expected .established .undetermined .established = .undetermined ∧ article47Priority.expected .established .negated .established = .negated ∧ article47Priority.expected .established .established .undetermined = .undetermined ∧ article47Priority.expected .established .established .negated = .negated := by
  decide

theorem article47Priority_characterization
    (debtorDefaults isMortgagee lawfulAuctionProceeds : FactStatus) :
    (article47Priority.expected debtorDefaults isMortgagee lawfulAuctionProceeds = .established) ↔
      ((debtorDefaults = .established ∧ isMortgagee = .established) ∧ lawfulAuctionProceeds = .established) := by
  simp [article47Priority, factStatus_and_established_iff, and_assoc]

@[legal_model] def article48Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 48, "1"⟩, "依法取得的房屋所有权连同该房屋占用范围内的土地使用权，可以设定抵押权。"⟩
     methods := [.literal]
     conclusion := "依法取得的房屋所有权连同该房屋占用范围内的土地使用权一并作为抵押财产时，落入本款可以设定抵押权的范围；房屋所有权与占用范围内土地使用权须连同，缺一不触发本款许可。"
     scopeNote := "只核第48条第1款可以设定抵押权的财产范围；「可以」不编码为必须设定，依法取得、房屋所有权、占用范围内土地使用权连同逐项独立入参。"
     externalFacts := ["是否依法取得", "是否房屋所有权", "是否连同该房屋占用范围内的土地使用权"] },
   fun lawfullyObtained houseOwnership landWithinHouse => ((lawfullyObtained.and houseOwnership).and landWithinHouse)⟩

theorem article48Para1_established :
    article48Para1.expected .established .established .established = .established := by
  decide

theorem article48Para1_gates :
    article48Para1.expected .undetermined .established .established = .undetermined ∧ article48Para1.expected .negated .established .established = .negated ∧ article48Para1.expected .established .undetermined .established = .undetermined ∧ article48Para1.expected .established .negated .established = .negated ∧ article48Para1.expected .established .established .undetermined = .undetermined ∧ article48Para1.expected .established .established .negated = .negated := by
  decide

theorem article48Para1_characterization
    (lawfullyObtained houseOwnership landWithinHouse : FactStatus) :
    (article48Para1.expected lawfullyObtained houseOwnership landWithinHouse = .established) ↔
      ((lawfullyObtained = .established ∧ houseOwnership = .established) ∧ landWithinHouse = .established) := by
  simp [article48Para1, factStatus_and_established_iff, and_assoc]

@[legal_model] def article48Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 48, "2"⟩, "以出让方式取得的土地使用权，可以设定抵押权。"⟩
     methods := [.literal]
     conclusion := "土地使用权以出让方式取得时，落入本款可以设定抵押权的范围；以划拨方式取得的土地使用权不由本款触发，其拍卖价款处理见第51条模型。"
     scopeNote := "只核第48条第2款以出让方式取得的土地使用权可以设定抵押权；「可以」不编码为必须设定，取得方式的认定为外部事实。"
     externalFacts := ["财产是否为土地使用权", "是否以出让方式取得"] },
   fun landUseRight obtainedByGrant => (landUseRight.and obtainedByGrant)⟩

theorem article48Para2_established :
    article48Para2.expected .established .established = .established := by
  decide

theorem article48Para2_gates :
    article48Para2.expected .undetermined .established = .undetermined ∧ article48Para2.expected .negated .established = .negated ∧ article48Para2.expected .established .undetermined = .undetermined ∧ article48Para2.expected .established .negated = .negated := by
  decide

theorem article48Para2_characterization
    (landUseRight obtainedByGrant : FactStatus) :
    (article48Para2.expected landUseRight obtainedByGrant = .established) ↔
      (landUseRight = .established ∧ obtainedByGrant = .established) := by
  simp [article48Para2, factStatus_and_established_iff]

@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 49, "1"⟩, "房地产抵押，应当凭土地使用权证书、房屋所有权证书办理。"⟩
     methods := [.literal]
     conclusion := "办理房地产抵押时，凭土地使用权证书与房屋所有权证书两证办理才满足本条要求；两证互不替代，任一未定保留未定。"
     scopeNote := "只核第49条凭两证办理抵押的要求；土地使用权证书、房屋所有权证书逐项独立入参，证书真伪与登记机关审查不在本结论内。"
     externalFacts := ["是否办理房地产抵押", "是否凭土地使用权证书", "是否凭房屋所有权证书"] },
   fun realEstateMortgage landCertificate houseCertificate => ((realEstateMortgage.and landCertificate).and houseCertificate)⟩

theorem article49_established :
    article49.expected .established .established .established = .established := by
  decide

theorem article49_gates :
    article49.expected .undetermined .established .established = .undetermined ∧ article49.expected .negated .established .established = .negated ∧ article49.expected .established .undetermined .established = .undetermined ∧ article49.expected .established .negated .established = .negated ∧ article49.expected .established .established .undetermined = .undetermined ∧ article49.expected .established .established .negated = .negated := by
  decide

theorem article49_characterization
    (realEstateMortgage landCertificate houseCertificate : FactStatus) :
    (article49.expected realEstateMortgage landCertificate houseCertificate = .established) ↔
      ((realEstateMortgage = .established ∧ landCertificate = .established) ∧ houseCertificate = .established) := by
  simp [article49, factStatus_and_established_iff, and_assoc]

@[legal_model] def article50 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 50, "1"⟩, "房地产抵押，抵押人和抵押权人应当签订书面抵押合同。"⟩
     methods := [.literal]
     conclusion := "房地产抵押中，抵押人与抵押权人签订书面抵押合同时满足本条要求；双方主体与书面形式互不替代。"
     scopeNote := "只核第50条书面抵押合同的签订要求；抵押人、抵押权人、书面合同逐项独立入参，合同内容与效力不在本结论内。"
     externalFacts := ["是否房地产抵押", "签约方是否包括抵押人", "签约方是否包括抵押权人", "是否签订书面抵押合同"] },
   fun realEstateMortgage mortgagorParty mortgageeParty writtenContract => (((realEstateMortgage.and mortgagorParty).and mortgageeParty).and writtenContract)⟩

theorem article50_established :
    article50.expected .established .established .established .established = .established := by
  decide

theorem article50_gates :
    article50.expected .undetermined .established .established .established = .undetermined ∧ article50.expected .negated .established .established .established = .negated ∧ article50.expected .established .undetermined .established .established = .undetermined ∧ article50.expected .established .negated .established .established = .negated ∧ article50.expected .established .established .undetermined .established = .undetermined ∧ article50.expected .established .established .negated .established = .negated ∧ article50.expected .established .established .established .undetermined = .undetermined ∧ article50.expected .established .established .established .negated = .negated := by
  decide

theorem article50_characterization
    (realEstateMortgage mortgagorParty mortgageeParty writtenContract : FactStatus) :
    (article50.expected realEstateMortgage mortgagorParty mortgageeParty writtenContract = .established) ↔
      (((realEstateMortgage = .established ∧ mortgagorParty = .established) ∧ mortgageeParty = .established) ∧ writtenContract = .established) := by
  simp [article50, factStatus_and_established_iff, and_assoc]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 53, "1"⟩, "房屋租赁，是指房屋所有权人作为出租人将其房屋出租给承租人使用，由承租人向出租人支付租金的行为。"⟩
     methods := [.literal]
     conclusion := "房屋所有权人作为出租人将其房屋出租给承租人使用、由承租人向出租人支付租金时，落入本条房屋租赁的定义；出租人主体、出租使用与支付租金互不替代。"
     scopeNote := "只核第53条房屋租赁的定义要件；房屋所有权人作为出租人、出租给承租人使用、承租人支付租金逐项独立入参，租赁合同效力与登记备案（第54条）不在本结论内。"
     externalFacts := ["是否房屋所有权人作为出租人", "是否将其房屋出租给承租人使用", "是否由承租人向出租人支付租金"] },
   fun ownerAsLessor leasedForUse lesseePaysRent => ((ownerAsLessor.and leasedForUse).and lesseePaysRent)⟩

theorem article53_established :
    article53.expected .established .established .established = .established := by
  decide

theorem article53_gates :
    article53.expected .undetermined .established .established = .undetermined ∧ article53.expected .negated .established .established = .negated ∧ article53.expected .established .undetermined .established = .undetermined ∧ article53.expected .established .negated .established = .negated ∧ article53.expected .established .established .undetermined = .undetermined ∧ article53.expected .established .established .negated = .negated := by
  decide

theorem article53_characterization
    (ownerAsLessor leasedForUse lesseePaysRent : FactStatus) :
    (article53.expected ownerAsLessor leasedForUse lesseePaysRent = .established) ↔
      ((ownerAsLessor = .established ∧ leasedForUse = .established) ∧ lesseePaysRent = .established) := by
  simp [article53, factStatus_and_established_iff, and_assoc]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 54, "1"⟩, "房屋租赁，出租人和承租人应当签订书面租赁合同，约定租赁期限、租赁用途、租赁价格、修缮责任等条款，以及双方的其他权利和义务，并向房产管理部门登记备案。"⟩
     methods := [.literal]
     conclusion := "房屋租赁中，出租人与承租人签订书面租赁合同，约定租赁期限、租赁用途、租赁价格、修缮责任等条款以及双方的其他权利和义务，并向房产管理部门登记备案时，满足本条要求；明示四类条款、其他权利义务与登记备案互不替代。"
     scopeNote := "只核第54条书面租赁合同与登记备案要求的满足条件；「等条款」为开放列举，明示四类齐备不编码为条款已经穷尽，登记备案缺口的效力不在本结论内。"
     externalFacts := ["是否房屋租赁", "出租人和承租人是否签订书面租赁合同", "是否约定租赁期限", "是否约定租赁用途", "是否约定租赁价格", "是否约定修缮责任", "是否约定双方的其他权利和义务", "是否向房产管理部门登记备案"] },
   fun houseLease writtenLease termClause useClause priceClause repairClause otherRightsDuties filedWithHousingAuthority => (((((((houseLease.and writtenLease).and termClause).and useClause).and priceClause).and repairClause).and otherRightsDuties).and filedWithHousingAuthority)⟩

theorem article54_established :
    article54.expected .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article54_gates :
    article54.expected .undetermined .established .established .established .established .established .established .established = .undetermined ∧ article54.expected .negated .established .established .established .established .established .established .established = .negated ∧ article54.expected .established .undetermined .established .established .established .established .established .established = .undetermined ∧ article54.expected .established .negated .established .established .established .established .established .established = .negated ∧ article54.expected .established .established .undetermined .established .established .established .established .established = .undetermined ∧ article54.expected .established .established .negated .established .established .established .established .established = .negated ∧ article54.expected .established .established .established .undetermined .established .established .established .established = .undetermined ∧ article54.expected .established .established .established .negated .established .established .established .established = .negated ∧ article54.expected .established .established .established .established .undetermined .established .established .established = .undetermined ∧ article54.expected .established .established .established .established .negated .established .established .established = .negated ∧ article54.expected .established .established .established .established .established .undetermined .established .established = .undetermined ∧ article54.expected .established .established .established .established .established .negated .established .established = .negated := by
  decide

theorem article54_characterization
    (houseLease writtenLease termClause useClause priceClause repairClause otherRightsDuties filedWithHousingAuthority : FactStatus) :
    (article54.expected houseLease writtenLease termClause useClause priceClause repairClause otherRightsDuties filedWithHousingAuthority = .established) ↔
      (((((((houseLease = .established ∧ writtenLease = .established) ∧ termClause = .established) ∧ useClause = .established) ∧ priceClause = .established) ∧ repairClause = .established) ∧ otherRightsDuties = .established) ∧ filedWithHousingAuthority = .established) := by
  simp [article54, factStatus_and_established_iff, and_assoc]

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 55, "1"⟩, "住宅用房的租赁，应当执行国家和房屋所在城市人民政府规定的租赁政策。"⟩
     methods := [.literal]
     conclusion := "住宅用房租赁执行国家和房屋所在城市人民政府规定的租赁政策触发第一项要求；租用房屋从事生产或者经营活动、由租赁双方协商议定租金和其他租赁条款触发第二项协商议定，两路分列、住宅政策一路未定不污染生产经营协商一路。"
     scopeNote := "只核第55条住宅租赁政策执行与生产、经营租用协商议定两路，结论依次对应两项；仓库固定镜像本条引文分两段，本模型引文取第一段，第二段「租用房屋从事生产、经营活动的，由租赁双方协商议定租金和其他租赁条款。」以第二项结论编码，租赁政策内容不在本结论内。"
     externalFacts := ["是否住宅用房的租赁", "是否执行国家规定的租赁政策", "是否执行房屋所在城市人民政府规定的租赁政策", "是否租用房屋从事生产活动", "是否租用房屋从事经营活动", "是否由租赁双方协商议定租金", "是否由租赁双方协商议定其他租赁条款"] },
   fun residentialLease nationalPolicy cityPolicy productionUse businessUse negotiatedRent negotiatedOtherTerms => ⟨((residentialLease.and nationalPolicy).and cityPolicy), (((productionUse.or businessUse).and negotiatedRent).and negotiatedOtherTerms)⟩⟩

theorem article55_established :
    (article55.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧ (article55.expected .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article55_gates :
    (article55.expected .undetermined .established .established .established .established .established .established).firstTrigger = .undetermined ∧ (article55.expected .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧ (article55.expected .negated .established .established .established .established .established .established).firstTrigger = .negated ∧ (article55.expected .negated .established .established .established .established .established .established).secondTrigger = .established ∧ (article55.expected .established .undetermined .established .established .established .established .established).firstTrigger = .undetermined ∧ (article55.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧ (article55.expected .established .negated .established .established .established .established .established).firstTrigger = .negated ∧ (article55.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧ (article55.expected .established .established .undetermined .established .established .established .established).firstTrigger = .undetermined ∧ (article55.expected .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧ (article55.expected .established .established .negated .established .established .established .established).firstTrigger = .negated ∧ (article55.expected .established .established .negated .established .established .established .established).secondTrigger = .established ∧ (article55.expected .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧ (article55.expected .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧ (article55.expected .established .established .established .negated .established .established .established).firstTrigger = .established ∧ (article55.expected .established .established .established .negated .established .established .established).secondTrigger = .established ∧ (article55.expected .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧ (article55.expected .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧ (article55.expected .established .established .established .established .negated .established .established).firstTrigger = .established ∧ (article55.expected .established .established .established .established .negated .established .established).secondTrigger = .established ∧ (article55.expected .established .established .established .established .established .undetermined .established).firstTrigger = .established ∧ (article55.expected .established .established .established .established .established .undetermined .established).secondTrigger = .undetermined ∧ (article55.expected .established .established .established .established .established .negated .established).firstTrigger = .established ∧ (article55.expected .established .established .established .established .established .negated .established).secondTrigger = .negated := by
  decide

theorem article55_characterization
    (residentialLease nationalPolicy cityPolicy productionUse businessUse negotiatedRent negotiatedOtherTerms : FactStatus) :
    ((article55.expected residentialLease nationalPolicy cityPolicy productionUse businessUse negotiatedRent negotiatedOtherTerms).firstTrigger = .established ∧ (article55.expected residentialLease nationalPolicy cityPolicy productionUse businessUse negotiatedRent negotiatedOtherTerms).secondTrigger = .established) ↔
      ((residentialLease = .established ∧ nationalPolicy = .established) ∧ cityPolicy = .established) ∧ (((productionUse = .established ∨ businessUse = .established) ∧ negotiatedRent = .established) ∧ negotiatedOtherTerms = .established) := by
  simp [article55, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 56, "1"⟩, "以营利为目的，房屋所有权人将以划拨方式取得使用权的国有土地上建成的房屋出租的，应当将租金中所含土地收益上缴国家。"⟩
     methods := [.literal]
     conclusion := "以营利为目的，房屋所有权人将以划拨方式取得使用权的国有土地上建成的房屋出租时，应当将租金中所含土地收益上缴国家；营利目的、划拨国有土地上建成房屋、出租三项同时确立才触发。"
     scopeNote := "只核第56条租金中所含土地收益上缴国家的触发；仓库固定镜像本条后段为「具体办法由国务院规定。」，具体办法内容与土地收益核定不在本结论内，非营利出租不由本条触发、不编码为免缴的一般结论。"
     externalFacts := ["是否以营利为目的", "房屋所有权人是否出租房屋", "房屋是否在以划拨方式取得使用权的国有土地上建成"] },
   fun forProfit ownerRents allocatedStateLandHouse => ((forProfit.and ownerRents).and allocatedStateLandHouse)⟩

theorem article56_established :
    article56.expected .established .established .established = .established := by
  decide

theorem article56_gates :
    article56.expected .undetermined .established .established = .undetermined ∧ article56.expected .negated .established .established = .negated ∧ article56.expected .established .undetermined .established = .undetermined ∧ article56.expected .established .negated .established = .negated ∧ article56.expected .established .established .undetermined = .undetermined ∧ article56.expected .established .established .negated = .negated := by
  decide

theorem article56_characterization
    (forProfit ownerRents allocatedStateLandHouse : FactStatus) :
    (article56.expected forProfit ownerRents allocatedStateLandHouse = .established) ↔
      ((forProfit = .established ∧ ownerRents = .established) ∧ allocatedStateLandHouse = .established) := by
  simp [article56, factStatus_and_established_iff, and_assoc]

@[legal_model] def article57 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 57, "1"⟩, "房地产中介服务机构包括房地产咨询机构、房地产价格评估机构、房地产经纪机构等。"⟩
     methods := [.literal]
     conclusion := "机构为房地产咨询机构、房地产价格评估机构、房地产经纪机构或者其他房地产中介服务机构之一时，落入本条房地产中介服务机构的范围；三类明示机构与「等」所涵盖的其他机构并列独立入参。"
     scopeNote := "只核第57条房地产中介服务机构的范围列举；「等」的开放范围待法学复核，三类明示机构齐备不编码为范围已经穷尽，设立条件（第58条）不在本结论内。"
     externalFacts := ["是否房地产咨询机构", "是否房地产价格评估机构", "是否房地产经纪机构", "是否其他房地产中介服务机构"] },
   fun consultingAgency appraisalAgency brokerageAgency otherIntermediary => (((consultingAgency.or appraisalAgency).or brokerageAgency).or otherIntermediary)⟩

theorem article57_established :
    article57.expected .established .established .established .established = .established := by
  decide

theorem article57_gates :
    article57.expected .undetermined .established .established .established = .established ∧ article57.expected .negated .established .established .established = .established ∧ article57.expected .established .undetermined .established .established = .established ∧ article57.expected .established .negated .established .established = .established ∧ article57.expected .established .established .undetermined .established = .established ∧ article57.expected .established .established .negated .established = .established ∧ article57.expected .established .established .established .undetermined = .established ∧ article57.expected .established .established .established .negated = .established := by
  decide

theorem article57_characterization
    (consultingAgency appraisalAgency brokerageAgency otherIntermediary : FactStatus) :
    (article57.expected consultingAgency appraisalAgency brokerageAgency otherIntermediary = .established) ↔
      (((consultingAgency = .established ∨ appraisalAgency = .established) ∨ brokerageAgency = .established) ∨ otherIntermediary = .established) := by
  simp [article57, factStatus_or_established_iff, or_assoc]

@[legal_model] def article58Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 58, "2"⟩, "设立房地产中介服务机构，应当向工商行政管理部门申请设立登记，领取营业执照后，方可开业。"⟩
     methods := [.literal]
     conclusion := "设立房地产中介服务机构，向工商行政管理部门申请设立登记并领取营业执照后，方可开业；申请登记与领取营业执照互不替代，未领取不编码为可以开业。"
     scopeNote := "只核第58条第2款设立登记、领取营业执照后方可开业的顺序触发；第58条第1款设立条件镜像引文止于列举前、本专题不建模并披露，登记机关审查不在本结论内。"
     externalFacts := ["是否设立房地产中介服务机构", "是否向工商行政管理部门申请设立登记", "是否领取营业执照"] },
   fun establishesIntermediary appliedRegistration licenceObtained => ((establishesIntermediary.and appliedRegistration).and licenceObtained)⟩

theorem article58Para2_established :
    article58Para2.expected .established .established .established = .established := by
  decide

theorem article58Para2_gates :
    article58Para2.expected .undetermined .established .established = .undetermined ∧ article58Para2.expected .negated .established .established = .negated ∧ article58Para2.expected .established .undetermined .established = .undetermined ∧ article58Para2.expected .established .negated .established = .negated ∧ article58Para2.expected .established .established .undetermined = .undetermined ∧ article58Para2.expected .established .established .negated = .negated := by
  decide

theorem article58Para2_characterization
    (establishesIntermediary appliedRegistration licenceObtained : FactStatus) :
    (article58Para2.expected establishesIntermediary appliedRegistration licenceObtained = .established) ↔
      ((establishesIntermediary = .established ∧ appliedRegistration = .established) ∧ licenceObtained = .established) := by
  simp [article58Para2, factStatus_and_established_iff, and_assoc]

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 64, "1"⟩, "违反本法第十一条、第十二条的规定，擅自批准出让或者擅自出让土地使用权用于房地产开发的，由上级机关或者所在单位给予有关责任人员行政处分"⟩
     methods := [.literal]
     conclusion := "违反本法第十一条或者第十二条规定，擅自批准出让或者擅自出让土地使用权用于房地产开发时，由上级机关或者所在单位给予有关责任人员行政处分的触发成立；两条违反依据与两种擅自行为并列独立入参，任一分支确立时其余未定不污染。"
     scopeNote := "只核第64条行政处分的触发；仓库固定镜像本条引文止于行政处分，后段构成犯罪依法追究刑事责任不在本结论内，处分档次与有关责任人员的认定为外部事实。"
     externalFacts := ["是否违反本法第十一条的规定", "是否违反本法第十二条的规定", "是否擅自批准出让土地使用权用于房地产开发", "是否擅自出让土地使用权用于房地产开发", "处分主体是否为上级机关或者所在单位"] },
   fun violatesArticle11 violatesArticle12 unauthorizedApproval unauthorizedGrant superiorOrUnit => (((violatesArticle11.or violatesArticle12).and (unauthorizedApproval.or unauthorizedGrant)).and superiorOrUnit)⟩

theorem article64_established :
    article64.expected .established .established .established .established .established = .established := by
  decide

theorem article64_gates :
    article64.expected .undetermined .established .established .established .established = .established ∧ article64.expected .negated .established .established .established .established = .established ∧ article64.expected .established .undetermined .established .established .established = .established ∧ article64.expected .established .negated .established .established .established = .established ∧ article64.expected .established .established .undetermined .established .established = .established ∧ article64.expected .established .established .negated .established .established = .established ∧ article64.expected .established .established .established .undetermined .established = .established ∧ article64.expected .established .established .established .negated .established = .established ∧ article64.expected .established .established .established .established .undetermined = .undetermined ∧ article64.expected .established .established .established .established .negated = .negated := by
  decide

theorem article64_characterization
    (violatesArticle11 violatesArticle12 unauthorizedApproval unauthorizedGrant superiorOrUnit : FactStatus) :
    (article64.expected violatesArticle11 violatesArticle12 unauthorizedApproval unauthorizedGrant superiorOrUnit = .established) ↔
      (((violatesArticle11 = .established ∨ violatesArticle12 = .established) ∧ (unauthorizedApproval = .established ∨ unauthorizedGrant = .established)) ∧ superiorOrUnit = .established) := by
  simp [article64, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff]

@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 65, "1"⟩, "违反本法第三十条的规定，未取得营业执照擅自从事房地产开发业务的，由县级以上人民政府工商行政管理部门责令停止房地产开发业务活动，没收违法所得，可以并处罚款"⟩
     methods := [.literal]
     conclusion := "违反本法第三十条规定、未取得营业执照擅自从事房地产开发业务时，责令停止房地产开发业务活动、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核并处罚款权限触发，不编码为必须罚款。"
     scopeNote := "只核第65条三项处置的触发，结论依次为责令停止、没收违法所得、可以并处罚款；仓库固定镜像本条引文无句末标点，罚款数额本条未明示、不在本结论内，违法所得核定为外部事实。"
     externalFacts := ["是否违反本法第三十条的规定", "是否未取得营业执照", "是否擅自从事房地产开发业务"] },
   fun violatesArticle30 noLicence developmentBusiness => ⟨((violatesArticle30.and noLicence).and developmentBusiness), ((violatesArticle30.and noLicence).and developmentBusiness), ((violatesArticle30.and noLicence).and developmentBusiness)⟩⟩

theorem article65_established :
    (article65.expected .established .established .established).firstTrigger = .established ∧ (article65.expected .established .established .established).secondTrigger = .established ∧ (article65.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article65_gates :
    (article65.expected .undetermined .established .established).firstTrigger = .undetermined ∧ (article65.expected .undetermined .established .established).secondTrigger = .undetermined ∧ (article65.expected .undetermined .established .established).thirdTrigger = .undetermined ∧ (article65.expected .negated .established .established).firstTrigger = .negated ∧ (article65.expected .negated .established .established).secondTrigger = .negated ∧ (article65.expected .negated .established .established).thirdTrigger = .negated ∧ (article65.expected .established .undetermined .established).firstTrigger = .undetermined ∧ (article65.expected .established .undetermined .established).secondTrigger = .undetermined ∧ (article65.expected .established .undetermined .established).thirdTrigger = .undetermined ∧ (article65.expected .established .negated .established).firstTrigger = .negated ∧ (article65.expected .established .negated .established).secondTrigger = .negated ∧ (article65.expected .established .negated .established).thirdTrigger = .negated ∧ (article65.expected .established .established .undetermined).firstTrigger = .undetermined ∧ (article65.expected .established .established .undetermined).secondTrigger = .undetermined ∧ (article65.expected .established .established .undetermined).thirdTrigger = .undetermined ∧ (article65.expected .established .established .negated).firstTrigger = .negated ∧ (article65.expected .established .established .negated).secondTrigger = .negated ∧ (article65.expected .established .established .negated).thirdTrigger = .negated := by
  decide

theorem article65_characterization
    (violatesArticle30 noLicence developmentBusiness : FactStatus) :
    ((article65.expected violatesArticle30 noLicence developmentBusiness).firstTrigger = .established ∧ (article65.expected violatesArticle30 noLicence developmentBusiness).secondTrigger = .established ∧ (article65.expected violatesArticle30 noLicence developmentBusiness).thirdTrigger = .established) ↔
      ((violatesArticle30 = .established ∧ noLicence = .established) ∧ developmentBusiness = .established) ∧ ((violatesArticle30 = .established ∧ noLicence = .established) ∧ developmentBusiness = .established) ∧ ((violatesArticle30 = .established ∧ noLicence = .established) ∧ developmentBusiness = .established) := by
  simp [article65, factStatus_and_established_iff, and_assoc]

@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 67, "1"⟩, "违反本法第四十条第一款的规定转让房地产的，由县级以上人民政府土地管理部门责令缴纳土地使用权出让金，没收违法所得，可以并处罚款"⟩
     methods := [.literal]
     conclusion := "违反本法第四十条第一款规定转让房地产时，责令缴纳土地使用权出让金、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核权限触发，不编码为必须罚款。"
     scopeNote := "只核第67条三项处置的触发，结论依次为责令缴纳土地使用权出让金、没收违法所得、可以并处罚款；仓库固定镜像本条引文无句末标点，出让金与罚款数额、违法所得核定不在本结论内。"
     externalFacts := ["是否违反本法第四十条第一款的规定", "是否转让房地产"] },
   fun violatesArticle40Para1 transfersRealEstate => ⟨(violatesArticle40Para1.and transfersRealEstate), (violatesArticle40Para1.and transfersRealEstate), (violatesArticle40Para1.and transfersRealEstate)⟩⟩

theorem article67_established :
    (article67.expected .established .established).firstTrigger = .established ∧ (article67.expected .established .established).secondTrigger = .established ∧ (article67.expected .established .established).thirdTrigger = .established := by
  decide

theorem article67_gates :
    (article67.expected .undetermined .established).firstTrigger = .undetermined ∧ (article67.expected .undetermined .established).secondTrigger = .undetermined ∧ (article67.expected .undetermined .established).thirdTrigger = .undetermined ∧ (article67.expected .negated .established).firstTrigger = .negated ∧ (article67.expected .negated .established).secondTrigger = .negated ∧ (article67.expected .negated .established).thirdTrigger = .negated ∧ (article67.expected .established .undetermined).firstTrigger = .undetermined ∧ (article67.expected .established .undetermined).secondTrigger = .undetermined ∧ (article67.expected .established .undetermined).thirdTrigger = .undetermined ∧ (article67.expected .established .negated).firstTrigger = .negated ∧ (article67.expected .established .negated).secondTrigger = .negated ∧ (article67.expected .established .negated).thirdTrigger = .negated := by
  decide

theorem article67_characterization
    (violatesArticle40Para1 transfersRealEstate : FactStatus) :
    ((article67.expected violatesArticle40Para1 transfersRealEstate).firstTrigger = .established ∧ (article67.expected violatesArticle40Para1 transfersRealEstate).secondTrigger = .established ∧ (article67.expected violatesArticle40Para1 transfersRealEstate).thirdTrigger = .established) ↔
      (violatesArticle40Para1 = .established ∧ transfersRealEstate = .established) ∧ (violatesArticle40Para1 = .established ∧ transfersRealEstate = .established) ∧ (violatesArticle40Para1 = .established ∧ transfersRealEstate = .established) := by
  simp [article67, factStatus_and_established_iff]

@[legal_model] def article69 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 69, "1"⟩, "违反本法第五十八条的规定，未取得营业执照擅自从事房地产中介服务业务的，由县级以上人民政府工商行政管理部门责令停止房地产中介服务业务活动，没收违法所得，可以并处罚款"⟩
     methods := [.literal]
     conclusion := "违反本法第五十八条规定、未取得营业执照擅自从事房地产中介服务业务时，责令停止房地产中介服务业务活动、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核权限触发，不编码为必须罚款。"
     scopeNote := "只核第69条三项处置的触发，结论依次为责令停止、没收违法所得、可以并处罚款；仓库固定镜像本条引文无句末标点，罚款数额本条未明示、不在本结论内，违法所得核定为外部事实。"
     externalFacts := ["是否违反本法第五十八条的规定", "是否未取得营业执照", "是否擅自从事房地产中介服务业务"] },
   fun violatesArticle58 noLicence intermediaryBusiness => ⟨((violatesArticle58.and noLicence).and intermediaryBusiness), ((violatesArticle58.and noLicence).and intermediaryBusiness), ((violatesArticle58.and noLicence).and intermediaryBusiness)⟩⟩

theorem article69_established :
    (article69.expected .established .established .established).firstTrigger = .established ∧ (article69.expected .established .established .established).secondTrigger = .established ∧ (article69.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article69_gates :
    (article69.expected .undetermined .established .established).firstTrigger = .undetermined ∧ (article69.expected .undetermined .established .established).secondTrigger = .undetermined ∧ (article69.expected .undetermined .established .established).thirdTrigger = .undetermined ∧ (article69.expected .negated .established .established).firstTrigger = .negated ∧ (article69.expected .negated .established .established).secondTrigger = .negated ∧ (article69.expected .negated .established .established).thirdTrigger = .negated ∧ (article69.expected .established .undetermined .established).firstTrigger = .undetermined ∧ (article69.expected .established .undetermined .established).secondTrigger = .undetermined ∧ (article69.expected .established .undetermined .established).thirdTrigger = .undetermined ∧ (article69.expected .established .negated .established).firstTrigger = .negated ∧ (article69.expected .established .negated .established).secondTrigger = .negated ∧ (article69.expected .established .negated .established).thirdTrigger = .negated ∧ (article69.expected .established .established .undetermined).firstTrigger = .undetermined ∧ (article69.expected .established .established .undetermined).secondTrigger = .undetermined ∧ (article69.expected .established .established .undetermined).thirdTrigger = .undetermined ∧ (article69.expected .established .established .negated).firstTrigger = .negated ∧ (article69.expected .established .established .negated).secondTrigger = .negated ∧ (article69.expected .established .established .negated).thirdTrigger = .negated := by
  decide

theorem article69_characterization
    (violatesArticle58 noLicence intermediaryBusiness : FactStatus) :
    ((article69.expected violatesArticle58 noLicence intermediaryBusiness).firstTrigger = .established ∧ (article69.expected violatesArticle58 noLicence intermediaryBusiness).secondTrigger = .established ∧ (article69.expected violatesArticle58 noLicence intermediaryBusiness).thirdTrigger = .established) ↔
      ((violatesArticle58 = .established ∧ noLicence = .established) ∧ intermediaryBusiness = .established) ∧ ((violatesArticle58 = .established ∧ noLicence = .established) ∧ intermediaryBusiness = .established) ∧ ((violatesArticle58 = .established ∧ noLicence = .established) ∧ intermediaryBusiness = .established) := by
  simp [article69, factStatus_and_established_iff, and_assoc]

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 70, "1"⟩, "没有法律、法规的依据，向房地产开发企业收费的，上级机关应当责令退回所收取的钱款"⟩
     methods := [.literal]
     conclusion := "没有法律、法规依据向房地产开发企业收费时，上级机关责令退回所收取钱款触发第一项；情节严重另触发由上级机关或者所在单位给予直接责任人员行政处分第二项，情节严重未定不污染退回一路。"
     scopeNote := "只核第70条责令退回与情节严重行政处分两项，结论依次对应两项；仓库固定镜像本条引文分两段，本模型引文取第一段，第二段「情节严重的，由上级机关或者所在单位给予直接责任人员行政处分」的处分以第二项结论编码，情节严重的认定为外部事实。"
     externalFacts := ["收费是否没有法律、法规的依据", "是否向房地产开发企业收费", "是否情节严重"] },
   fun noLegalBasis chargesDeveloper seriousCircumstances => ⟨(noLegalBasis.and chargesDeveloper), ((noLegalBasis.and chargesDeveloper).and seriousCircumstances)⟩⟩

theorem article70_established :
    (article70.expected .established .established .established).firstTrigger = .established ∧ (article70.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article70_gates :
    (article70.expected .undetermined .established .established).firstTrigger = .undetermined ∧ (article70.expected .undetermined .established .established).secondTrigger = .undetermined ∧ (article70.expected .negated .established .established).firstTrigger = .negated ∧ (article70.expected .negated .established .established).secondTrigger = .negated ∧ (article70.expected .established .undetermined .established).firstTrigger = .undetermined ∧ (article70.expected .established .undetermined .established).secondTrigger = .undetermined ∧ (article70.expected .established .negated .established).firstTrigger = .negated ∧ (article70.expected .established .negated .established).secondTrigger = .negated ∧ (article70.expected .established .established .undetermined).firstTrigger = .established ∧ (article70.expected .established .established .undetermined).secondTrigger = .undetermined ∧ (article70.expected .established .established .negated).firstTrigger = .established ∧ (article70.expected .established .established .negated).secondTrigger = .negated := by
  decide

theorem article70_characterization
    (noLegalBasis chargesDeveloper seriousCircumstances : FactStatus) :
    ((article70.expected noLegalBasis chargesDeveloper seriousCircumstances).firstTrigger = .established ∧ (article70.expected noLegalBasis chargesDeveloper seriousCircumstances).secondTrigger = .established) ↔
      (noLegalBasis = .established ∧ chargesDeveloper = .established) ∧ ((noLegalBasis = .established ∧ chargesDeveloper = .established) ∧ seriousCircumstances = .established) := by
  simp [article70, factStatus_and_established_iff, and_assoc]

@[legal_model] def article71Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 71, "1"⟩, "房产管理部门、土地管理部门工作人员玩忽职守、滥用职权，构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "房产管理部门或者土地管理部门工作人员玩忽职守或者滥用职权并构成犯罪时，依法追究刑事责任触发第一项；不构成犯罪时给予行政处分触发第二项，两路以构成犯罪与否分流、互不替代。"
     scopeNote := "只核第71条第1款刑事与行政处分两路触发，结论依次对应两项；仓库固定镜像本款引文分两段，本模型引文取第一段，第二段「不构成犯罪的，给予行政处分」以第二项结论编码，构成犯罪与不构成犯罪逐项独立入参、矛盾组合的审查为外部事实，罪名刑罚与处分档次不在本结论内。"
     externalFacts := ["主体是否为房产管理部门工作人员", "主体是否为土地管理部门工作人员", "是否玩忽职守", "是否滥用职权", "是否构成犯罪", "是否不构成犯罪"] },
   fun housingStaff landStaff neglectDuty abusePower constitutesCrime notCrime => ⟨(((housingStaff.or landStaff).and (neglectDuty.or abusePower)).and constitutesCrime), (((housingStaff.or landStaff).and (neglectDuty.or abusePower)).and notCrime)⟩⟩

theorem article71Para1_established :
    (article71Para1.expected .established .established .established .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article71Para1_gates :
    (article71Para1.expected .undetermined .established .established .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .undetermined .established .established .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .negated .established .established .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .negated .established .established .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .undetermined .established .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .undetermined .established .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .negated .established .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .negated .established .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .undetermined .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .established .undetermined .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .negated .established .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .established .negated .established .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .established .undetermined .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .established .established .undetermined .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .established .negated .established .established).firstTrigger = .established ∧ (article71Para1.expected .established .established .established .negated .established .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .established .established .undetermined .established).firstTrigger = .undetermined ∧ (article71Para1.expected .established .established .established .established .undetermined .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .established .established .negated .established).firstTrigger = .negated ∧ (article71Para1.expected .established .established .established .established .negated .established).secondTrigger = .established ∧ (article71Para1.expected .established .established .established .established .established .undetermined).firstTrigger = .established ∧ (article71Para1.expected .established .established .established .established .established .undetermined).secondTrigger = .undetermined ∧ (article71Para1.expected .established .established .established .established .established .negated).firstTrigger = .established ∧ (article71Para1.expected .established .established .established .established .established .negated).secondTrigger = .negated := by
  decide

theorem article71Para1_characterization
    (housingStaff landStaff neglectDuty abusePower constitutesCrime notCrime : FactStatus) :
    ((article71Para1.expected housingStaff landStaff neglectDuty abusePower constitutesCrime notCrime).firstTrigger = .established ∧ (article71Para1.expected housingStaff landStaff neglectDuty abusePower constitutesCrime notCrime).secondTrigger = .established) ↔
      (((housingStaff = .established ∨ landStaff = .established) ∧ (neglectDuty = .established ∨ abusePower = .established)) ∧ constitutesCrime = .established) ∧ (((housingStaff = .established ∨ landStaff = .established) ∧ (neglectDuty = .established ∨ abusePower = .established)) ∧ notCrime = .established) := by
  simp [article71Para1, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff]

@[legal_model] def article71Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 71, "2"⟩, "房产管理部门、土地管理部门工作人员利用职务上的便利，索取他人财物，或者非法收受他人财物为他人谋取利益，构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "房产管理部门或者土地管理部门工作人员利用职务上的便利，索取他人财物或者非法收受他人财物为他人谋取利益并构成犯罪时，依法追究刑事责任触发第一项；不构成犯罪时给予行政处分触发第二项，索取与非法收受并列独立入参。"
     scopeNote := "只核第71条第2款刑事与行政处分两路触发，结论依次对应两项；仓库固定镜像本款引文分两段，本模型引文取第一段，第二段「不构成犯罪的，给予行政处分」以第二项结论编码，利用职务便利、索取、非法收受为他人谋取利益逐项独立入参，罪名刑罚与处分档次不在本结论内。"
     externalFacts := ["主体是否为房产管理部门工作人员", "主体是否为土地管理部门工作人员", "是否利用职务上的便利", "是否索取他人财物", "是否非法收受他人财物为他人谋取利益", "是否构成犯罪", "是否不构成犯罪"] },
   fun housingStaff landStaff usesPosition solicitsProperty illegallyAcceptsForBenefit constitutesCrime notCrime => ⟨((((housingStaff.or landStaff).and usesPosition).and (solicitsProperty.or illegallyAcceptsForBenefit)).and constitutesCrime), ((((housingStaff.or landStaff).and usesPosition).and (solicitsProperty.or illegallyAcceptsForBenefit)).and notCrime)⟩⟩

theorem article71Para2_established :
    (article71Para2.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article71Para2_gates :
    (article71Para2.expected .undetermined .established .established .established .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .negated .established .established .established .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .negated .established .established .established .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .negated .established .established .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .undetermined .established .established .established .established).firstTrigger = .undetermined ∧ (article71Para2.expected .established .established .undetermined .established .established .established .established).secondTrigger = .undetermined ∧ (article71Para2.expected .established .established .negated .established .established .established .established).firstTrigger = .negated ∧ (article71Para2.expected .established .established .negated .established .established .established .established).secondTrigger = .negated ∧ (article71Para2.expected .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .established .negated .established .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .established .established .negated .established .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .established .established .negated .established .established).firstTrigger = .established ∧ (article71Para2.expected .established .established .established .established .negated .established .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .established .established .established .undetermined .established).firstTrigger = .undetermined ∧ (article71Para2.expected .established .established .established .established .established .undetermined .established).secondTrigger = .established ∧ (article71Para2.expected .established .established .established .established .established .negated .established).firstTrigger = .negated ∧ (article71Para2.expected .established .established .established .established .established .negated .established).secondTrigger = .established := by
  decide

theorem article71Para2_characterization
    (housingStaff landStaff usesPosition solicitsProperty illegallyAcceptsForBenefit constitutesCrime notCrime : FactStatus) :
    ((article71Para2.expected housingStaff landStaff usesPosition solicitsProperty illegallyAcceptsForBenefit constitutesCrime notCrime).firstTrigger = .established ∧ (article71Para2.expected housingStaff landStaff usesPosition solicitsProperty illegallyAcceptsForBenefit constitutesCrime notCrime).secondTrigger = .established) ↔
      ((((housingStaff = .established ∨ landStaff = .established) ∧ usesPosition = .established) ∧ (solicitsProperty = .established ∨ illegallyAcceptsForBenefit = .established)) ∧ constitutesCrime = .established) ∧ ((((housingStaff = .established ∨ landStaff = .established) ∧ usesPosition = .established) ∧ (solicitsProperty = .established ∨ illegallyAcceptsForBenefit = .established)) ∧ notCrime = .established) := by
  simp [article71Para2, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_021", "2020-01-01", 72, "1"⟩, "在城市规划区外的国有土地范围内取得房地产开发用地的土地使用权，从事房地产开发、交易活动以及实施房地产管理，参照本法执行。"⟩
     methods := [.literal]
     conclusion := "在城市规划区外的国有土地范围内取得房地产开发用地的土地使用权，从事房地产开发、交易活动或者实施房地产管理时，参照本法执行；开发、交易与管理并列独立入参，参照执行不编码为直接适用本法全部规定。"
     scopeNote := "只核第72条参照本法执行的触发；城市规划区外、国有土地范围、取得房地产开发用地土地使用权、开发、交易、管理逐项独立入参，参照的范围与程度待法学复核。"
     externalFacts := ["是否在城市规划区外", "是否在国有土地范围内", "是否取得房地产开发用地的土地使用权", "是否从事房地产开发", "是否从事房地产交易活动", "是否实施房地产管理"] },
   fun outsidePlanningArea stateLandScope obtainedDevelopmentLand developmentActivity transactionActivity managementActivity => (((outsidePlanningArea.and stateLandScope).and obtainedDevelopmentLand).and ((developmentActivity.or transactionActivity).or managementActivity))⟩

theorem article72_established :
    article72.expected .established .established .established .established .established .established = .established := by
  decide

theorem article72_gates :
    article72.expected .undetermined .established .established .established .established .established = .undetermined ∧ article72.expected .negated .established .established .established .established .established = .negated ∧ article72.expected .established .undetermined .established .established .established .established = .undetermined ∧ article72.expected .established .negated .established .established .established .established = .negated ∧ article72.expected .established .established .undetermined .established .established .established = .undetermined ∧ article72.expected .established .established .negated .established .established .established = .negated ∧ article72.expected .established .established .established .undetermined .established .established = .established ∧ article72.expected .established .established .established .negated .established .established = .established ∧ article72.expected .established .established .established .established .undetermined .established = .established ∧ article72.expected .established .established .established .established .negated .established = .established ∧ article72.expected .established .established .established .established .established .undetermined = .established ∧ article72.expected .established .established .established .established .established .negated = .established := by
  decide

theorem article72_characterization
    (outsidePlanningArea stateLandScope obtainedDevelopmentLand developmentActivity transactionActivity managementActivity : FactStatus) :
    (article72.expected outsidePlanningArea stateLandScope obtainedDevelopmentLand developmentActivity transactionActivity managementActivity = .established) ↔
      (((outsidePlanningArea = .established ∧ stateLandScope = .established) ∧ obtainedDevelopmentLand = .established) ∧ ((developmentActivity = .established ∨ transactionActivity = .established) ∨ managementActivity = .established)) := by
  simp [article72, factStatus_and_established_iff, and_assoc, factStatus_or_established_iff, or_assoc]
