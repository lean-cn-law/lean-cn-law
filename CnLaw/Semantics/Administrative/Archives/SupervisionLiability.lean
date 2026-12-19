import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国档案法》第47、48、49、50、51、52条 · 监督检查要求与法律责任触发

2020年6月20日修订、2021年1月1日施行（版本键 2021-01-01），
全法共53条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S011）。

本专题只核六条：第47条档案主管部门及其工作人员按照法定的
职权和程序开展监督检查工作，做到科学、公正、严格、高效，
不得利用职权牟取利益，不得泄露履职过程中知悉的国家秘密、
商业秘密或者个人隐私；第48条单位或者个人有列举行为之一时，
由县级以上档案主管部门、有关机关对直接负责的主管人员和
其他直接责任人员依法给予处分；第49条利用档案馆的档案有
第四十八条第一项、第二项、第四项违法行为之一的警告与罚款
幅度，档案服务企业在服务过程中有该三项违法行为之一的警告
与罚款幅度，以及有第四十八条第三项、第五项违法行为之一的
警告、没收违法所得、罚款幅度与可以依照第二十二条规定征购
所出卖或者赠送的档案；第50条擅自运送、邮寄、携带或者通过
互联网传输禁止出境的档案或者其复制件出境的没收、阻断传输、
罚款幅度与移交档案主管部门；第51条违反本法规定构成犯罪的
依法追究刑事责任、造成财产损失或者其他损害的依法承担民事
责任；第52条中国人民解放军和中国人民武装警察部队的档案
工作由中央军事委员会依照本法制定管理办法。既有登记
第14、15、21、22、23、25、27、28、29、30、31、32、37、43条
不重证；第53条施行不在本专题内，施行条款不另写本地日期比较。

第48条在仓库固定镜像中引文止于冒号、列举字段截断于第六项
「不按规定归档或者不按期移交档案，被责令改正而拒不」，
第七项缺失；本专题只按镜像完整呈现的第一项至第五项逐项
入参，其余列举行为合并为一项外部事实，不补写截断与缺失的
列举内容。第49条按条文以项号转致第四十八条各该项，不展开
各该项行为内容。

并列主体、并列行为、并列处置逐项独立入参；析取为强克莱尼
语义，任一分支确立时析取即确立，未定只在可能影响结果时
传播、不塌陷为否定、也不污染无关结论。罚款金额以整数分
计，罚款幅度结论只核拟处金额是否落入法定幅度：负金额保留
未定且不污染警告等触发结论，主体类别未定或单位与个人两项
同时确立时幅度结论保留未定。「可以依照本法第二十二条的
规定征购」只核处置条件成立，不编码为必须征购。多项结论
依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.Archives.SupervisionLiability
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

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 5项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuint where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "单位与个人两档罚款幅度确证条件，供罚款幅度结论的刻画证明"]
theorem fineBand_unit_individual_established_iff
    (isUnit isIndividual : FactStatus) (fineCents unitLower unitUpper
      individualLower individualUpper : Int)
    (unitLowerPos : 0 < unitLower) (individualLowerPos : 0 < individualLower) :
    (if fineCents < 0 then FactStatus.undetermined
     else if isUnit = .established ∧ isIndividual = .negated then
       if unitLower ≤ fineCents ∧ fineCents ≤ unitUpper then
         FactStatus.established
       else FactStatus.negated
     else if isIndividual = .established ∧ isUnit = .negated then
       if individualLower ≤ fineCents ∧ fineCents ≤ individualUpper then
         FactStatus.established
       else FactStatus.negated
     else FactStatus.undetermined) = .established ↔
      ((isUnit = .established ∧ isIndividual = .negated ∧
          unitLower ≤ fineCents ∧ fineCents ≤ unitUpper) ∨
        (isIndividual = .established ∧ isUnit = .negated ∧
          individualLower ≤ fineCents ∧ fineCents ≤ individualUpper)) := by
  constructor
  · intro h
    by_cases hneg : fineCents < 0
    · simp [hneg] at h
    by_cases hu : isUnit = .established ∧ isIndividual = .negated
    · by_cases hb : unitLower ≤ fineCents ∧ fineCents ≤ unitUpper
      · exact Or.inl ⟨hu.1, hu.2, hb.1, hb.2⟩
      · simp [hneg, hu, hb] at h
    by_cases hi : isIndividual = .established ∧ isUnit = .negated
    · by_cases hb : individualLower ≤ fineCents ∧
          fineCents ≤ individualUpper
      · exact Or.inr ⟨hi.1, hi.2, hb.1, hb.2⟩
      · simp [hneg, hi, hb] at h
    · simp [hneg, hu, hi] at h
  · intro h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hneg : ¬ fineCents < 0 := fun hlt =>
        absurd (Int.lt_of_lt_of_le hlt (Int.le_of_lt unitLowerPos)) (by
          simp [Int.not_lt.mpr h3])
      simp [hneg, h1, h2, h3, h4]
    · have hneg : ¬ fineCents < 0 := fun hlt =>
        absurd (Int.lt_of_lt_of_le hlt (Int.le_of_lt individualLowerPos)) (by
          simp [Int.not_lt.mpr h3])
      by_cases hu : isUnit = .established ∧ isIndividual = .negated
      · simp [hu.1] at h2
      · simp [hneg, h1, h2, h3, h4]

@[legal_auxiliary "单一主体罚款幅度确证条件，供罚款幅度结论的刻画证明"]
theorem fineBand_single_established_iff
    (subject : FactStatus) (fineCents lower upper : Int)
    (lowerPos : 0 < lower) :
    (if fineCents < 0 then FactStatus.undetermined
     else if subject = .established then
       if lower ≤ fineCents ∧ fineCents ≤ upper then
         FactStatus.established
       else FactStatus.negated
     else FactStatus.undetermined) = .established ↔
      (subject = .established ∧ lower ≤ fineCents ∧ fineCents ≤ upper) := by
  constructor
  · intro h
    by_cases hneg : fineCents < 0
    · simp [hneg] at h
    by_cases hs : subject = .established
    · by_cases hb : lower ≤ fineCents ∧ fineCents ≤ upper
      · exact ⟨hs, hb.1, hb.2⟩
      · simp [hneg, hs, hb] at h
    · simp [hneg, hs] at h
  · intro h
    have hneg : ¬ fineCents < 0 := fun hlt =>
      absurd (Int.lt_of_lt_of_le hlt (Int.le_of_lt lowerPos)) (by
        simp [Int.not_lt.mpr h.2.1])
    simp [hneg, h.1, h.2.1, h.2.2]

@[legal_model] def article47 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 47, "1"⟩, "档案主管部门及其工作人员应当按照法定的职权和程序开展监督检查工作，做到科学、公正、严格、高效，不得利用职权牟取利益，不得泄露履职过程中知悉的国家秘密、商业秘密或者个人隐私。"⟩
     methods := [.literal]
     conclusion := "主体为档案主管部门及其工作人员时，触发按照法定的职权和程序开展监督检查工作，做到科学、公正、严格、高效的义务；其利用职权牟取利益时，该行为落入第47条禁止范围；其泄露履职过程中知悉的国家秘密、商业秘密或者个人隐私中任一类时，该泄露行为落入同一禁止范围，三类泄露任一确立时即确立，其余未定不污染。"
     scopeNote := "只核第47条监督检查义务（第一项结论）、利用职权牟取利益禁止范围（第二项结论）与泄露履职过程中知悉的国家秘密、商业秘密或者个人隐私禁止范围（第三项结论）的覆盖；主体是否为档案主管部门及其工作人员、是否利用职权牟取利益、是否泄露国家秘密、是否泄露商业秘密、是否泄露个人隐私逐项独立入参，法定的职权和程序的具体内容、违反本条的处分或其他责任不在本结论内。"
     externalFacts := ["主体是否为档案主管部门及其工作人员",
       "是否利用职权牟取利益", "是否泄露履职过程中知悉的国家秘密",
       "是否泄露履职过程中知悉的商业秘密",
       "是否泄露履职过程中知悉的个人隐私"] },
   fun isArchivesAuthorityOrStaff usesPowerForGain leaksStateSecret
       leaksCommercialSecret leaksPersonalPrivacy =>
     ⟨isArchivesAuthorityOrStaff,
       (isArchivesAuthorityOrStaff.and usesPowerForGain),
       (isArchivesAuthorityOrStaff.and
         ((leaksStateSecret.or leaksCommercialSecret).or
           leaksPersonalPrivacy))⟩⟩

theorem article47_established :
    (article47.expected .established .negated .negated .negated
        .negated).firstTrigger = .established ∧
      (article47.expected .established .established .negated .negated
        .negated).secondTrigger = .established ∧
      (article47.expected .established .negated .established .negated
        .negated).thirdTrigger = .established ∧
      (article47.expected .established .negated .negated .established
        .negated).thirdTrigger = .established ∧
      (article47.expected .established .negated .negated .negated
        .established).thirdTrigger = .established := by
  decide

theorem article47_gates :
    (article47.expected .undetermined .established .established
        .established .established).firstTrigger = .undetermined ∧
      (article47.expected .established .undetermined .negated .negated
        .negated).secondTrigger = .undetermined ∧
      (article47.expected .established .negated .established .undetermined
        .undetermined).thirdTrigger = .established ∧
      (article47.expected .established .negated .undetermined .undetermined
        .undetermined).thirdTrigger = .undetermined ∧
      (article47.expected .established .negated .negated .negated
        .negated).thirdTrigger = .negated ∧
      (article47.expected .negated .established .established .established
        .established).secondTrigger = .negated ∧
      (article47.expected .negated .established .established .established
        .established).thirdTrigger = .negated := by
  decide

theorem article47_characterization
    (isArchivesAuthorityOrStaff usesPowerForGain leaksStateSecret
      leaksCommercialSecret leaksPersonalPrivacy : FactStatus) :
    ((article47.expected isArchivesAuthorityOrStaff usesPowerForGain
        leaksStateSecret leaksCommercialSecret
        leaksPersonalPrivacy).firstTrigger = .established ↔
        isArchivesAuthorityOrStaff = .established) ∧
      ((article47.expected isArchivesAuthorityOrStaff usesPowerForGain
          leaksStateSecret leaksCommercialSecret
          leaksPersonalPrivacy).secondTrigger = .established ↔
          (isArchivesAuthorityOrStaff = .established ∧
            usesPowerForGain = .established)) ∧
      ((article47.expected isArchivesAuthorityOrStaff usesPowerForGain
          leaksStateSecret leaksCommercialSecret
          leaksPersonalPrivacy).thirdTrigger = .established ↔
          (isArchivesAuthorityOrStaff = .established ∧
            (leaksStateSecret = .established ∨
              leaksCommercialSecret = .established ∨
              leaksPersonalPrivacy = .established))) := by
  simp [article47, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc]

@[legal_model] def article48 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 48, "1"⟩, "单位或者个人有下列行为之一，由县级以上档案主管部门、有关机关对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal]
     conclusion := "单位或者个人有第48条列举行为之一时，触发由县级以上档案主管部门、有关机关对直接负责的主管人员和其他直接责任人员依法给予处分；镜像完整呈现的第一项至第五项中任一项确立时即确立，其余未定不污染。"
     scopeNote := "只核第48条依法给予处分的触发；主体是否为单位或者个人、是否丢失属于国家所有的档案、是否擅自提供、抄录、复制、公布属于国家所有的档案、是否买卖或者非法转让属于国家所有的档案、是否篡改、损毁、伪造档案或者擅自销毁档案、是否将档案出卖、赠送给外国人或者外国组织、是否有本条列举的其他行为逐项独立入参；本条在仓库固定镜像中引文止于冒号、列举字段截断于第六项、第七项缺失，故第六项以后列举内容不展开、不补写，合并为「列举的其他行为」一项外部事实，处分的种类与档次不在本结论内。"
     externalFacts := ["主体是否为单位或者个人",
       "是否丢失属于国家所有的档案",
       "是否擅自提供、抄录、复制、公布属于国家所有的档案",
       "是否买卖或者非法转让属于国家所有的档案",
       "是否篡改、损毁、伪造档案或者擅自销毁档案",
       "是否将档案出卖、赠送给外国人或者外国组织",
       "是否有第48条列举的其他行为（镜像列举截断于第六项、第七项缺失，不展开内容）"] },
   fun isUnitOrPerson lostStateArchives
       unauthorizedProvisionOfStateArchives
       tradedOrIllegallyTransferredStateArchives
       alteredDamagedForgedOrDestroyedArchives
       soldOrGiftedArchivesAbroad otherListedConduct =>
     (isUnitOrPerson.and
       (((((lostStateArchives.or unauthorizedProvisionOfStateArchives).or
           tradedOrIllegallyTransferredStateArchives).or
         alteredDamagedForgedOrDestroyedArchives).or
       soldOrGiftedArchivesAbroad).or otherListedConduct))⟩

theorem article48_established :
    article48.expected .established .established .negated .negated .negated
        .negated .negated = .established ∧
      article48.expected .established .negated .negated .negated .negated
        .established .negated = .established ∧
      article48.expected .established .negated .negated .negated .negated
        .negated .established = .established := by
  decide

theorem article48_gates :
    article48.expected .established .established .undetermined .undetermined
        .undetermined .undetermined .undetermined = .established ∧
      article48.expected .established .undetermined .undetermined
        .undetermined .undetermined .undetermined .undetermined =
        .undetermined ∧
      article48.expected .established .negated .negated .negated .negated
        .negated .negated = .negated ∧
      article48.expected .undetermined .established .established
        .established .established .established .established =
        .undetermined ∧
      article48.expected .negated .established .established .established
        .established .established .established = .negated := by
  decide

theorem article48_characterization
    (isUnitOrPerson lostStateArchives
      unauthorizedProvisionOfStateArchives
      tradedOrIllegallyTransferredStateArchives
      alteredDamagedForgedOrDestroyedArchives
      soldOrGiftedArchivesAbroad otherListedConduct : FactStatus) :
    article48.expected isUnitOrPerson lostStateArchives
        unauthorizedProvisionOfStateArchives
        tradedOrIllegallyTransferredStateArchives
        alteredDamagedForgedOrDestroyedArchives
        soldOrGiftedArchivesAbroad otherListedConduct = .established ↔
      (isUnitOrPerson = .established ∧
        (lostStateArchives = .established ∨
          unauthorizedProvisionOfStateArchives = .established ∨
          tradedOrIllegallyTransferredStateArchives = .established ∨
          alteredDamagedForgedOrDestroyedArchives = .established ∨
          soldOrGiftedArchivesAbroad = .established ∨
          otherListedConduct = .established)) := by
  simp [article48, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc]

@[legal_model] def article49Para1 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus → Int → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 49, "1"⟩, "利用档案馆的档案，有本法第四十八条第一项、第二项、第四项违法行为之一的，由县级以上档案主管部门给予警告，并对单位处一万元以上十万元以下的罚款，对个人处五百元以上五千元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "利用档案馆的档案并有第48条第一项、第二项、第四项违法行为之一时，触发由县级以上档案主管部门给予警告，并触发罚款；三项中任一项确立时即确立，其余未定不污染。拟处罚款金额以整数分计：主体为单位时一万元以上十万元以下、为个人时五百元以上五千元以下落入法定幅度。"
     scopeNote := "只核第49条第1款警告（第一项结论）、罚款（第二项结论）的触发与拟处罚款金额是否落入法定幅度（第三项结论）；是否利用档案馆的档案、是否有第48条第一项违法行为、是否有第48条第二项违法行为、是否有第48条第四项违法行为、主体是否为单位、主体是否为个人逐项独立入参，罚款金额以整数分入参；幅度结论只核金额与主体类别对应的法定幅度、不以警告与罚款触发为前提，负金额保留未定且不污染触发结论，主体类别未定、单位与个人同时确立或同时否定时幅度结论保留未定，第48条各该项行为内容不展开。"
     externalFacts := ["是否利用档案馆的档案",
       "是否有第48条第一项违法行为", "是否有第48条第二项违法行为",
       "是否有第48条第四项违法行为", "主体是否为单位",
       "主体是否为个人", "拟处罚款金额（整数分）"] },
   fun usesLibraryArchives item1Conduct item2Conduct item4Conduct
       isUnit isIndividual fineCents =>
     let base := (usesLibraryArchives.and
       ((item1Conduct.or item2Conduct).or item4Conduct))
     ⟨base, base,
       if fineCents < 0 then .undetermined
       else if isUnit = .established ∧ isIndividual = .negated then
         if 1000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established
         else .negated
       else if isIndividual = .established ∧ isUnit = .negated then
         if 50000 ≤ fineCents ∧ fineCents ≤ 500000 then .established
         else .negated
       else .undetermined⟩⟩

theorem article49Para1_established :
    (article49Para1.expected .established .established .negated .negated
        .established .negated 1000000).firstTrigger = .established ∧
      (article49Para1.expected .established .negated .negated .established
        .established .negated 10000000).secondTrigger = .established ∧
      (article49Para1.expected .established .established .negated .negated
        .established .negated 1000000).thirdTrigger = .established ∧
      (article49Para1.expected .established .established .negated .negated
        .established .negated 10000000).thirdTrigger = .established ∧
      (article49Para1.expected .established .established .negated .negated
        .negated .established 50000).thirdTrigger = .established ∧
      (article49Para1.expected .established .established .negated .negated
        .negated .established 500000).thirdTrigger = .established := by
  decide

theorem article49Para1_gates :
    (article49Para1.expected .established .established .undetermined
        .undetermined .established .negated 999999).firstTrigger =
        .established ∧
      (article49Para1.expected .established .established .undetermined
        .undetermined .established .negated 999999).thirdTrigger =
        .negated ∧
      (article49Para1.expected .established .established .negated .negated
        .established .negated 10000001).thirdTrigger = .negated ∧
      (article49Para1.expected .established .established .negated .negated
        .negated .established 49999).thirdTrigger = .negated ∧
      (article49Para1.expected .established .established .negated .negated
        .negated .established 500001).thirdTrigger = .negated ∧
      (article49Para1.expected .established .established .negated .negated
        .established .negated (-1)).firstTrigger = .established ∧
      (article49Para1.expected .established .established .negated .negated
        .established .negated (-1)).thirdTrigger = .undetermined ∧
      (article49Para1.expected .established .undetermined .undetermined
        .undetermined .undetermined .undetermined 1000000).firstTrigger =
        .undetermined ∧
      (article49Para1.expected .established .established .negated .negated
        .undetermined .undetermined 1000000).thirdTrigger =
        .undetermined ∧
      (article49Para1.expected .established .established .negated .negated
        .established .established 1000000).thirdTrigger = .undetermined ∧
      (article49Para1.expected .negated .established .established
        .established .established .negated 1000000).firstTrigger =
        .negated ∧
      (article49Para1.expected .established .negated .negated .negated
        .established .negated 1000000).secondTrigger = .negated := by
  decide

theorem article49Para1_characterization
    (usesLibraryArchives item1Conduct item2Conduct item4Conduct
      isUnit isIndividual : FactStatus) (fineCents : Int) :
    ((article49Para1.expected usesLibraryArchives item1Conduct item2Conduct
        item4Conduct isUnit isIndividual fineCents).firstTrigger =
        .established ↔
        (usesLibraryArchives = .established ∧
          (item1Conduct = .established ∨ item2Conduct = .established ∨
            item4Conduct = .established))) ∧
      ((article49Para1.expected usesLibraryArchives item1Conduct item2Conduct
          item4Conduct isUnit isIndividual fineCents).secondTrigger =
          .established ↔
          (usesLibraryArchives = .established ∧
            (item1Conduct = .established ∨ item2Conduct = .established ∨
              item4Conduct = .established))) ∧
      ((article49Para1.expected usesLibraryArchives item1Conduct item2Conduct
          item4Conduct isUnit isIndividual fineCents).thirdTrigger =
          .established ↔
          ((isUnit = .established ∧ isIndividual = .negated ∧
              1000000 ≤ fineCents ∧ fineCents ≤ 10000000) ∨
            (isIndividual = .established ∧ isUnit = .negated ∧
              50000 ≤ fineCents ∧ fineCents ≤ 500000))) := by
  simp only [article49Para1]
  constructor
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc]
  constructor
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc]
  · exact fineBand_unit_individual_established_iff isUnit isIndividual
      fineCents 1000000 10000000 50000 500000 (by decide) (by decide)

@[legal_model] def article49Para2 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        Int → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 49, "2"⟩, "档案服务企业在服务过程中有本法第四十八条第一项、第二项、第四项违法行为之一的，由县级以上档案主管部门给予警告，并处二万元以上二十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "档案服务企业在服务过程中有第48条第一项、第二项、第四项违法行为之一时，触发由县级以上档案主管部门给予警告，并触发罚款；三项中任一项确立时即确立，其余未定不污染。拟处罚款金额以整数分计，二万元以上二十万元以下落入法定幅度。"
     scopeNote := "只核第49条第2款警告（第一项结论）、罚款（第二项结论）的触发与拟处罚款金额是否落入法定幅度（第三项结论）；主体是否为档案服务企业、是否在服务过程中、是否有第48条第一项违法行为、是否有第48条第二项违法行为、是否有第48条第四项违法行为逐项独立入参，罚款金额以整数分入参；幅度结论只核金额与档案服务企业法定幅度、不以警告与罚款触发为前提，负金额保留未定且不污染触发结论，主体是否为档案服务企业未确立时幅度结论保留未定，第48条各该项行为内容不展开。"
     externalFacts := ["主体是否为档案服务企业", "是否在服务过程中",
       "是否有第48条第一项违法行为", "是否有第48条第二项违法行为",
       "是否有第48条第四项违法行为", "拟处罚款金额（整数分）"] },
   fun isArchivesServiceEnterprise inServiceProcess item1Conduct
       item2Conduct item4Conduct fineCents =>
     let base := ((isArchivesServiceEnterprise.and inServiceProcess).and
       ((item1Conduct.or item2Conduct).or item4Conduct))
     ⟨base, base,
       if fineCents < 0 then .undetermined
       else if isArchivesServiceEnterprise = .established then
         if 2000000 ≤ fineCents ∧ fineCents ≤ 20000000 then .established
         else .negated
       else .undetermined⟩⟩

theorem article49Para2_established :
    (article49Para2.expected .established .established .established
        .negated .negated 2000000).firstTrigger = .established ∧
      (article49Para2.expected .established .established .negated .negated
        .established 20000000).secondTrigger = .established ∧
      (article49Para2.expected .established .established .established
        .negated .negated 2000000).thirdTrigger = .established ∧
      (article49Para2.expected .established .established .established
        .negated .negated 20000000).thirdTrigger = .established := by
  decide

theorem article49Para2_gates :
    (article49Para2.expected .established .established .established
        .undetermined .undetermined 1999999).firstTrigger = .established ∧
      (article49Para2.expected .established .established .established
        .negated .negated 1999999).thirdTrigger = .negated ∧
      (article49Para2.expected .established .established .established
        .negated .negated 20000001).thirdTrigger = .negated ∧
      (article49Para2.expected .established .established .established
        .negated .negated (-1)).firstTrigger = .established ∧
      (article49Para2.expected .established .established .established
        .negated .negated (-1)).thirdTrigger = .undetermined ∧
      (article49Para2.expected .undetermined .established .established
        .negated .negated 2000000).thirdTrigger = .undetermined ∧
      (article49Para2.expected .negated .established .established
        .established .established 2000000).firstTrigger = .negated ∧
      (article49Para2.expected .established .negated .established
        .established .established 2000000).secondTrigger = .negated ∧
      (article49Para2.expected .established .established .undetermined
        .undetermined .undetermined 2000000).firstTrigger =
        .undetermined := by
  decide

theorem article49Para2_characterization
    (isArchivesServiceEnterprise inServiceProcess item1Conduct
      item2Conduct item4Conduct : FactStatus) (fineCents : Int) :
    ((article49Para2.expected isArchivesServiceEnterprise inServiceProcess
        item1Conduct item2Conduct item4Conduct fineCents).firstTrigger =
        .established ↔
        (isArchivesServiceEnterprise = .established ∧
          inServiceProcess = .established ∧
          (item1Conduct = .established ∨ item2Conduct = .established ∨
            item4Conduct = .established))) ∧
      ((article49Para2.expected isArchivesServiceEnterprise inServiceProcess
          item1Conduct item2Conduct item4Conduct fineCents).secondTrigger =
          .established ↔
          (isArchivesServiceEnterprise = .established ∧
            inServiceProcess = .established ∧
            (item1Conduct = .established ∨ item2Conduct = .established ∨
              item4Conduct = .established))) ∧
      ((article49Para2.expected isArchivesServiceEnterprise inServiceProcess
          item1Conduct item2Conduct item4Conduct fineCents).thirdTrigger =
          .established ↔
          (isArchivesServiceEnterprise = .established ∧
            2000000 ≤ fineCents ∧ fineCents ≤ 20000000)) := by
  simp only [article49Para2]
  constructor
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc, and_assoc]
  constructor
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc, and_assoc]
  · exact fineBand_single_established_iff isArchivesServiceEnterprise
      fineCents 2000000 20000000 (by decide)

@[legal_model] def article49Para3 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        Int → TriggerQuint) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 49, "3"⟩, "单位或者个人有本法第四十八条第三项、第五项违法行为之一的，由县级以上档案主管部门给予警告，没收违法所得，并对单位处一万元以上十万元以下的罚款，对个人处五百元以上五千元以下的罚款；并可以依照本法第二十二条的规定征购所出卖或者赠送的档案。"⟩
     methods := [.literal]
     conclusion := "单位或者个人有第48条第三项、第五项违法行为之一时，触发由县级以上档案主管部门给予警告，触发没收违法所得，并触发罚款；两项中任一项确立时即确立，另一项未定不污染；并触发可以依照第22条的规定征购所出卖或者赠送的档案的处置条件。拟处罚款金额以整数分计：主体为单位时一万元以上十万元以下、为个人时五百元以上五千元以下落入法定幅度。"
     scopeNote := "只核第49条第3款警告（第一项结论）、没收违法所得（第二项结论）、罚款（第三项结论）的触发、拟处罚款金额是否落入法定幅度（第四项结论）与可以依照第22条的规定征购所出卖或者赠送的档案的处置条件（第五项结论）；主体是否为单位或者个人、是否有第48条第三项违法行为、是否有第48条第五项违法行为、主体是否为单位、主体是否为个人逐项独立入参，罚款金额以整数分入参；幅度结论只核金额与主体类别对应的法定幅度、不以警告、没收与罚款触发为前提，负金额保留未定且不污染触发结论，主体类别未定、单位与个人同时确立或同时否定时幅度结论保留未定，「可以」为裁量处置、本结论不编码为必须征购，违法所得的数额与没收范围、征购的价格与程序、第48条各该项行为内容不在本结论内。"
     externalFacts := ["主体是否为单位或者个人",
       "是否有第48条第三项违法行为", "是否有第48条第五项违法行为",
       "主体是否为单位", "主体是否为个人", "拟处罚款金额（整数分）"] },
   fun isUnitOrPerson item3Conduct item5Conduct isUnit isIndividual
       fineCents =>
     let base := (isUnitOrPerson.and (item3Conduct.or item5Conduct))
     ⟨base, base, base,
       if fineCents < 0 then .undetermined
       else if isUnit = .established ∧ isIndividual = .negated then
         if 1000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established
         else .negated
       else if isIndividual = .established ∧ isUnit = .negated then
         if 50000 ≤ fineCents ∧ fineCents ≤ 500000 then .established
         else .negated
       else .undetermined,
       base⟩⟩

theorem article49Para3_established :
    (article49Para3.expected .established .established .negated
        .established .negated 1000000).firstTrigger = .established ∧
      (article49Para3.expected .established .negated .established
        .established .negated 10000000).secondTrigger = .established ∧
      (article49Para3.expected .established .established .negated
        .negated .established 50000).thirdTrigger = .established ∧
      (article49Para3.expected .established .established .negated
        .established .negated 1000000).fourthTrigger = .established ∧
      (article49Para3.expected .established .established .negated
        .negated .established 500000).fourthTrigger = .established ∧
      (article49Para3.expected .established .negated .established
        .established .negated 1000000).fifthTrigger = .established := by
  decide

theorem article49Para3_gates :
    (article49Para3.expected .established .established .undetermined
        .established .negated 999999).firstTrigger = .established ∧
      (article49Para3.expected .established .established .undetermined
        .established .negated 999999).fourthTrigger = .negated ∧
      (article49Para3.expected .established .established .negated
        .established .negated 10000001).fourthTrigger = .negated ∧
      (article49Para3.expected .established .established .negated
        .negated .established 49999).fourthTrigger = .negated ∧
      (article49Para3.expected .established .established .negated
        .negated .established 500001).fourthTrigger = .negated ∧
      (article49Para3.expected .established .established .negated
        .established .negated (-1)).secondTrigger = .established ∧
      (article49Para3.expected .established .established .negated
        .established .negated (-1)).fourthTrigger = .undetermined ∧
      (article49Para3.expected .established .undetermined .undetermined
        .undetermined .undetermined 1000000).firstTrigger =
        .undetermined ∧
      (article49Para3.expected .established .established .negated
        .undetermined .undetermined 1000000).fourthTrigger =
        .undetermined ∧
      (article49Para3.expected .negated .established .established
        .established .negated 1000000).fifthTrigger = .negated ∧
      (article49Para3.expected .established .negated .negated
        .established .negated 1000000).thirdTrigger = .negated := by
  decide

theorem article49Para3_characterization
    (isUnitOrPerson item3Conduct item5Conduct isUnit
      isIndividual : FactStatus) (fineCents : Int) :
    ((article49Para3.expected isUnitOrPerson item3Conduct item5Conduct
        isUnit isIndividual fineCents).firstTrigger = .established ↔
        (isUnitOrPerson = .established ∧
          (item3Conduct = .established ∨ item5Conduct = .established))) ∧
      ((article49Para3.expected isUnitOrPerson item3Conduct item5Conduct
          isUnit isIndividual fineCents).secondTrigger = .established ↔
          (isUnitOrPerson = .established ∧
            (item3Conduct = .established ∨
              item5Conduct = .established))) ∧
      ((article49Para3.expected isUnitOrPerson item3Conduct item5Conduct
          isUnit isIndividual fineCents).thirdTrigger = .established ↔
          (isUnitOrPerson = .established ∧
            (item3Conduct = .established ∨
              item5Conduct = .established))) ∧
      ((article49Para3.expected isUnitOrPerson item3Conduct item5Conduct
          isUnit isIndividual fineCents).fourthTrigger = .established ↔
          ((isUnit = .established ∧ isIndividual = .negated ∧
              1000000 ≤ fineCents ∧ fineCents ≤ 10000000) ∨
            (isIndividual = .established ∧ isUnit = .negated ∧
              50000 ≤ fineCents ∧ fineCents ≤ 500000))) ∧
      ((article49Para3.expected isUnitOrPerson item3Conduct item5Conduct
          isUnit isIndividual fineCents).fifthTrigger = .established ↔
          (isUnitOrPerson = .established ∧
            (item3Conduct = .established ∨
              item5Conduct = .established))) := by
  simp only [article49Para3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [factStatus_and_established_iff, factStatus_or_established_iff]
  · simp [factStatus_and_established_iff, factStatus_or_established_iff]
  · simp [factStatus_and_established_iff, factStatus_or_established_iff]
  · exact fineBand_unit_individual_established_iff isUnit isIndividual
      fineCents 1000000 10000000 50000 500000 (by decide) (by decide)
  · simp [factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article50 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 50, "1"⟩, "违反本法规定，擅自运送、邮寄、携带或者通过互联网传输禁止出境的档案或者其复制件出境的，由海关或者有关部门予以没收、阻断传输，并对单位处一万元以上十万元以下的罚款，对个人处五百元以上五千元以下的罚款；并将没收、阻断传输的档案或者其复制件移交档案主管部门。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，擅自运送、邮寄、携带或者通过互联网传输禁止出境的档案或者其复制件出境时，触发由海关或者有关部门予以没收、阻断传输，并触发罚款，并触发将没收、阻断传输的档案或者其复制件移交档案主管部门；四种出境方式中任一种确立时即确立，其余未定不污染。拟处罚款金额以整数分计：主体为单位时一万元以上十万元以下、为个人时五百元以上五千元以下落入法定幅度。"
     scopeNote := "只核第50条没收、阻断传输（第一项结论）、罚款（第二项结论）的触发、拟处罚款金额是否落入法定幅度（第三项结论）与将没收、阻断传输的档案或者其复制件移交档案主管部门（第四项结论）；是否违反本法规定、是否擅自运送禁止出境的档案或者其复制件出境、是否擅自邮寄该档案或者其复制件出境、是否擅自携带该档案或者其复制件出境、是否擅自通过互联网传输该档案或者其复制件出境、主体是否为单位、主体是否为个人逐项独立入参，罚款金额以整数分入参；幅度结论只核金额与主体类别对应的法定幅度、不以没收、阻断传输与罚款触发为前提，负金额保留未定且不污染触发结论，主体类别未定、单位与个人同时确立或同时否定时幅度结论保留未定，没收与阻断传输按条文并列处置合并核对、不按出境方式拆分对应关系，禁止出境的档案或者其复制件的范围不在本结论内。"
     externalFacts := ["是否违反本法规定",
       "是否擅自运送禁止出境的档案或者其复制件出境",
       "是否擅自邮寄禁止出境的档案或者其复制件出境",
       "是否擅自携带禁止出境的档案或者其复制件出境",
       "是否擅自通过互联网传输禁止出境的档案或者其复制件出境",
       "主体是否为单位", "主体是否为个人", "拟处罚款金额（整数分）"] },
   fun violatesThisLaw transportsAbroad mailsAbroad carriesAbroad
       transmitsOnlineAbroad isUnit isIndividual fineCents =>
     let base := (violatesThisLaw.and
       (((transportsAbroad.or mailsAbroad).or carriesAbroad).or
         transmitsOnlineAbroad))
     ⟨base, base,
       if fineCents < 0 then .undetermined
       else if isUnit = .established ∧ isIndividual = .negated then
         if 1000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established
         else .negated
       else if isIndividual = .established ∧ isUnit = .negated then
         if 50000 ≤ fineCents ∧ fineCents ≤ 500000 then .established
         else .negated
       else .undetermined,
       base⟩⟩

theorem article50_established :
    (article50.expected .established .established .negated .negated
        .negated .established .negated 1000000).firstTrigger =
        .established ∧
      (article50.expected .established .negated .negated .negated
        .established .established .negated 10000000).secondTrigger =
        .established ∧
      (article50.expected .established .negated .established .negated
        .negated .established .negated 1000000).thirdTrigger =
        .established ∧
      (article50.expected .established .negated .negated .established
        .negated .negated .established 500000).thirdTrigger =
        .established ∧
      (article50.expected .established .established .negated .negated
        .negated .negated .established 50000).fourthTrigger =
        .established := by
  decide

theorem article50_gates :
    (article50.expected .established .established .undetermined
        .undetermined .undetermined .established .negated
        999999).firstTrigger = .established ∧
      (article50.expected .established .established .undetermined
        .undetermined .undetermined .established .negated
        999999).thirdTrigger = .negated ∧
      (article50.expected .established .established .negated .negated
        .negated .established .negated 10000001).thirdTrigger = .negated ∧
      (article50.expected .established .established .negated .negated
        .negated .negated .established 49999).thirdTrigger = .negated ∧
      (article50.expected .established .established .negated .negated
        .negated .negated .established 500001).thirdTrigger = .negated ∧
      (article50.expected .established .established .negated .negated
        .negated .established .negated (-1)).firstTrigger = .established ∧
      (article50.expected .established .established .negated .negated
        .negated .established .negated (-1)).thirdTrigger = .undetermined ∧
      (article50.expected .established .undetermined .undetermined
        .undetermined .undetermined .undetermined .undetermined
        1000000).firstTrigger = .undetermined ∧
      (article50.expected .established .established .negated .negated
        .negated .undetermined .undetermined 1000000).thirdTrigger =
        .undetermined ∧
      (article50.expected .negated .established .established .established
        .established .established .negated 1000000).fourthTrigger =
        .negated ∧
      (article50.expected .established .negated .negated .negated .negated
        .established .negated 1000000).secondTrigger = .negated := by
  decide

theorem article50_characterization
    (violatesThisLaw transportsAbroad mailsAbroad carriesAbroad
      transmitsOnlineAbroad isUnit isIndividual : FactStatus)
    (fineCents : Int) :
    ((article50.expected violatesThisLaw transportsAbroad mailsAbroad
        carriesAbroad transmitsOnlineAbroad isUnit isIndividual
        fineCents).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧
          (transportsAbroad = .established ∨ mailsAbroad = .established ∨
            carriesAbroad = .established ∨
            transmitsOnlineAbroad = .established))) ∧
      ((article50.expected violatesThisLaw transportsAbroad mailsAbroad
          carriesAbroad transmitsOnlineAbroad isUnit isIndividual
          fineCents).secondTrigger = .established ↔
          (violatesThisLaw = .established ∧
            (transportsAbroad = .established ∨
              mailsAbroad = .established ∨
              carriesAbroad = .established ∨
              transmitsOnlineAbroad = .established))) ∧
      ((article50.expected violatesThisLaw transportsAbroad mailsAbroad
          carriesAbroad transmitsOnlineAbroad isUnit isIndividual
          fineCents).thirdTrigger = .established ↔
          ((isUnit = .established ∧ isIndividual = .negated ∧
              1000000 ≤ fineCents ∧ fineCents ≤ 10000000) ∨
            (isIndividual = .established ∧ isUnit = .negated ∧
              50000 ≤ fineCents ∧ fineCents ≤ 500000))) ∧
      ((article50.expected violatesThisLaw transportsAbroad mailsAbroad
          carriesAbroad transmitsOnlineAbroad isUnit isIndividual
          fineCents).fourthTrigger = .established ↔
          (violatesThisLaw = .established ∧
            (transportsAbroad = .established ∨
              mailsAbroad = .established ∨
              carriesAbroad = .established ∨
              transmitsOnlineAbroad = .established))) := by
  simp only [article50]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc]
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc]
  · exact fineBand_unit_individual_established_iff isUnit isIndividual
      fineCents 1000000 10000000 50000 500000 (by decide) (by decide)
  · simp [factStatus_and_established_iff, factStatus_or_established_iff,
      or_assoc]

@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 51, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任；造成财产损失或者其他损害的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并构成犯罪时，触发依法追究刑事责任；违反本法规定并造成财产损失或者其他损害时，触发依法承担民事责任，两项互不依赖。"
     scopeNote := "只核第51条刑事责任（第一项结论）与民事责任（第二项结论）的触发；是否违反本法规定、是否构成犯罪、是否造成财产损失或者其他损害逐项独立入参，民事责任一项按条文句式以违反本法规定为共同前提，罪名与刑罚、民事责任的承担方式与数额不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪",
       "是否造成财产损失或者其他损害"] },
   fun violatesThisLaw constitutesCrime causedLossOrDamage =>
     ⟨(violatesThisLaw.and constitutesCrime),
       (violatesThisLaw.and causedLossOrDamage)⟩⟩

theorem article51_established :
    (article51.expected .established .established .negated).firstTrigger =
        .established ∧
      (article51.expected .established .negated .established).secondTrigger =
        .established := by
  decide

theorem article51_gates :
    (article51.expected .established .established .undetermined).firstTrigger =
        .established ∧
      (article51.expected .established .established .undetermined).secondTrigger =
        .undetermined ∧
      (article51.expected .established .undetermined .established).firstTrigger =
        .undetermined ∧
      (article51.expected .established .undetermined .established).secondTrigger =
        .established ∧
      (article51.expected .negated .established .established).firstTrigger =
        .negated ∧
      (article51.expected .negated .established .established).secondTrigger =
        .negated := by
  decide

theorem article51_characterization
    (violatesThisLaw constitutesCrime causedLossOrDamage : FactStatus) :
    ((article51.expected violatesThisLaw constitutesCrime
        causedLossOrDamage).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧
          constitutesCrime = .established)) ∧
      ((article51.expected violatesThisLaw constitutesCrime
          causedLossOrDamage).secondTrigger = .established ↔
          (violatesThisLaw = .established ∧
            causedLossOrDamage = .established)) := by
  simp [article51, factStatus_and_established_iff]

@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_011", "2021-01-01", 52, "1"⟩, "中国人民解放军和中国人民武装警察部队的档案工作，由中央军事委员会依照本法制定管理办法。"⟩
     methods := [.literal]
     conclusion := "档案工作属于中国人民解放军和中国人民武装警察部队的档案工作时，触发由中央军事委员会依照本法制定管理办法的权限条件。"
     scopeNote := "只核第52条中央军事委员会依照本法制定管理办法的权限条件；档案工作是否属于中国人民解放军和中国人民武装警察部队的档案工作为单一入参，管理办法的具体内容不在本结论内，非该范围的档案工作不由本结论推出其管理办法制定权限。"
     externalFacts := ["档案工作是否属于中国人民解放军和中国人民武装警察部队的档案工作"] },
   fun isMilitaryArchivesWork => isMilitaryArchivesWork⟩

theorem article52_established :
    article52.expected .established = .established := by
  decide

theorem article52_gates :
    article52.expected .undetermined = .undetermined ∧
      article52.expected .negated = .negated := by
  decide

theorem article52_characterization (isMilitaryArchivesWork : FactStatus) :
    article52.expected isMilitaryArchivesWork = .established ↔
      isMilitaryArchivesWork = .established := by
  simp [article52]

end CnLaw.Semantics.Administrative.Archives.SupervisionLiability
