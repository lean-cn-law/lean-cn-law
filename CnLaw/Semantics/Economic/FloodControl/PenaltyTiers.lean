import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防洪法》第55条、第56条、第59条至第61条、第63条、第64条 · 罚款档次与处罚触发

1998年1月1日起施行，采用2016年7月2日第三次修正本
（版本键2016-07-02），全法共65条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S028）。

本专题只核七条：第55条违反第二十二条第二款、
第三款列举行为的罚款与排除阻碍或者采取其他
补救措施触发；第56条违反第十五条第二款、
第二十三条围海造地、围湖造地、围垦河道的罚款
与代为恢复原状或者采取其他补救措施、费用由
违法者承担触发；第59条因城市建设擅自填堵原有
河道沟叉、贮水湖塘洼淀和废除原有防洪围堤的
限期恢复原状或者采取其他补救措施触发；
第60条破坏、侵占、毁损防洪工程等设施器材的
罚款、采取补救措施、民事责任、治安管理处罚与
刑事责任触发；第61条阻碍、威胁工作人员依法
执行职务的刑事责任与治安管理处罚触发；
第63条本章行政处罚和行政措施的决定机关与
第六十条、第六十一条治安管理处罚决定机关
转致触发；第64条国家工作人员列举行为的刑事
责任与行政处分触发。

既有登记第16、22、23、27、41、42、45、57、58、62条
不重证，故本专题不含第57、58、62条；第65条施行
日期不在本专题内，不另写本地日期比较。第55条与
第64条冒号后列举行为镜像规范层未逐项给出，
本专题收窄为「有列举行为之一」单项外部事实
入参、引文止于冒号，不编造列举项，并明示待
复核。

金额约定：罚款区间以整数分计，档次含本数；
「可以处五万元以下」裁量档下限为零，表示可以
不处或者处零至上限。责令停止违法行为不在本
专题结论内；排除阻碍、恢复原状、采取补救措施、
代为恢复、民事责任、治安管理处罚、刑事责任、
行政处分与决定机关只核触发。并列行为逐项独立
入参；附加事实未定时，可能影响的触发保留未定，
且不污染不依赖该事实的区间或者触发；「尚不
构成犯罪」以构成犯罪事实的强克莱尼否定入参，
构成犯罪未定时刑事与治安或者处分两路均保留
未定，不预判分流。
-/

namespace CnLaw.Semantics.Economic.FloodControl.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与四项触发结论。 -/
@[legal_model] structure FineFourTriggerResult where
  fine : Option FineRange
  remedialTrigger : FactStatus
  civilTrigger : FactStatus
  publicSecurityTrigger : FactStatus
  criminalTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 一项触发结论。 -/
@[legal_model] structure TriggerResult where
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论。 -/
@[legal_model] structure ThreeTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列行为否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供合取要件否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供尚不构成犯罪分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_model] def article55 :
    LegalModel (FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 55 "1"
        "违反本法第二十二条第二款、第三款规定，有下列行为之一的，责令停止违法行为，排除阻碍或者采取其他补救措施，可以处五万元以下的罚款："
     methods := [.literal]
     conclusion := "违反第二十二条第二款、第三款规定，有第五十五条列举行为之一的，可以处五万元以下罚款并触发排除阻碍或者采取其他补救措施。"
     scopeNote := "只核第55条罚款区间与排除阻碍或者采取其他补救措施触发；冒号后列举行为镜像规范层未逐项给出，收窄为有列举行为之一单项外部事实入参、引文止于冒号，责令停止违法行为不在本结论内。"
     externalFacts := ["是否违反第二十二条第二款、第三款规定且有第五十五条列举行为之一（镜像未逐项给出列举项）"] },
   fun listed =>
     ⟨match listed with
      | .established => some ⟨0, 5000000⟩
      | _ => none, listed⟩⟩

theorem article55_established :
    (article55.expected .established).fine = some ⟨0, 5000000⟩ ∧
      (article55.expected .established).trigger = .established := by
  decide
theorem article55_gates :
    (article55.expected .negated).fine = none ∧
      (article55.expected .undetermined).fine = none ∧
      (article55.expected .undetermined).trigger = .undetermined := by
  decide
theorem article55_fine_characterization (listed : FactStatus)
    (range : FineRange) :
    (article55.expected listed).fine = some range ↔
      listed = .established ∧ range = ⟨0, 5000000⟩ := by
  cases listed <;> simp [article55, eq_comm]
theorem article55_trigger_iff (listed : FactStatus) :
    (article55.expected listed).trigger = .established ↔
      listed = .established := by
  cases listed <;> simp [article55]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 56 "1"
        "违反本法第十五条第二款、第二十三条规定，围海造地、围湖造地、围垦河道的，责令停止违法行为，恢复原状或者采取其他补救措施，可以处五万元以下的罚款；既不恢复原状也不采取其他补救措施的，代为恢复原状或者采取其他补救措施，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "违反第十五条第二款、第二十三条规定，围海造地、围湖造地或者围垦河道的，可以处五万元以下罚款并触发恢复原状或者采取其他补救措施；既不恢复原状也不采取其他补救措施的，触发代为恢复原状或者采取其他补救措施且所需费用由违法者承担。"
     scopeNote := "只核第56条罚款区间、恢复原状或者采取其他补救措施触发与代为恢复费用承担触发；围海造地、围湖造地、围垦河道逐项独立入参，是否恢复原状与是否采取其他补救措施分别入参，责令停止违法行为不在本结论内。"
     externalFacts := ["是否违反第十五条第二款、第二十三条规定围海造地",
       "是否违反第十五条第二款、第二十三条规定围湖造地",
       "是否违反第十五条第二款、第二十三条规定围垦河道",
       "是否已恢复原状",
       "是否已采取其他补救措施"] },
   fun sea lake river restored remedial =>
     let conduct := (sea.or lake).or river
     ⟨match conduct with
      | .established => some ⟨0, 5000000⟩
      | _ => none, conduct,
      conduct.and (restored.not.and remedial.not)⟩⟩

theorem article56_established :
    (article56.expected .established .negated .negated .negated
        .negated).fine = some ⟨0, 5000000⟩ ∧
      (article56.expected .negated .established .negated .negated
        .negated).secondTrigger = .established ∧
      (article56.expected .negated .negated .established .established
        .negated).secondTrigger = .negated := by
  decide
theorem article56_gates :
    (article56.expected .negated .negated .negated .negated
        .negated).fine = none ∧
      (article56.expected .undetermined .negated .negated .negated
        .negated).fine = none ∧
      (article56.expected .undetermined .negated .negated .negated
        .negated).firstTrigger = .undetermined ∧
      (article56.expected .established .undetermined .negated
        .undetermined .negated).fine = some ⟨0, 5000000⟩ ∧
      (article56.expected .established .undetermined .negated
        .undetermined .negated).secondTrigger = .undetermined := by
  decide
theorem article56_fine_characterization (sea lake river restored remedial :
    FactStatus) (range : FineRange) :
    (article56.expected sea lake river restored remedial).fine =
        some range ↔
      ((sea = .established ∨ lake = .established) ∨
          river = .established) ∧ range = ⟨0, 5000000⟩ := by
  change (match (sea.or lake).or river with
      | .established => some ⟨0, 5000000⟩
      | _ => none) = some range ↔ _
  constructor
  · intro h
    cases hc : (sea.or lake).or river <;> simp [hc] at h
    exact ⟨by
      rw [factStatus_or_established_iff, factStatus_or_established_iff]
        at hc
      exact hc, h.symm⟩
  · rintro ⟨h1, rfl⟩
    have hc : (sea.or lake).or river = .established := by
      rw [factStatus_or_established_iff, factStatus_or_established_iff]
      exact h1
    simp [hc]
theorem article56_second_trigger_iff (sea lake river restored remedial :
    FactStatus) :
    (article56.expected sea lake river restored remedial).secondTrigger =
        .established ↔
      ((sea = .established ∨ lake = .established) ∨
          river = .established) ∧ restored = .negated ∧
        remedial = .negated := by
  change (((sea.or lake).or river).and
      (restored.not.and remedial.not)) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff, factStatus_and_established_iff,
    factStatus_not_established_iff, factStatus_not_established_iff]

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 59 "1"
        "违反本法第三十四条规定，因城市建设擅自填堵原有河道沟叉、贮水湖塘洼淀和废除原有防洪围堤的，城市人民政府应当责令停止违法行为，限期恢复原状或者采取其他补救措施。"
     methods := [.literal]
     conclusion := "违反第三十四条规定，因城市建设擅自填堵原有河道沟叉、贮水湖塘洼淀或者废除原有防洪围堤的，触发城市人民政府责令限期恢复原状或者采取其他补救措施。"
     scopeNote := "只核第59条限期恢复原状或者采取其他补救措施触发；因城市建设为合取前提，填堵河道沟叉、填堵贮水湖塘洼淀、废除防洪围堤逐项独立入参，责令停止违法行为不在本结论内。"
     externalFacts := ["是否因城市建设",
       "是否违反第三十四条规定擅自填堵原有河道沟叉",
       "是否违反第三十四条规定擅自填堵贮水湖塘洼淀",
       "是否违反第三十四条规定擅自废除原有防洪围堤"] },
   fun urban channel pond levee =>
     ⟨urban.and ((channel.or pond).or levee)⟩⟩

theorem article59_established :
    (article59.expected .established .established .negated
        .negated).trigger = .established ∧
      (article59.expected .established .negated .established
        .negated).trigger = .established ∧
      (article59.expected .established .negated .negated
        .established).trigger = .established := by
  decide
theorem article59_gates :
    (article59.expected .negated .established .established
        .established).trigger = .negated ∧
      (article59.expected .established .negated .negated
        .negated).trigger = .negated ∧
      (article59.expected .undetermined .established .negated
        .negated).trigger = .undetermined ∧
      (article59.expected .established .undetermined .negated
        .negated).trigger = .undetermined := by
  decide
theorem article59_trigger_iff (urban channel pond levee : FactStatus) :
    (article59.expected urban channel pond levee).trigger =
        .established ↔
      urban = .established ∧ ((channel = .established ∨
        pond = .established) ∨ levee = .established) := by
  change (urban.and ((channel.or pond).or levee)) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]
theorem article59_trigger_negated_iff (urban channel pond levee :
    FactStatus) :
    (article59.expected urban channel pond levee).trigger = .negated ↔
      urban = .negated ∨ ((channel = .negated ∧ pond = .negated) ∧
        levee = .negated) := by
  change (urban.and ((channel.or pond).or levee)) = .negated ↔ _
  rw [factStatus_and_negated_iff, factStatus_or_negated_iff,
    factStatus_or_negated_iff]

@[legal_model] def article60 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FineFourTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 60 "1"
        "违反本法规定，破坏、侵占、毁损堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料的，责令停止违法行为，采取补救措施，可以处五万元以下的罚款；造成损坏的，依法承担民事责任；应当给予治安管理处罚的，依照治安管理处罚法的规定处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "破坏、侵占或者毁损堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料的，可以处五万元以下罚款并触发采取补救措施；造成损坏的触发依法承担民事责任，应当给予治安管理处罚的触发依照治安管理处罚法的规定处罚，构成犯罪的触发依法追究刑事责任。"
     scopeNote := "只核第60条罚款区间与采取补救措施、民事责任、治安管理处罚、刑事责任四项触发；破坏、侵占、毁损逐项独立入参且对象限定写明于外部事实，造成损坏、应当给予治安管理处罚、构成犯罪分别入参且互不污染，责令停止违法行为不在本结论内。"
     externalFacts := ["是否破坏堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料",
       "是否侵占堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料",
       "是否毁损堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料",
       "是否造成损坏",
       "是否应当给予治安管理处罚",
       "是否构成犯罪"] },
   fun destroy occupy damageAct damage shouldPunish crime =>
     let conduct := (destroy.or occupy).or damageAct
     ⟨match conduct with
      | .established => some ⟨0, 5000000⟩
      | _ => none, conduct, conduct.and damage,
      conduct.and shouldPunish, conduct.and crime⟩⟩

theorem article60_established :
    (article60.expected .established .negated .negated .established
        .negated .negated).fine = some ⟨0, 5000000⟩ ∧
      (article60.expected .negated .established .negated .established
        .negated .negated).civilTrigger = .established ∧
      (article60.expected .negated .negated .established .negated
        .established .negated).publicSecurityTrigger = .established ∧
      (article60.expected .established .negated .negated .negated
        .negated .established).criminalTrigger = .established := by
  decide
theorem article60_gates :
    (article60.expected .negated .negated .negated .established
        .established .established).fine = none ∧
      (article60.expected .undetermined .negated .negated .established
        .established .established).fine = none ∧
      (article60.expected .established .undetermined .negated
        .undetermined .negated .negated).fine = some ⟨0, 5000000⟩ ∧
      (article60.expected .established .undetermined .negated
        .undetermined .negated .negated).civilTrigger =
        .undetermined ∧
      (article60.expected .established .undetermined .negated
        .undetermined .negated .negated).publicSecurityTrigger =
        .negated := by
  decide
theorem article60_fine_characterization (destroy occupy damageAct damage
    shouldPunish crime : FactStatus) (range : FineRange) :
    (article60.expected destroy occupy damageAct damage shouldPunish
        crime).fine = some range ↔
      ((destroy = .established ∨ occupy = .established) ∨
          damageAct = .established) ∧ range = ⟨0, 5000000⟩ := by
  change (match (destroy.or occupy).or damageAct with
      | .established => some ⟨0, 5000000⟩
      | _ => none) = some range ↔ _
  constructor
  · intro h
    cases hc : (destroy.or occupy).or damageAct <;> simp [hc] at h
    exact ⟨by
      rw [factStatus_or_established_iff, factStatus_or_established_iff]
        at hc
      exact hc, h.symm⟩
  · rintro ⟨h1, rfl⟩
    have hc : (destroy.or occupy).or damageAct = .established := by
      rw [factStatus_or_established_iff, factStatus_or_established_iff]
      exact h1
    simp [hc]
theorem article60_civil_trigger_iff (destroy occupy damageAct damage
    shouldPunish crime : FactStatus) :
    (article60.expected destroy occupy damageAct damage shouldPunish
        crime).civilTrigger = .established ↔
      ((destroy = .established ∨ occupy = .established) ∨
          damageAct = .established) ∧ damage = .established := by
  change (((destroy.or occupy).or damageAct).and damage) =
      .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]
theorem article60_public_security_trigger_iff (destroy occupy damageAct
    damage shouldPunish crime : FactStatus) :
    (article60.expected destroy occupy damageAct damage shouldPunish
        crime).publicSecurityTrigger = .established ↔
      ((destroy = .established ∨ occupy = .established) ∨
          damageAct = .established) ∧ shouldPunish = .established := by
  change (((destroy.or occupy).or damageAct).and shouldPunish) =
      .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]
theorem article60_criminal_trigger_iff (destroy occupy damageAct damage
    shouldPunish crime : FactStatus) :
    (article60.expected destroy occupy damageAct damage shouldPunish
        crime).criminalTrigger = .established ↔
      ((destroy = .established ∨ occupy = .established) ∨
          damageAct = .established) ∧ crime = .established := by
  change (((destroy.or occupy).or damageAct).and crime) =
      .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]

@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 61 "1"
        "阻碍、威胁防汛指挥机构、水行政主管部门或者流域管理机构的工作人员依法执行职务，构成犯罪的，依法追究刑事责任"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 61 "1"
        "尚不构成犯罪，应当给予治安管理处罚的，依照治安管理处罚法的规定处罚。",
       .relatedProvision, "同一条第二句的治安管理处罚分流，与第一句刑事责任并列核验。"⟩]
     methods := [.literal]
     conclusion := "阻碍或者威胁防汛指挥机构、水行政主管部门或者流域管理机构的工作人员依法执行职务，构成犯罪的触发依法追究刑事责任；尚不构成犯罪且应当给予治安管理处罚的，触发依照治安管理处罚法的规定处罚。"
     scopeNote := "只核第61条刑事责任与治安管理处罚两项触发；阻碍与威胁逐项独立入参且对象与依法执行职务限定写明于外部事实，尚不构成犯罪以构成犯罪事实的强克莱尼否定入参，构成犯罪未定时两路均保留未定。"
     externalFacts := ["是否阻碍防汛指挥机构、水行政主管部门或者流域管理机构的工作人员依法执行职务",
       "是否威胁防汛指挥机构、水行政主管部门或者流域管理机构的工作人员依法执行职务",
       "是否构成犯罪",
       "是否应当给予治安管理处罚"] },
   fun obstruct threaten crime shouldPunish =>
     let conduct := obstruct.or threaten
     ⟨conduct.and crime,
      conduct.and (crime.not.and shouldPunish)⟩⟩

theorem article61_established :
    (article61.expected .established .negated .established
        .negated).firstTrigger = .established ∧
      (article61.expected .negated .established .negated
        .established).secondTrigger = .established ∧
      (article61.expected .established .negated .negated
        .established).firstTrigger = .negated := by
  decide
theorem article61_gates :
    (article61.expected .negated .negated .established
        .established).firstTrigger = .negated ∧
      (article61.expected .established .negated .undetermined
        .established).firstTrigger = .undetermined ∧
      (article61.expected .established .negated .undetermined
        .established).secondTrigger = .undetermined ∧
      (article61.expected .undetermined .negated .established
        .negated).firstTrigger = .undetermined := by
  decide
theorem article61_first_trigger_iff (obstruct threaten crime shouldPunish :
    FactStatus) :
    (article61.expected obstruct threaten crime shouldPunish).firstTrigger =
        .established ↔
      (obstruct = .established ∨ threaten = .established) ∧
        crime = .established := by
  change ((obstruct.or threaten).and crime) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff]
theorem article61_second_trigger_iff (obstruct threaten crime shouldPunish :
    FactStatus) :
    (article61.expected obstruct threaten crime shouldPunish).secondTrigger =
        .established ↔
      (obstruct = .established ∨ threaten = .established) ∧
        crime = .negated ∧ shouldPunish = .established := by
  change ((obstruct.or threaten).and
      (crime.not.and shouldPunish)) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      ThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 63 "1"
        "除本法第五十九条的规定外，本章规定的行政处罚和行政措施，由县级以上人民政府水行政主管部门决定"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 63 "1"
        "或者由流域管理机构按照国务院水行政主管部门规定的权限决定。",
       .relatedProvision, "同一条第一句后半的流域管理机构决定权限，与县级以上人民政府水行政主管部门决定并列核验。"⟩,
      ⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 63 "1"
        "但是，本法第六十条、第六十一条规定的治安管理处罚的决定机关，按照治安管理处罚法的规定执行。",
       .relatedProvision, "同一条第二句的治安管理处罚决定机关转致，与第一句决定机关并列核验。"⟩]
     methods := [.literal]
     conclusion := "除第五十九条的规定外，本章规定的行政处罚和行政措施触发由县级以上人民政府水行政主管部门决定；流域管理机构按照国务院水行政主管部门规定的权限时，亦触发由流域管理机构决定；第六十条、第六十一条规定的治安管理处罚，触发其决定机关按照治安管理处罚法的规定执行。"
     scopeNote := "只核第63条三项决定机关触发；本章行政处罚和行政措施入参明示不属于第五十九条规定情形，流域管理机构权限为附加合取事实且不否定县级以上人民政府水行政主管部门决定触发，治安管理处罚决定机关只核转致触发。"
     externalFacts := ["是否属于本章规定的行政处罚或者行政措施且不属于第五十九条规定情形",
       "流域管理机构是否按照国务院水行政主管部门规定的权限决定",
       "是否属于第六十条、第六十一条规定的治安管理处罚"] },
   fun chapterCase basinWithinScope publicSecurityCase =>
     ⟨chapterCase, chapterCase.and basinWithinScope,
      publicSecurityCase⟩⟩

theorem article63_established :
    (article63.expected .established .negated
        .negated).firstTrigger = .established ∧
      (article63.expected .established .established
        .negated).secondTrigger = .established ∧
      (article63.expected .negated .negated
        .established).thirdTrigger = .established := by
  decide
theorem article63_gates :
    (article63.expected .negated .established
        .negated).secondTrigger = .negated ∧
      (article63.expected .undetermined .established
        .negated).firstTrigger = .undetermined ∧
      (article63.expected .established .undetermined
        .negated).firstTrigger = .established ∧
      (article63.expected .established .undetermined
        .negated).secondTrigger = .undetermined := by
  decide
theorem article63_triggers_iff (chapterCase basinWithinScope
    publicSecurityCase : FactStatus) :
    ((article63.expected chapterCase basinWithinScope
        publicSecurityCase).firstTrigger = .established ↔
      chapterCase = .established) ∧
    ((article63.expected chapterCase basinWithinScope
        publicSecurityCase).secondTrigger = .established ↔
      chapterCase = .established ∧
        basinWithinScope = .established) ∧
    ((article63.expected chapterCase basinWithinScope
        publicSecurityCase).thirdTrigger = .established ↔
      publicSecurityCase = .established) := by
  change (chapterCase = .established ↔ chapterCase = .established) ∧
    ((chapterCase.and basinWithinScope) = .established ↔ _) ∧
    (publicSecurityCase = .established ↔
      publicSecurityCase = .established)
  rw [factStatus_and_established_iff]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
theorem article63_second_trigger_negated_iff (chapterCase basinWithinScope
    publicSecurityCase : FactStatus) :
    (article63.expected chapterCase basinWithinScope
        publicSecurityCase).secondTrigger = .negated ↔
      chapterCase = .negated ∨ basinWithinScope = .negated := by
  change (chapterCase.and basinWithinScope) = .negated ↔ _
  rw [factStatus_and_negated_iff]

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_028", "2016-07-02"⟩ 64 "1"
        "国家工作人员，有下列行为之一，构成犯罪的，依法追究刑事责任"
     supporting := [⟨.inEdition ⟨"cn_05_028", "2016-07-02"⟩ 64 "1"
        "尚不构成犯罪的，给予行政处分：",
       .relatedProvision, "同一条第二句的行政处分分流，与第一句刑事责任并列核验；冒号后列举行为镜像规范层未逐项给出。"⟩]
     methods := [.literal]
     conclusion := "国家工作人员有第六十四条列举行为之一，构成犯罪的触发依法追究刑事责任；尚不构成犯罪的，触发给予行政处分。"
     scopeNote := "只核第64条刑事责任与行政处分两项触发；国家工作人员主体与有列举行为之一合取入参，冒号后列举行为镜像规范层未逐项给出、收窄为单项外部事实入参，尚不构成犯罪以构成犯罪事实的强克莱尼否定入参。"
     externalFacts := ["是否为国家工作人员",
       "是否有第六十四条列举行为之一（镜像未逐项给出列举项）",
       "是否构成犯罪"] },
   fun stateStaff listed crime =>
     let conduct := stateStaff.and listed
     ⟨conduct.and crime, conduct.and crime.not⟩⟩

theorem article64_established :
    (article64.expected .established .established
        .established).firstTrigger = .established ∧
      (article64.expected .established .established
        .negated).secondTrigger = .established ∧
      (article64.expected .established .established
        .negated).firstTrigger = .negated := by
  decide
theorem article64_gates :
    (article64.expected .negated .established
        .established).firstTrigger = .negated ∧
      (article64.expected .established .negated
        .negated).secondTrigger = .negated ∧
      (article64.expected .established .established
        .undetermined).firstTrigger = .undetermined ∧
      (article64.expected .established .established
        .undetermined).secondTrigger = .undetermined := by
  decide
theorem article64_first_trigger_iff (stateStaff listed crime : FactStatus) :
    (article64.expected stateStaff listed crime).firstTrigger =
        .established ↔
      (stateStaff = .established ∧ listed = .established) ∧
        crime = .established := by
  change (((stateStaff.and listed)).and crime) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_and_established_iff]
theorem article64_second_trigger_iff (stateStaff listed crime : FactStatus) :
    (article64.expected stateStaff listed crime).secondTrigger =
        .established ↔
      (stateStaff = .established ∧ listed = .established) ∧
        crime = .negated := by
  change (((stateStaff.and listed)).and crime.not) =
      .established ↔ _
  rw [factStatus_and_established_iff, factStatus_and_established_iff,
    factStatus_not_established_iff]

end CnLaw.Semantics.Economic.FloodControl.PenaltyTiers
