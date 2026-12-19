import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第75至89条 · 妨害社会管理行为处罚档次续篇

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条与第61至74条、
既有登记第27条、传唤询问专题（第96条起）与条号
转致专题不触碰。第90条起为处罚程序章、不在本
专题内。

本专题只核第三章第四节第75至89条：第75条损坏
文物名胜古迹；第76条偷开机动车与无证驾驶偷开
航空器机动船舶；第77条破坏坟墓尸骨与停放尸体；
第78条卖淫嫖娼与拉客招嫖；第79条引诱容留介绍
卖淫；第80条淫秽物品信息；第81条淫秽音像表演
与聚众淫乱；第82条赌博；第83条毒品原植物；
第84条持有提供吸食注射毒品；第85条引诱强迫
吸毒与容留介绍买卖毒品；第86条制毒原料配剂；
第87条通风报信；第88条社会生活噪声；第89条
饲养动物。

第75、76、77、81条第1款、83条第1款、84条第1款
引文止于镜像规范层所载冒号，列举行为据镜像条件
字段逐项独立入参、不编造镜像外文字，在范围说明
中写明。并列行为、并列主体、并列处置逐项独立
入参；合取与析取为强克莱尼语义，任一析取分支
确立时析取即确立，未定只在可能影响结果时传播、
不塌陷为否定、也不污染无关结论。拘留以日计、
罚款以分计（整数分）；「五日以下」等条文未明示
下限者下限以零计。罂粟株数以整数株、毒品持有量
以整数毫克入参，负数属非法输入保留未定、不落
否定分支。情节档位未定时处罚档位未定、数值字段
为零，不编码为无处罚；警告或者罚款、拘留或者
罚款、可以并处罚款、并处罚款分别入档，未设该
处置的档位记为否定。从重处罚、不予处罚、依照
前款或者他条处罚、处警告与可以同时责令以附随
处置入档、数值字段为零不表示无处置，见各模型
范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.SocialAdministrationContinued
open CnLaw CnLaw.Organization

/-- 处罚档位结论：状态、拘留日数区间、罚款分区间、警告替代、罚款替代、可以并处罚款、并处罚款与两项附随处置触发状态；状态未确立时数值字段为零。 -/
@[legal_model] structure PenaltyOutcome where
  status : FactStatus
  detentionMinDays : Nat
  detentionMaxDays : Nat
  fineMinFen : Nat
  fineMaxFen : Nat
  warningAlternative : FactStatus
  fineAlternative : FactStatus
  optionalFine : FactStatus
  mandatoryFine : FactStatus
  firstAncillary : FactStatus
  secondAncillary : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "单档处罚门控：行为确立时取该档，行为未定时结论未定，行为否定时结论否定"]
def singleOutcome (act : FactStatus) (tier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act with
  | .established => tier
  | .undetermined => undeterminedTier
  | .negated => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "两档处罚门控：行为与情节档位均确立或否定时取相应档，任一未定且可能影响档位时结论未定，行为否定时结论否定"]
def tierOutcome (act severity : FactStatus) (baseTier altTier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act, severity with
  | .established, .established => altTier
  | .established, .negated => baseTier
  | .established, .undetermined => undeterminedTier
  | .undetermined, _ => undeterminedTier
  | .negated, _ => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "三档处罚门控：中档触发与情节较重均确立时取重档，中档触发确立且情节较重否定时取中档，两者均否定时取基础档，情节较重确立而中档触发否定时保留未定，任一未定且可能影响档位时结论未定，行为否定时结论否定"]
def threeTierOutcome (act midTrigger heavier : FactStatus)
    (baseTier midTier heavyTier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act, midTrigger, heavier with
  | .established, .established, .established => heavyTier
  | .established, .established, .negated => midTier
  | .established, .negated, .negated => baseTier
  | .established, .negated, .established => undeterminedTier
  | .established, _, _ => undeterminedTier
  | .undetermined, _, _ => undeterminedTier
  | .negated, _, _ => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "数量不满门槛判定：负数属非法输入保留未定，非负且不满门槛时确立，达到门槛时否定"]
def quantityBelow (amount threshold : Int) : FactStatus :=
  if amount < 0 then .undetermined
  else if amount < threshold then .established
  else .negated

@[legal_auxiliary "数量非法输入守卫：参与数量为负数时结论保留未定、不落否定分支，非负时取原结论"]
def quantityGuarded (amount : Int) (outcome undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  if amount < 0 then undeterminedTier else outcome

@[legal_auxiliary "单档处罚确证条件，供各条刻画证明"]
theorem singleOutcome_status_established_iff (act : FactStatus) (tier undeterminedTier : PenaltyOutcome)
    (htier : tier.status = .established) (hundet : undeterminedTier.status = .undetermined) :
    (singleOutcome act tier undeterminedTier).status = .established ↔ act = .established := by
  cases act <;> simp [singleOutcome, htier, hundet]

@[legal_auxiliary "两档处罚确证条件，供各条刻画证明"]
theorem tierOutcome_status_established_iff (act severity : FactStatus)
    (baseTier altTier undeterminedTier : PenaltyOutcome)
    (hbase : baseTier.status = .established) (halt : altTier.status = .established)
    (hundet : undeterminedTier.status = .undetermined) :
    (tierOutcome act severity baseTier altTier undeterminedTier).status = .established ↔
      act = .established ∧ (severity = .established ∨ severity = .negated) := by
  cases act <;> cases severity <;> simp [tierOutcome, hbase, halt, hundet]

@[legal_auxiliary "三档处罚确证条件，供第89条第2款刻画证明"]
theorem threeTierOutcome_status_established_iff (act midTrigger heavier : FactStatus)
    (baseTier midTier heavyTier undeterminedTier : PenaltyOutcome)
    (hbase : baseTier.status = .established) (hmid : midTier.status = .established)
    (hheavy : heavyTier.status = .established)
    (hundet : undeterminedTier.status = .undetermined) :
    (threeTierOutcome act midTrigger heavier baseTier midTier heavyTier undeterminedTier).status = .established ↔
      act = .established ∧ ((midTrigger = .negated ∧ heavier = .negated) ∨
        (midTrigger = .established ∧ (heavier = .established ∨ heavier = .negated))) := by
  cases act <;> cases midTrigger <;> cases heavier <;>
    simp [threeTierOutcome, hbase, hmid, hheavy, hundet]

@[legal_auxiliary "数量门槛边界：负数未定、门槛前一单位确立、恰达门槛否定"]
theorem quantityBelow_boundaries :
    quantityBelow (-1) 500 = .undetermined ∧ quantityBelow 0 500 = .established ∧ quantityBelow 499 500 = .established ∧
    quantityBelow 500 500 = .negated ∧ quantityBelow 199999 200000 = .established ∧
    quantityBelow 200000 200000 = .negated ∧ quantityBelow 9999 10000 = .established ∧
    quantityBelow 10000 10000 = .negated := by
  decide

@[legal_auxiliary "数量守卫负数保留未定，供各条刻画证明"]
theorem quantityGuarded_status_established_iff (amount : Int) (outcome undeterminedTier : PenaltyOutcome)
    (hundet : undeterminedTier.status = .undetermined) :
    (quantityGuarded amount outcome undeterminedTier).status = .established ↔
      0 ≤ amount ∧ outcome.status = .established := by
  unfold quantityGuarded
  by_cases h : amount < 0
  · simp [h, hundet, Int.not_le.mpr h]
  · simp [h, Int.not_lt.mp h]


@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 75, "1"⟩, "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "刻划、涂污或者以其他方式故意损坏国家保护的文物、名胜古迹，或者违反国家规定，在文物保护单位附近进行爆破、钻探、挖掘等活动，危及文物安全两类行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款。"
     scopeNote := "只核第75条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，刻划、涂污、其他方式故意损坏与国家保护的文物、名胜古迹对象、违反国家规定与爆破钻探挖掘等活动及危及文物安全分别入参，「等活动」完整范围待法学复核；基础档警告或者罚款替代，情节较重档并处罚款且有五百元下限，情节较重未定时档位未定。"
     externalFacts := ["是否刻划国家保护的文物或者名胜古迹", "是否涂污国家保护的文物或者名胜古迹", "是否以其他方式故意损坏国家保护的文物或者名胜古迹", "所涉对象是否为国家保护的文物或者名胜古迹", "是否违反国家规定", "是否在文物保护单位附近进行爆破活动", "是否在文物保护单位附近进行钻探活动", "是否在文物保护单位附近进行挖掘活动", "是否危及文物安全", "情节是否较重"] },
   fun carve deface otherDamage protectedObject violateStateRules blasting drilling excavating endangerSafety heavier => tierOutcome ((((carve.or deface).or otherDamage).and protectedObject).or ((violateStateRules.and ((blasting.or drilling).or excavating)).and endangerSafety)) (heavier) ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 50000, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article75_established :
    article75.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article75.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 50000, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article75_gates :
    (article75.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article75.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article75.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article75_characterization (carve : FactStatus) (deface : FactStatus) (otherDamage : FactStatus) (protectedObject : FactStatus) (violateStateRules : FactStatus) (blasting : FactStatus) (drilling : FactStatus) (excavating : FactStatus) (endangerSafety : FactStatus) (heavier : FactStatus) :
    ((article75.expected carve deface otherDamage protectedObject violateStateRules blasting drilling excavating endangerSafety heavier).status = .established ↔
      ((((carve.or deface).or otherDamage).and protectedObject).or ((violateStateRules.and ((blasting.or drilling).or excavating)).and endangerSafety)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article76 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 76, "1"⟩, "有下列行为之一的，处一千元以上二千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："⟩
     methods := [.literal]
     conclusion := "偷开他人机动车，或者未取得驾驶证驾驶或者偷开他人航空器、机动船舶两类行为之一的，处一千元以上二千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第76条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，偷开机动车、未取得驾驶证与驾驶航空器机动船舶、偷开航空器机动船舶分别入参，未取得驾驶证只门控驾驶分支、不门控偷开分支；基础档只处罚款并有一千元下限，情节严重档可以并处罚款，情节严重未定时档位未定。"
     externalFacts := ["是否偷开他人机动车", "是否未取得驾驶证", "是否驾驶他人航空器", "是否驾驶他人机动船舶", "是否偷开他人航空器", "是否偷开他人机动船舶", "情节是否严重"] },
   fun stealDriveMotorVehicle noLicense driveAircraft driveShip stealAircraft stealShip serious => tierOutcome ((stealDriveMotorVehicle.or (noLicense.and (driveAircraft.or driveShip))).or (stealAircraft.or stealShip)) (serious) ⟨.established, 0, 0, 100000, 200000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article76_established :
    article76.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 100000, 200000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article76.expected .established .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article76_gates :
    (article76.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article76.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article76.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article76_characterization (stealDriveMotorVehicle : FactStatus) (noLicense : FactStatus) (driveAircraft : FactStatus) (driveShip : FactStatus) (stealAircraft : FactStatus) (stealShip : FactStatus) (serious : FactStatus) :
    ((article76.expected stealDriveMotorVehicle noLicense driveAircraft driveShip stealAircraft stealShip serious).status = .established ↔
      ((stealDriveMotorVehicle.or (noLicense.and (driveAircraft.or driveShip))).or (stealAircraft.or stealShip)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 77, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："⟩
     methods := [.literal]
     conclusion := "故意破坏、污损他人坟墓或者毁坏、丢弃他人尸骨、骨灰，或者在公共场所停放尸体或者因停放尸体影响他人正常生活、工作秩序，不听劝阻两类行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第77条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，破坏污损坟墓、毁坏丢弃尸骨骨灰、公共场所停放尸体、停放尸体影响正常生活工作秩序与不听劝阻分别入参，不听劝阻只门控停放尸体分支；情节严重档可以并处罚款，情节严重未定时档位未定。"
     externalFacts := ["是否故意破坏他人坟墓", "是否故意污损他人坟墓", "是否毁坏他人尸骨或者骨灰", "是否丢弃他人尸骨或者骨灰", "是否在公共场所停放尸体", "是否因停放尸体影响他人正常生活或者工作秩序", "是否不听劝阻", "情节是否严重"] },
   fun destroyGrave defileGrave destroyRemains discardRemains placeCorpsePublic placeCorpseAffectOrder refuseAdvice serious => tierOutcome ((((destroyGrave.or defileGrave).or destroyRemains).or discardRemains).or ((placeCorpsePublic.or placeCorpseAffectOrder).and refuseAdvice)) (serious) ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article77_established :
    article77.expected .established .established .established .established .established .established .established .negated = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article77.expected .established .established .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article77_gates :
    (article77.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article77.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article77.expected .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article77_characterization (destroyGrave : FactStatus) (defileGrave : FactStatus) (destroyRemains : FactStatus) (discardRemains : FactStatus) (placeCorpsePublic : FactStatus) (placeCorpseAffectOrder : FactStatus) (refuseAdvice : FactStatus) (serious : FactStatus) :
    ((article77.expected destroyGrave defileGrave destroyRemains discardRemains placeCorpsePublic placeCorpseAffectOrder refuseAdvice serious).status = .established ↔
      ((((destroyGrave.or defileGrave).or destroyRemains).or discardRemains).or ((placeCorpsePublic.or placeCorpseAffectOrder).and refuseAdvice)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article78Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 78, "1"⟩, "卖淫、嫖娼的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "卖淫、嫖娼的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第78条第1款两档；卖淫与嫖娼逐项独立入参、任一确立即可；基础档可以并处罚款，情节较轻档拘留或者罚款替代、五日以下下限以零日计，情节较轻未定时档位未定。"
     externalFacts := ["是否卖淫", "是否嫖娼", "情节是否较轻"] },
   fun sellSex buySex minor => tierOutcome (sellSex.or buySex) (minor) ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article78Paragraph1_established :
    article78Paragraph1.expected .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article78Paragraph1.expected .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article78Paragraph1_gates :
    (article78Paragraph1.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article78Paragraph1.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article78Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article78Paragraph1_characterization (sellSex : FactStatus) (buySex : FactStatus) (minor : FactStatus) :
    ((article78Paragraph1.expected sellSex buySex minor).status = .established ↔
      (sellSex.or buySex) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article78Paragraph2 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 78, "2"⟩, "在公共场所拉客招嫖的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "在公共场所拉客招嫖的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第78条第2款单档；在公共场所与拉客招嫖须同时确立；拘留或者罚款替代、五日以下下限以零日计。"
     externalFacts := ["是否在公共场所", "是否拉客招嫖"] },
   fun publicPlace solicitProstitution => singleOutcome (publicPlace.and solicitProstitution) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article78Paragraph2_established :
    article78Paragraph2.expected .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article78Paragraph2_gates :
    (article78Paragraph2.expected .undetermined .undetermined).status = .undetermined ∧
    (article78Paragraph2.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article78Paragraph2.expected .negated .negated).status = .negated := by
  decide

theorem article78Paragraph2_characterization (publicPlace : FactStatus) (solicitProstitution : FactStatus) :
    ((article78Paragraph2.expected publicPlace solicitProstitution).status = .established ↔
      (publicPlace.and solicitProstitution) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 79, "1"⟩, "引诱、容留、介绍他人卖淫的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "引诱、容留、介绍他人卖淫的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"
     scopeNote := "只核第79条两档；引诱、容留、介绍他人卖淫逐项独立入参、任一确立即可；基础档可以并处罚款，情节较轻档拘留或者罚款替代且罚款有一千元下限、五日以下下限以零日计，情节较轻未定时档位未定。"
     externalFacts := ["是否引诱他人卖淫", "是否容留他人卖淫", "是否介绍他人卖淫", "情节是否较轻"] },
   fun induce harbor introduce minor => tierOutcome ((induce.or harbor).or introduce) (minor) ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 100000, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article79_established :
    article79.expected .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article79.expected .established .established .established .established = ⟨.established, 0, 5, 100000, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article79_gates :
    (article79.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article79.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article79.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article79_characterization (induce : FactStatus) (harbor : FactStatus) (introduce : FactStatus) (minor : FactStatus) :
    ((article79.expected induce harbor introduce minor).status = .established ↔
      ((induce.or harbor).or introduce) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article80Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 80, "1"⟩, "制作、运输、复制、出售、出租淫秽的书刊、图片、影片、音像制品等淫秽物品或者利用信息网络、电话以及其他通讯工具传播淫秽信息的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "制作、运输、复制、出售、出租淫秽的书刊、图片、影片、音像制品等淫秽物品或者利用信息网络、电话以及其他通讯工具传播淫秽信息的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上三千元以下罚款。"
     scopeNote := "只核第80条第1款两档；制作运输复制出售出租与淫秽物品对象、信息网络电话其他通讯工具与传播淫秽信息逐项独立入参，「等淫秽物品」与「其他通讯工具」完整范围待法学复核；基础档可以并处罚款，情节较轻档拘留或者罚款替代且罚款有一千元下限，情节较轻未定时档位未定。"
     externalFacts := ["是否制作淫秽物品", "是否运输淫秽物品", "是否复制淫秽物品", "是否出售淫秽物品", "是否出租淫秽物品", "所涉是否为淫秽的书刊、图片、影片、音像制品等淫秽物品", "是否利用信息网络传播淫秽信息", "是否利用电话传播淫秽信息", "是否利用其他通讯工具传播淫秽信息", "所传播是否为淫秽信息", "情节是否较轻"] },
   fun makeItem transportItem copyItem sellItem rentItem obsceneItem viaNetwork viaPhone viaOtherTool obsceneInfo minor => tierOutcome ((((((makeItem.or transportItem).or copyItem).or sellItem).or rentItem).and obsceneItem).or (((viaNetwork.or viaPhone).or viaOtherTool).and obsceneInfo)) (minor) ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article80Paragraph1_established :
    article80Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article80Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 0, 5, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article80Paragraph1_gates :
    (article80Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article80Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article80Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article80Paragraph1_characterization (makeItem : FactStatus) (transportItem : FactStatus) (copyItem : FactStatus) (sellItem : FactStatus) (rentItem : FactStatus) (obsceneItem : FactStatus) (viaNetwork : FactStatus) (viaPhone : FactStatus) (viaOtherTool : FactStatus) (obsceneInfo : FactStatus) (minor : FactStatus) :
    ((article80Paragraph1.expected makeItem transportItem copyItem sellItem rentItem obsceneItem viaNetwork viaPhone viaOtherTool obsceneInfo minor).status = .established ↔
      ((((((makeItem.or transportItem).or copyItem).or sellItem).or rentItem).and obsceneItem).or (((viaNetwork.or viaPhone).or viaOtherTool).and obsceneInfo)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article80Paragraph2 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 80, "2"⟩, "前款规定的淫秽物品或者淫秽信息中涉及未成年人的，从重处罚。"⟩
     methods := [.literal]
     conclusion := "前款规定的淫秽物品或者淫秽信息中涉及未成年人的，从重处罚。"
     scopeNote := "只核第80条第2款从重处罚触发；前款规定的淫秽物品或者淫秽信息与涉及未成年人须同时确立，第一项附随结论为从重处罚，从重幅度依第80条第1款档次与总则规定、本模型不另设数值档次，数值字段为零不表示无处罚。"
     externalFacts := ["是否为前款规定的淫秽物品或者淫秽信息", "是否涉及未成年人"] },
   fun priorParagraphItemOrInfo involvesMinor => singleOutcome (priorParagraphItemOrInfo.and involvesMinor) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article80Paragraph2_established :
    article80Paragraph2.expected .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article80Paragraph2_gates :
    (article80Paragraph2.expected .undetermined .undetermined).status = .undetermined ∧
    (article80Paragraph2.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article80Paragraph2.expected .negated .negated).status = .negated := by
  decide

theorem article80Paragraph2_characterization (priorParagraphItemOrInfo : FactStatus) (involvesMinor : FactStatus) :
    ((article80Paragraph2.expected priorParagraphItemOrInfo involvesMinor).status = .established ↔
      (priorParagraphItemOrInfo.and involvesMinor) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article81Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 81, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款："⟩
     methods := [.literal]
     conclusion := "组织播放淫秽音像，组织或者进行淫秽表演，或者参与聚众淫乱活动三类行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款。"
     scopeNote := "只核第81条第1款单档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，组织播放、组织表演、进行表演、参与聚众淫乱活动分别入参；并处罚款且有一千元下限。"
     externalFacts := ["是否组织播放淫秽音像", "是否组织淫秽表演", "是否进行淫秽表演", "是否参与聚众淫乱活动"] },
   fun organizePlay organizePerform perform participateGroup => singleOutcome (((organizePlay.or organizePerform).or perform).or participateGroup) ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article81Paragraph1_established :
    article81Paragraph1.expected .established .established .established .established = ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article81Paragraph1_gates :
    (article81Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article81Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article81Paragraph1.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article81Paragraph1_characterization (organizePlay : FactStatus) (organizePerform : FactStatus) (perform : FactStatus) (participateGroup : FactStatus) :
    ((article81Paragraph1.expected organizePlay organizePerform perform participateGroup).status = .established ↔
      (((organizePlay.or organizePerform).or perform).or participateGroup) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article81Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 81, "2"⟩, "明知他人从事前款活动，为其提供条件的，依照前款的规定处罚。"⟩
     methods := [.literal]
     conclusion := "明知他人从事前款活动，为其提供条件的，依照前款的规定处罚。"
     scopeNote := "只核第81条第2款转致前款档次；明知、他人从事前款活动、为其提供条件须同时确立，第一项附随结论为依照前款规定处罚，拘留与并处罚款区间同第81条第1款。"
     externalFacts := ["是否明知", "他人是否从事前款活动", "是否为其提供条件"] },
   fun knowing othersPriorAct provideCondition => singleOutcome ((knowing.and othersPriorAct).and provideCondition) ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article81Paragraph2_established :
    article81Paragraph2.expected .established .established .established = ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .established, .negated⟩ := by
  decide

theorem article81Paragraph2_gates :
    (article81Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article81Paragraph2.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article81Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article81Paragraph2_characterization (knowing : FactStatus) (othersPriorAct : FactStatus) (provideCondition : FactStatus) :
    ((article81Paragraph2.expected knowing othersPriorAct provideCondition).status = .established ↔
      ((knowing.and othersPriorAct).and provideCondition) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article81Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 81, "3"⟩, "组织未成年人从事第一款活动的，从重处罚。"⟩
     methods := [.literal]
     conclusion := "组织未成年人从事第一款活动的，从重处罚。"
     scopeNote := "只核第81条第3款从重处罚触发；组织、未成年人、从事第一款活动须同时确立，第一项附随结论为从重处罚，从重幅度依第81条第1款档次与总则规定、本模型不另设数值档次，数值字段为零不表示无处罚。"
     externalFacts := ["是否组织", "所组织是否为未成年人", "是否从事第一款活动"] },
   fun organize minorPerson priorParagraphAct => singleOutcome ((organize.and minorPerson).and priorParagraphAct) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article81Paragraph3_established :
    article81Paragraph3.expected .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article81Paragraph3_gates :
    (article81Paragraph3.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article81Paragraph3.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article81Paragraph3.expected .negated .negated .negated).status = .negated := by
  decide

theorem article81Paragraph3_characterization (organize : FactStatus) (minorPerson : FactStatus) (priorParagraphAct : FactStatus) :
    ((article81Paragraph3.expected organize minorPerson priorParagraphAct).status = .established ↔
      ((organize.and minorPerson).and priorParagraphAct) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 82, "1"⟩, "以营利为目的，为赌博提供条件的，或者参与赌博赌资较大的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "以营利为目的，为赌博提供条件的，或者参与赌博赌资较大的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"
     scopeNote := "只核第82条两档；以营利为目的只门控为赌博提供条件分支，参与赌博与赌资较大须同时确立，「赌资较大」条文未给数值门槛、作外部事实入参不虚构金额界限；基础档拘留或者罚款替代、五日以下下限以零日计，情节严重档并处罚款且有一千元下限，情节严重未定时档位未定。"
     externalFacts := ["是否以营利为目的", "是否为赌博提供条件", "是否参与赌博", "赌资是否较大", "情节是否严重"] },
   fun profitPurpose provideGamblingCondition participateGambling largeStake serious => tierOutcome ((profitPurpose.and provideGamblingCondition).or (participateGambling.and largeStake)) (serious) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 100000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article82_established :
    article82.expected .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article82.expected .established .established .established .established .established = ⟨.established, 10, 15, 100000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article82.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article82_characterization (profitPurpose : FactStatus) (provideGamblingCondition : FactStatus) (participateGambling : FactStatus) (largeStake : FactStatus) (serious : FactStatus) :
    ((article82.expected profitPurpose provideGamblingCondition participateGambling largeStake serious).status = .established ↔
      ((profitPurpose.and provideGamblingCondition).or (participateGambling.and largeStake)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article83Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 83, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "非法种植罂粟不满五百株或者其他少量毒品原植物，非法买卖、运输、携带、持有少量未经灭活的罂粟等毒品原植物种子或者幼苗，或者非法运输、买卖、储存、使用少量罂粟壳三类行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第83条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，罂粟株数以整数株入参并以不满五百株为界、负数属非法输入保留未定不落否定分支，其他少量毒品原植物、种子幼苗四类行为与少量未经灭活限定、罂粟壳四类行为与少量限定分别入参，「少量」条文未给数值门槛作外部事实入参；基础档可以并处罚款，情节较轻档拘留或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否非法种植罂粟", "非法种植罂粟株数（整数株）", "是否非法种植其他少量毒品原植物", "是否非法买卖罂粟等毒品原植物种子或者幼苗", "是否非法运输罂粟等毒品原植物种子或者幼苗", "是否非法携带罂粟等毒品原植物种子或者幼苗", "是否非法持有罂粟等毒品原植物种子或者幼苗", "所涉是否为少量未经灭活的罂粟等毒品原植物种子或者幼苗", "是否非法运输罂粟壳", "是否非法买卖罂粟壳", "是否非法储存罂粟壳", "是否非法使用罂粟壳", "所涉是否为少量罂粟壳", "情节是否较轻"] },
   fun plantPoppy poppyCount plantOtherSmall tradeSeed transportSeed carrySeed holdSeed smallUninactivatedSeed transportShell tradeShell storeShell useShell smallShell minor => quantityGuarded poppyCount (tierOutcome ((((plantPoppy.and (quantityBelow poppyCount 500)).or plantOtherSmall).or ((((tradeSeed.or transportSeed).or carrySeed).or holdSeed).and smallUninactivatedSeed)).or ((((transportShell.or tradeShell).or storeShell).or useShell).and smallShell)) (minor) ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩) ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article83Paragraph1_established :
    article83Paragraph1.expected .established 499 .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article83Paragraph1.expected .established 499 .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article83Paragraph1_gates :
    (article83Paragraph1.expected .undetermined (-1) .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article83Paragraph1.expected .undetermined (-1) .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article83Paragraph1.expected .negated 500 .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article83Paragraph1_characterization (plantPoppy : FactStatus) (poppyCount : Int) (plantOtherSmall : FactStatus) (tradeSeed : FactStatus) (transportSeed : FactStatus) (carrySeed : FactStatus) (holdSeed : FactStatus) (smallUninactivatedSeed : FactStatus) (transportShell : FactStatus) (tradeShell : FactStatus) (storeShell : FactStatus) (useShell : FactStatus) (smallShell : FactStatus) (minor : FactStatus) :
    ((article83Paragraph1.expected plantPoppy poppyCount plantOtherSmall tradeSeed transportSeed carrySeed holdSeed smallUninactivatedSeed transportShell tradeShell storeShell useShell smallShell minor).status = .established ↔
      0 ≤ poppyCount ∧ (((((plantPoppy.and (quantityBelow poppyCount 500)).or plantOtherSmall).or ((((tradeSeed.or transportSeed).or carrySeed).or holdSeed).and smallUninactivatedSeed)).or ((((transportShell.or tradeShell).or storeShell).or useShell).and smallShell)) = .established ∧ ((minor) = .established ∨ (minor) = .negated))) := by
  exact (quantityGuarded_status_established_iff _ _ _ rfl).trans (and_congr_right fun _ => tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl)

@[legal_model] def article83Paragraph2 :
    LegalModel (FactStatus → Int → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 83, "2"⟩, "有前款第一项行为，在成熟前自行铲除的，不予处罚。"⟩
     methods := [.literal]
     conclusion := "有前款第一项行为，在成熟前自行铲除的，不予处罚。"
     scopeNote := "只核第83条第2款不予处罚触发；前款第一项行为即非法种植罂粟不满五百株或者其他少量毒品原植物，罂粟株数以整数株入参、负数属非法输入保留未定不落否定分支，在成熟前与自行铲除须同时确立，第一项附随结论为不予处罚，数值字段为零不表示无结论。"
     externalFacts := ["是否非法种植罂粟", "非法种植罂粟株数（整数株）", "是否非法种植其他少量毒品原植物", "是否在成熟前", "是否自行铲除"] },
   fun plantPoppy poppyCount plantOtherSmall beforeMaturity selfEradicate => quantityGuarded poppyCount (singleOutcome ((((plantPoppy.and (quantityBelow poppyCount 500)).or plantOtherSmall).and beforeMaturity).and selfEradicate) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩) ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article83Paragraph2_established :
    article83Paragraph2.expected .established 499 .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article83Paragraph2_gates :
    (article83Paragraph2.expected .undetermined (-1) .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article83Paragraph2.expected .undetermined (-1) .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article83Paragraph2.expected .negated 500 .negated .negated .negated).status = .negated := by
  decide

theorem article83Paragraph2_characterization (plantPoppy : FactStatus) (poppyCount : Int) (plantOtherSmall : FactStatus) (beforeMaturity : FactStatus) (selfEradicate : FactStatus) :
    ((article83Paragraph2.expected plantPoppy poppyCount plantOtherSmall beforeMaturity selfEradicate).status = .established ↔
      0 ≤ poppyCount ∧ (((((plantPoppy.and (quantityBelow poppyCount 500)).or plantOtherSmall).and beforeMaturity).and selfEradicate) = .established)) := by
  exact (quantityGuarded_status_established_iff _ _ _ rfl).trans (and_congr_right fun _ => singleOutcome_status_established_iff _ _ _ rfl rfl)

@[legal_model] def article84Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → Int → FactStatus → Int → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 84, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "非法持有鸦片不满二百克、海洛因或者甲基苯丙胺不满十克或者其他少量毒品，向他人提供毒品，吸食、注射毒品，或者胁迫、欺骗医务人员开具麻醉药品、精神药品四类行为之一的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第84条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，鸦片、海洛因、甲基苯丙胺持有量以整数毫克入参并分别以不满二百克、不满十克、不满十克为界、负数属非法输入保留未定不落否定分支，其他少量毒品、向他人提供、吸食注射、胁迫欺骗医务人员开具麻醉药品精神药品分别入参；基础档可以并处罚款，情节较轻档拘留或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否非法持有鸦片", "非法持有鸦片量（整数毫克）", "是否非法持有海洛因", "非法持有海洛因量（整数毫克）", "是否非法持有甲基苯丙胺", "非法持有甲基苯丙胺量（整数毫克）", "是否非法持有其他少量毒品", "是否向他人提供毒品", "是否吸食毒品", "是否注射毒品", "是否胁迫医务人员开具麻醉药品或者精神药品", "是否欺骗医务人员开具麻醉药品或者精神药品", "情节是否较轻"] },
   fun holdOpium opiumMg holdHeroin heroinMg holdMeth methMg holdOtherSmall provideDrug smokeDrug injectDrug coerceMedical deceiveMedical minor => quantityGuarded opiumMg (quantityGuarded heroinMg (quantityGuarded methMg (tierOutcome ((((((holdOpium.and (quantityBelow opiumMg 200000)).or (holdHeroin.and (quantityBelow heroinMg 10000))).or (holdMeth.and (quantityBelow methMg 10000))).or holdOtherSmall).or provideDrug).or ((smokeDrug.or injectDrug).or (coerceMedical.or deceiveMedical))) (minor) ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩) ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩) ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩) ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article84Paragraph1_established :
    article84Paragraph1.expected .established 199999 .established 9999 .established 9999 .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article84Paragraph1.expected .established 199999 .established 9999 .established 9999 .established .established .established .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article84Paragraph1_gates :
    (article84Paragraph1.expected .undetermined (-1) .undetermined (-1) .undetermined (-1) .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article84Paragraph1.expected .undetermined (-1) .undetermined (-1) .undetermined (-1) .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article84Paragraph1.expected .negated 200000 .negated 10000 .negated 10000 .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article84Paragraph1_characterization (holdOpium : FactStatus) (opiumMg : Int) (holdHeroin : FactStatus) (heroinMg : Int) (holdMeth : FactStatus) (methMg : Int) (holdOtherSmall : FactStatus) (provideDrug : FactStatus) (smokeDrug : FactStatus) (injectDrug : FactStatus) (coerceMedical : FactStatus) (deceiveMedical : FactStatus) (minor : FactStatus) :
    ((article84Paragraph1.expected holdOpium opiumMg holdHeroin heroinMg holdMeth methMg holdOtherSmall provideDrug smokeDrug injectDrug coerceMedical deceiveMedical minor).status = .established ↔
      0 ≤ opiumMg ∧ 0 ≤ heroinMg ∧ 0 ≤ methMg ∧ (((((((holdOpium.and (quantityBelow opiumMg 200000)).or (holdHeroin.and (quantityBelow heroinMg 10000))).or (holdMeth.and (quantityBelow methMg 10000))).or holdOtherSmall).or provideDrug).or ((smokeDrug.or injectDrug).or (coerceMedical.or deceiveMedical))) = .established ∧ ((minor) = .established ∨ (minor) = .negated))) := by
  exact (quantityGuarded_status_established_iff _ _ _ rfl).trans (and_congr_right fun _ => (quantityGuarded_status_established_iff _ _ _ rfl).trans (and_congr_right fun _ => (quantityGuarded_status_established_iff _ _ _ rfl).trans (and_congr_right fun _ => tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl)))

@[legal_model] def article84Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 84, "2"⟩, "聚众、组织吸食、注射毒品的，对首要分子、组织者依照前款的规定从重处罚。"⟩
     methods := [.literal]
     conclusion := "聚众、组织吸食、注射毒品的，对首要分子、组织者依照前款的规定从重处罚。"
     scopeNote := "只核第84条第2款从重处罚触发；聚众或者组织、吸食或者注射毒品、首要分子或者组织者主体逐项独立入参，第一项附随结论为依照前款规定从重处罚，从重幅度依第84条第1款档次与总则规定、本模型不另设数值档次，数值字段为零不表示无处罚。"
     externalFacts := ["是否聚众吸食或者注射毒品", "是否组织吸食或者注射毒品", "是否为首要分子", "是否为组织者"] },
   fun gather organize ringleader organizer => singleOutcome ((gather.or organize).and (ringleader.or organizer)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article84Paragraph2_established :
    article84Paragraph2.expected .established .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article84Paragraph2_gates :
    (article84Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article84Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article84Paragraph2.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article84Paragraph2_characterization (gather : FactStatus) (organize : FactStatus) (ringleader : FactStatus) (organizer : FactStatus) :
    ((article84Paragraph2.expected gather organize ringleader organizer).status = .established ↔
      ((gather.or organize).and (ringleader.or organizer)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article84Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 84, "3"⟩, "吸食、注射毒品的，可以同时责令其六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员。违反规定的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "吸食、注射毒品的，可以同时责令其六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员。违反规定的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第84条第3款两档；吸食与注射逐项独立入参，第一项附随结论为可以同时责令六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员之资格、非必然责令，责令期限六个月至一年以内由外部事实限定来源为本款责令；已被本款责令与违反规定须同时确立才进入拘留或者罚款替代档、五日以下下限以零日计，违反规定未定时档位未定。"
     externalFacts := ["是否吸食毒品", "是否注射毒品", "是否已被依照本款责令六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员", "是否违反本款责令规定"] },
   fun smokeDrug injectDrug orderImposed violateOrder => tierOutcome (smokeDrug.or injectDrug) (orderImposed.and violateOrder) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article84Paragraph3_established :
    article84Paragraph3.expected .established .established .negated .negated = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ∧
    article84Paragraph3.expected .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article84Paragraph3_gates :
    (article84Paragraph3.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article84Paragraph3.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article84Paragraph3.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article84Paragraph3_characterization (smokeDrug : FactStatus) (injectDrug : FactStatus) (orderImposed : FactStatus) (violateOrder : FactStatus) :
    ((article84Paragraph3.expected smokeDrug injectDrug orderImposed violateOrder).status = .established ↔
      (smokeDrug.or injectDrug) = .established ∧ ((orderImposed.and violateOrder) = .established ∨ (orderImposed.and violateOrder) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article85Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 85, "1"⟩, "引诱、教唆、欺骗或者强迫他人吸食、注射毒品的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "引诱、教唆、欺骗或者强迫他人吸食、注射毒品的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"
     scopeNote := "只核第85条第1款单档；引诱、教唆、欺骗、强迫与他人吸食、注射毒品逐项独立入参，四类行为任一与他人吸食注射任一须同时确立；并处罚款且有一千元下限。"
     externalFacts := ["是否引诱他人吸食或者注射毒品", "是否教唆他人吸食或者注射毒品", "是否欺骗他人吸食或者注射毒品", "是否强迫他人吸食或者注射毒品", "他人是否吸食毒品", "他人是否注射毒品"] },
   fun induce instigate deceive force otherSmoke otherInject => singleOutcome ((((induce.or instigate).or deceive).or force).and (otherSmoke.or otherInject)) ⟨.established, 10, 15, 100000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article85Paragraph1_established :
    article85Paragraph1.expected .established .established .established .established .established .established = ⟨.established, 10, 15, 100000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article85Paragraph1_gates :
    (article85Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article85Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article85Paragraph1.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article85Paragraph1_characterization (induce : FactStatus) (instigate : FactStatus) (deceive : FactStatus) (force : FactStatus) (otherSmoke : FactStatus) (otherInject : FactStatus) :
    ((article85Paragraph1.expected induce instigate deceive force otherSmoke otherInject).status = .established ↔
      ((((induce.or instigate).or deceive).or force).and (otherSmoke.or otherInject)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article85Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 85, "2"⟩, "容留他人吸食、注射毒品或者介绍买卖毒品的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "容留他人吸食、注射毒品或者介绍买卖毒品的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第85条第2款两档；容留他人吸食、容留他人注射、介绍买卖毒品逐项独立入参、任一确立即可；基础档可以并处罚款，情节较轻档拘留或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否容留他人吸食毒品", "是否容留他人注射毒品", "是否介绍买卖毒品", "情节是否较轻"] },
   fun harborSmoke harborInject introduceTrade minor => tierOutcome ((harborSmoke.or harborInject).or introduceTrade) (minor) ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article85Paragraph2_established :
    article85Paragraph2.expected .established .established .established .negated = ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article85Paragraph2.expected .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article85Paragraph2_gates :
    (article85Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article85Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article85Paragraph2.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article85Paragraph2_characterization (harborSmoke : FactStatus) (harborInject : FactStatus) (introduceTrade : FactStatus) (minor : FactStatus) :
    ((article85Paragraph2.expected harborSmoke harborInject introduceTrade minor).status = .established ↔
      ((harborSmoke.or harborInject).or introduceTrade) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article86 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 86, "1"⟩, "违反国家规定，非法生产、经营、购买、运输用于制造毒品的原料、配剂的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "违反国家规定，非法生产、经营、购买、运输用于制造毒品的原料、配剂的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     scopeNote := "只核第86条两档；违反国家规定、非法生产经营购买运输、用于制造毒品的原料配剂对象逐项独立入参；两档均只处拘留，情节较轻未定时档位未定。"
     externalFacts := ["是否违反国家规定", "是否非法生产用于制造毒品的原料或者配剂", "是否非法经营用于制造毒品的原料或者配剂", "是否非法购买用于制造毒品的原料或者配剂", "是否非法运输用于制造毒品的原料或者配剂", "所涉是否为用于制造毒品的原料或者配剂", "情节是否较轻"] },
   fun violateStateRules produce operate buy transport precursor minor => tierOutcome ((violateStateRules.and (((produce.or operate).or buy).or transport)).and precursor) (minor) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article86_established :
    article86.expected .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article86.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article86_gates :
    (article86.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article86.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article86.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article86_characterization (violateStateRules : FactStatus) (produce : FactStatus) (operate : FactStatus) (buy : FactStatus) (transport : FactStatus) (precursor : FactStatus) (minor : FactStatus) :
    ((article86.expected violateStateRules produce operate buy transport precursor minor).status = .established ↔
      ((violateStateRules.and (((produce.or operate).or buy).or transport)).and precursor) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article87 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 87, "1"⟩, "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处吸毒、赌博、卖淫、嫖娼活动时，为违法犯罪行为人通风报信的，或者以其他方式为上述活动提供条件的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处吸毒、赌博、卖淫、嫖娼活动时，为违法犯罪行为人通风报信的，或者以其他方式为上述活动提供条件的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"
     scopeNote := "只核第87条两档；旅馆业饮食服务业文化娱乐业出租汽车业等单位人员主体、查处吸毒赌博卖淫嫖娼活动、通风报信或者其他方式提供条件逐项独立入参，「等单位」完整范围待法学复核；情节较轻档拘留或者罚款替代且罚款有一千元下限，情节较轻未定时档位未定。"
     externalFacts := ["是否为旅馆业单位的人员", "是否为饮食服务业单位的人员", "是否为文化娱乐业单位的人员", "是否为出租汽车业单位的人员", "是否在公安机关查处吸毒活动时", "是否在公安机关查处赌博活动时", "是否在公安机关查处卖淫、嫖娼活动时", "是否为违法犯罪行为人通风报信", "是否以其他方式为上述活动提供条件", "情节是否较轻"] },
   fun hotelStaff cateringStaff entertainmentStaff taxiStaff inspectDrugUse inspectGambling inspectProstitution tipOff provideConditionOtherWay minor => tierOutcome (((((hotelStaff.or cateringStaff).or entertainmentStaff).or taxiStaff).and ((inspectDrugUse.or inspectGambling).or inspectProstitution)).and (tipOff.or provideConditionOtherWay)) (minor) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 100000, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article87_established :
    article87.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article87.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, 0, 5, 100000, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article87_gates :
    (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article87.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article87_characterization (hotelStaff : FactStatus) (cateringStaff : FactStatus) (entertainmentStaff : FactStatus) (taxiStaff : FactStatus) (inspectDrugUse : FactStatus) (inspectGambling : FactStatus) (inspectProstitution : FactStatus) (tipOff : FactStatus) (provideConditionOtherWay : FactStatus) (minor : FactStatus) :
    ((article87.expected hotelStaff cateringStaff entertainmentStaff taxiStaff inspectDrugUse inspectGambling inspectProstitution tipOff provideConditionOtherWay minor).status = .established ↔
      (((((hotelStaff.or cateringStaff).or entertainmentStaff).or taxiStaff).and ((inspectDrugUse.or inspectGambling).or inspectProstitution)).and (tipOff.or provideConditionOtherWay)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article88 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 88, "1"⟩, "违反关于社会生活噪声污染防治的法律法规规定，产生社会生活噪声，经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止，继续干扰他人正常生活、工作和学习的，处五日以下拘留或者一千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违反关于社会生活噪声污染防治的法律法规规定，产生社会生活噪声，经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止，继续干扰他人正常生活、工作和学习的，处五日以下拘留或者一千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第88条两档；违反噪声污染防治法律法规、产生社会生活噪声、经依法劝阻调解处理未能制止、继续干扰正常生活工作学习逐项独立入参；基础档拘留或者罚款替代、五日以下下限以零日计，情节严重档可以并处罚款，情节严重未定时档位未定。"
     externalFacts := ["是否违反关于社会生活噪声污染防治的法律法规规定", "是否产生社会生活噪声", "是否经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止", "是否继续干扰他人正常生活", "是否继续干扰他人正常工作", "是否继续干扰他人正常学习", "情节是否严重"] },
   fun violateNoiseRules produceNoise persuasionFailed interfereLife interfereWork interfereStudy serious => tierOutcome (((violateNoiseRules.and produceNoise).and persuasionFailed).and ((interfereLife.or interfereWork).or interfereStudy)) (serious) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article88_established :
    article88.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article88.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article88_gates :
    (article88.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article88.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article88.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article88_characterization (violateNoiseRules : FactStatus) (produceNoise : FactStatus) (persuasionFailed : FactStatus) (interfereLife : FactStatus) (interfereWork : FactStatus) (interfereStudy : FactStatus) (serious : FactStatus) :
    ((article88.expected violateNoiseRules produceNoise persuasionFailed interfereLife interfereWork interfereStudy serious).status = .established ↔
      (((violateNoiseRules.and produceNoise).and persuasionFailed).and ((interfereLife.or interfereWork).or interfereStudy)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article89Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 89, "1"⟩, "饲养动物，干扰他人正常生活的，处警告；警告后不改正的，或者放任动物恐吓他人的，处一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "饲养动物，干扰他人正常生活的，处警告；警告后不改正的，或者放任动物恐吓他人的，处一千元以下罚款。"
     scopeNote := "只核第89条第1款两档；饲养动物与干扰他人正常生活、警告后不改正、放任动物恐吓他人逐项独立入参，放任动物恐吓他人为并列独立触发、不以饲养干扰为前提；基础档第一项附随结论为处警告，第二档只处罚款，警告后不改正与放任恐吓均未定时档位未定。"
     externalFacts := ["是否饲养动物", "是否干扰他人正常生活", "是否警告后不改正", "是否放任动物恐吓他人"] },
   fun keepAnimal interfereLife warnedNoCorrect allowIntimidate => tierOutcome ((keepAnimal.and interfereLife).or allowIntimidate) (warnedNoCorrect.or allowIntimidate) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.established, 0, 0, 0, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article89Paragraph1_established :
    article89Paragraph1.expected .established .established .negated .negated = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ∧
    article89Paragraph1.expected .established .established .established .established = ⟨.established, 0, 0, 0, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article89Paragraph1_gates :
    (article89Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article89Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article89Paragraph1.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article89Paragraph1_characterization (keepAnimal : FactStatus) (interfereLife : FactStatus) (warnedNoCorrect : FactStatus) (allowIntimidate : FactStatus) :
    ((article89Paragraph1.expected keepAnimal interfereLife warnedNoCorrect allowIntimidate).status = .established ↔
      ((keepAnimal.and interfereLife).or allowIntimidate) = .established ∧ ((warnedNoCorrect.or allowIntimidate) = .established ∨ (warnedNoCorrect.or allowIntimidate) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article89Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 89, "2"⟩, "违反有关法律、法规、规章规定，出售、饲养烈性犬等危险动物的，处警告；警告后不改正的，或者致使动物伤害他人的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "违反有关法律、法规、规章规定，出售、饲养烈性犬等危险动物的，处警告；警告后不改正的，或者致使动物伤害他人的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第89条第2款三档；违反有关法律法规章规定、出售饲养、烈性犬等危险动物、警告后不改正、致使动物伤害他人、情节较重逐项独立入参，「等危险动物」完整范围待法学复核；基础档第一项附随结论为处警告，中档拘留或者罚款替代、五日以下下限以零日计，情节较重档只在中档触发确立时进入、情节较重确立而中档触发否定之组合保留未定待法学复核，任一档位事实未定且可能影响档位时档位未定。"
     externalFacts := ["是否违反有关法律、法规、规章规定", "是否出售烈性犬等危险动物", "是否饲养烈性犬等危险动物", "所涉是否为烈性犬等危险动物", "是否警告后不改正", "是否致使动物伤害他人", "情节是否较重"] },
   fun violateRules sellDangerous keepDangerous dangerousAnimal warnedNoCorrect animalHarm heavier => threeTierOutcome ((violateRules.and (sellDangerous.or keepDangerous)).and dangerousAnimal) (warnedNoCorrect.or animalHarm) (heavier) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article89Paragraph2_established :
    article89Paragraph2.expected .established .established .established .established .negated .negated .negated = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ∧
    article89Paragraph2.expected .established .established .established .established .established .negated .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article89Paragraph2.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article89Paragraph2_gates :
    (article89Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article89Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article89Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article89Paragraph2_characterization (violateRules : FactStatus) (sellDangerous : FactStatus) (keepDangerous : FactStatus) (dangerousAnimal : FactStatus) (warnedNoCorrect : FactStatus) (animalHarm : FactStatus) (heavier : FactStatus) :
    ((article89Paragraph2.expected violateRules sellDangerous keepDangerous dangerousAnimal warnedNoCorrect animalHarm heavier).status = .established ↔
      ((violateRules.and (sellDangerous.or keepDangerous)).and dangerousAnimal) = .established ∧ ((warnedNoCorrect.or animalHarm) = .negated ∧ (heavier) = .negated ∨ (warnedNoCorrect.or animalHarm) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated))) := by
  exact threeTierOutcome_status_established_iff _ _ _ _ _ _ _ rfl rfl rfl rfl

@[legal_model] def article89Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 89, "3"⟩, "未对动物采取安全措施，致使动物伤害他人的，处一千元以下罚款；情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "未对动物采取安全措施，致使动物伤害他人的，处一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第89条第3款两档；未对动物采取安全措施与致使动物伤害他人须同时确立；基础档只处罚款，情节较重档只处拘留，情节较重未定时档位未定。"
     externalFacts := ["是否未对动物采取安全措施", "是否致使动物伤害他人", "情节是否较重"] },
   fun noSafetyMeasure animalHarm heavier => tierOutcome (noSafetyMeasure.and animalHarm) (heavier) ⟨.established, 0, 0, 0, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article89Paragraph3_established :
    article89Paragraph3.expected .established .established .negated = ⟨.established, 0, 0, 0, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article89Paragraph3.expected .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article89Paragraph3_gates :
    (article89Paragraph3.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article89Paragraph3.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article89Paragraph3.expected .negated .negated .negated).status = .negated := by
  decide

theorem article89Paragraph3_characterization (noSafetyMeasure : FactStatus) (animalHarm : FactStatus) (heavier : FactStatus) :
    ((article89Paragraph3.expected noSafetyMeasure animalHarm heavier).status = .established ↔
      (noSafetyMeasure.and animalHarm) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article89Paragraph4 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 89, "4"⟩, "驱使动物伤害他人的，依照本法第五十一条的规定处罚。"⟩
     methods := [.literal]
     conclusion := "驱使动物伤害他人的，依照本法第五十一条的规定处罚。"
     scopeNote := "只核第89条第4款转致触发；驱使动物与伤害他人须同时确立，第一项附随结论为依照本法第五十一条规定处罚，本款未设本条处罚档次、数值字段为零不表示无处罚，第五十一条档次不在本专题内重证。"
     externalFacts := ["是否驱使动物", "是否伤害他人"] },
   fun driveAnimal harmOther => singleOutcome (driveAnimal.and harmOther) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article89Paragraph4_established :
    article89Paragraph4.expected .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article89Paragraph4_gates :
    (article89Paragraph4.expected .undetermined .undetermined).status = .undetermined ∧
    (article89Paragraph4.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article89Paragraph4.expected .negated .negated).status = .negated := by
  decide

theorem article89Paragraph4_characterization (driveAnimal : FactStatus) (harmOther : FactStatus) :
    ((article89Paragraph4.expected driveAnimal harmOther).status = .established ↔
      (driveAnimal.and harmOther) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl


theorem article82_profit_purpose_gate :
    (article82.expected .negated .established .negated .negated .negated).status = .negated ∧
    (article82.expected .established .established .negated .negated .negated).fineAlternative = .established ∧
    (article82.expected .negated .negated .established .undetermined .negated).status = .undetermined := by
  decide

theorem article83_poppy_count_boundary :
    (article83Paragraph1.expected .established 499 .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).optionalFine = .established ∧
    (article83Paragraph1.expected .established 500 .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated ∧
    (article83Paragraph1.expected .negated (-1) .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .undetermined := by
  decide

theorem article83_eradication_exemption_gate :
    (article83Paragraph2.expected .established 499 .negated .established .established).firstAncillary = .established ∧
    (article83Paragraph2.expected .established 499 .negated .negated .established).status = .negated ∧
    (article83Paragraph2.expected .established (-1) .established .established .established).status = .undetermined := by
  decide

theorem article84_drug_amount_boundaries :
    (article84Paragraph1.expected .established 199999 .negated 10000 .negated 10000 .negated .negated .negated .negated .negated .negated .negated).optionalFine = .established ∧
    (article84Paragraph1.expected .established 200000 .established 9999 .negated 10000 .negated .negated .negated .negated .negated .negated .negated).optionalFine = .established ∧
    (article84Paragraph1.expected .negated 200000 .negated 10000 .negated 10000 .negated .negated .negated .negated .negated .negated .negated).status = .negated ∧
    (article84Paragraph1.expected .negated (-1) .negated 0 .negated 0 .negated .negated .negated .negated .negated .negated .negated).status = .undetermined := by
  decide

theorem article84_order_violation_requires_order :
    (article84Paragraph3.expected .established .negated .negated .established).firstAncillary = .established ∧
    (article84Paragraph3.expected .established .negated .established .established).fineAlternative = .established ∧
    (article84Paragraph3.expected .established .negated .undetermined .established).status = .undetermined := by
  decide

theorem article89_heavier_without_mid_trigger_undetermined :
    (article89Paragraph2.expected .established .established .negated .established .negated .negated .negated).firstAncillary = .established ∧
    (article89Paragraph2.expected .established .established .negated .established .established .negated .established).detentionMinDays = 5 ∧
    (article89Paragraph2.expected .established .established .negated .established .negated .negated .established).status = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.SocialAdministrationContinued
