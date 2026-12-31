import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十四条：预警劝阻系统、追赃挽损返还与被害人救助

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十四条：

公安机关应当会同金融、电信、网信部门组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统，对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。对电信网络诈骗案件应当加强追赃挽损，完善涉案资金处置制度，及时返还被害人的合法财产。对遭受重大生活困难的被害人，符合国家有关救助条件的，有关方面依照规定给予救助。

本模块核验第34条的三组要件：
预警劝阻：公安机关会同金融、电信、网信部门 ∧ 组织相关机构、经营者等建立预警劝阻系统 ∧ 对预警发现的潜在被害人根据情况及时采取相应劝阻措施 → 第34条第一句要求成立；
追赃挽损：对电信网络诈骗案件加强追赃挽损 ∧ 完善涉案资金处置制度 ∧ 及时返还被害人的合法财产 → 第34条第二句要求成立；
被害人救助：遭受重大生活困难的被害人 ∧ 符合国家有关救助条件 ∧ 有关方面依照规定给予救助 → 第34条第三句要求成立。
“预警劝阻系统”“潜在被害人”“追赃挽损”“涉案资金处置制度”“重大生活困难”“国家有关救助条件”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.VictimAssistance

open CnLaw CnLaw.Organization

/-! ## 一、第34条第一句：预警劝阻系统与劝阻措施 -/

@[legal_model] structure WarningDissuasionFacts where
  /-- 公安机关会同金融、电信、网信部门。 -/
  publicSecurityWithListedDepartments : FactStatus
  /-- 组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统。 -/
  organizesEstablishmentOfWarningDissuasionSystem : FactStatus
  /-- 对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。 -/
  timelyTakesDissuasionMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34WarningDissuasion :
    LegalModel (WarningDissuasionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 34 "1"
       "公安机关应当会同金融、电信、网信部门组织银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者等建立预警劝阻系统，对预警发现的潜在被害人，根据情况及时采取相应劝阻措施。"
     methods := [.literal]
     conclusion := "公安机关会同金融、电信、网信部门 ∧ 组织相关机构、经营者等建立预警劝阻系统 ∧ 对预警发现的潜在被害人根据情况及时采取相应劝阻措施的，第34条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第34条第一句预警劝阻的三要件：“预警劝阻系统”“潜在被害人”“相应劝阻措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公安机关会同金融、电信、网信部门，是否组织相关机构、经营者等建立预警劝阻系统，是否对预警发现的潜在被害人根据情况及时采取相应劝阻措施。"] },
   fun f =>
     (f.publicSecurityWithListedDepartments.and
        f.organizesEstablishmentOfWarningDissuasionSystem).and
       f.timelyTakesDissuasionMeasures⟩

theorem art34_warning_dissuasion_iff (f : WarningDissuasionFacts) :
    art34WarningDissuasion.expected f = .established ↔
      (f.publicSecurityWithListedDepartments = .established ∧
        f.organizesEstablishmentOfWarningDissuasionSystem = .established ∧
        f.timelyTakesDissuasionMeasures = .established) := by
  unfold art34WarningDissuasion
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art34_warning_dissuasion_negated_iff (f : WarningDissuasionFacts) :
    art34WarningDissuasion.expected f = .negated ↔
      (f.publicSecurityWithListedDepartments = .negated ∨
        f.organizesEstablishmentOfWarningDissuasionSystem = .negated ∨
        f.timelyTakesDissuasionMeasures = .negated) := by
  unfold art34WarningDissuasion
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art34_warning_dissuasion_edges :
    art34WarningDissuasion.expected ⟨.established, .established, .established⟩ = .established ∧
    art34WarningDissuasion.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art34WarningDissuasion.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art34WarningDissuasion.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art34WarningDissuasion.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第34条第二句：追赃挽损、资金处置与返还 -/

@[legal_model] structure RecoveryAndReturnFacts where
  /-- 对电信网络诈骗案件加强追赃挽损。 -/
  strengthensRecoveryOfStolenGoodsAndDamages : FactStatus
  /-- 完善涉案资金处置制度。 -/
  improvesFundsDisposalSystem : FactStatus
  /-- 及时返还被害人的合法财产。 -/
  timelyReturnsLawfulProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34RecoveryAndReturn :
    LegalModel (RecoveryAndReturnFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 34 "1"
       "对电信网络诈骗案件应当加强追赃挽损，完善涉案资金处置制度，及时返还被害人的合法财产。"
     methods := [.literal]
     conclusion := "对电信网络诈骗案件加强追赃挽损 ∧ 完善涉案资金处置制度 ∧ 及时返还被害人合法财产的，第34条第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第34条第二句追赃挽损的三要件：“追赃挽损”“涉案资金处置制度”“及时返还被害人的合法财产”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对电信网络诈骗案件加强追赃挽损，是否完善涉案资金处置制度，是否及时返还被害人的合法财产。"] },
   fun f =>
     (f.strengthensRecoveryOfStolenGoodsAndDamages.and f.improvesFundsDisposalSystem).and
       f.timelyReturnsLawfulProperty⟩

theorem art34_recovery_and_return_iff (f : RecoveryAndReturnFacts) :
    art34RecoveryAndReturn.expected f = .established ↔
      (f.strengthensRecoveryOfStolenGoodsAndDamages = .established ∧
        f.improvesFundsDisposalSystem = .established ∧
        f.timelyReturnsLawfulProperty = .established) := by
  unfold art34RecoveryAndReturn
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art34_recovery_and_return_negated_iff (f : RecoveryAndReturnFacts) :
    art34RecoveryAndReturn.expected f = .negated ↔
      (f.strengthensRecoveryOfStolenGoodsAndDamages = .negated ∨
        f.improvesFundsDisposalSystem = .negated ∨
        f.timelyReturnsLawfulProperty = .negated) := by
  unfold art34RecoveryAndReturn
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art34_recovery_and_return_edges :
    art34RecoveryAndReturn.expected ⟨.established, .established, .established⟩ = .established ∧
    art34RecoveryAndReturn.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art34RecoveryAndReturn.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art34RecoveryAndReturn.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art34RecoveryAndReturn.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 三、第34条第三句：重大生活困难被害人救助 -/

@[legal_model] structure VictimAssistanceFacts where
  /-- 遭受重大生活困难的被害人。 -/
  victimSuffersMajorLivingDifficulty : FactStatus
  /-- 符合国家有关救助条件。 -/
  meetsStateAssistanceConditions : FactStatus
  /-- 有关方面依照规定给予救助。 -/
  relevantPartiesGrantAssistance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34VictimAssistance :
    LegalModel (VictimAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 34 "1"
       "对遭受重大生活困难的被害人，符合国家有关救助条件的，有关方面依照规定给予救助。"
     methods := [.literal]
     conclusion := "遭受重大生活困难的被害人 ∧ 符合国家有关救助条件 ∧ 有关方面依照规定给予救助的，第34条第三句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第34条第三句被害人救助的三要件：“重大生活困难”“国家有关救助条件”“给予救助”的认定由外部事实或有权解释核定。"
     externalFacts := ["被害人是否遭受重大生活困难，是否符合国家有关救助条件，有关方面是否依照规定给予救助。"] },
   fun f =>
     (f.victimSuffersMajorLivingDifficulty.and f.meetsStateAssistanceConditions).and
       f.relevantPartiesGrantAssistance⟩

theorem art34_victim_assistance_iff (f : VictimAssistanceFacts) :
    art34VictimAssistance.expected f = .established ↔
      (f.victimSuffersMajorLivingDifficulty = .established ∧
        f.meetsStateAssistanceConditions = .established ∧
        f.relevantPartiesGrantAssistance = .established) := by
  unfold art34VictimAssistance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art34_victim_assistance_negated_iff (f : VictimAssistanceFacts) :
    art34VictimAssistance.expected f = .negated ↔
      (f.victimSuffersMajorLivingDifficulty = .negated ∨
        f.meetsStateAssistanceConditions = .negated ∨
        f.relevantPartiesGrantAssistance = .negated) := by
  unfold art34VictimAssistance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art34_victim_assistance_edges :
    art34VictimAssistance.expected ⟨.established, .established, .established⟩ = .established ∧
    art34VictimAssistance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art34VictimAssistance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art34VictimAssistance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art34VictimAssistance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34WarningDissuasion.reading.source.provision.article.base,
        art34WarningDissuasion.reading.source.provision.paragraph),
      (art34RecoveryAndReturn.reading.source.provision.article.base,
        art34RecoveryAndReturn.reading.source.provision.paragraph),
      (art34VictimAssistance.reading.source.provision.article.base,
        art34VictimAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1"), (34, "1"), (34, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.VictimAssistance
