import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百三十三条之一：危险驾驶罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
在道路上驾驶机动车，有下列情形之一的，处拘役，并处罚金：
（一）追逐竞驶，情节恶劣的；
（二）醉酒驾驶机动车的；
（三）从事校车业务或者旅客运输，严重超过额定乘员载客，或者严重超过规定时速行驶的；
（四）违反危险化学品安全管理规定运输危险化学品，危及公共安全的。
机动车所有人、管理人对前款第三项、第四项行为负有直接责任的，依照前款的规定处罚。
有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

本模块核验第133条之一的构成要件与所有人、管理人责任：
构成要件为“在道路上驾驶机动车 ∧ 四项情形之一（追逐竞驶情节恶劣 ∨ 醉酒驾驶 ∨
校车或旅客运输严重超载或严重超速 ∨ 违规运输危险化学品危及公共安全）”；
第二款为“机动车所有人、管理人 ∧ 对前款第三项、第四项行为负有直接责任”。
本条法定刑仅为拘役并处罚金，不设有期徒刑档，故无有期徒刑幅度模型；
拘役、罚金、第三款择一重与拘役期限不在本模型。

本模块不认定立法缺陷。“道路”“机动车”“追逐竞驶，情节恶劣”“醉酒”“严重超过额定乘员载客”
“严重超过规定时速”“危险化学品”“危及公共安全”“直接责任”的认定，第三款择一重、
与交通肇事罪（第133条）等罪的竞合、自首立功与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDrunkDriving

open CnLaw CnLaw.Organization

/-! ## 一、第133条之一第1款：危险驾驶罪的构成要件（四项情形择一） -/

@[legal_model] structure DrunkDrivingElementFacts where
  /-- 在道路上驾驶机动车。 -/
  drivesMotorVehicleOnRoad : FactStatus
  /-- 追逐竞驶，情节恶劣。 -/
  chasesRacesSeriously : FactStatus
  /-- 醉酒驾驶机动车。 -/
  drunkDriving : FactStatus
  /-- 从事校车业务或者旅客运输，严重超过额定乘员载客，或者严重超过规定时速行驶。 -/
  overloadingOrSpeedingSeverely : FactStatus
  /-- 违反危险化学品安全管理规定运输危险化学品，危及公共安全。 -/
  transportsHazardousChemicalsEndangering : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133_1DrunkDrivingElements :
    LegalModel (DrunkDrivingElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1"
       "在道路上驾驶机动车，有下列情形之一的，处拘役，并处罚金："
     methods := [.literal]
     conclusion := "在道路上驾驶机动车，有第133条之一第1款所列四项情形之一（追逐竞驶情节恶劣、醉酒驾驶、校车或旅客运输严重超载或严重超速、违规运输危险化学品危及公共安全）的，危险驾驶罪的构成要件成立；四项均不成立的不成立。"
     scopeNote := "只核第133条之一第1款的构成要件：在道路上驾驶机动车与四项情形之一并存时成立；“道路”“机动车”“追逐竞驶，情节恶劣”“醉酒”“严重超过额定乘员载客”“严重超过规定时速”“危险化学品”“危及公共安全”的认定由外部事实或有权解释核定；本条法定刑仅为拘役并处罚金，不设有期徒刑，故无月数模型。"
     externalFacts := ["是否在道路上驾驶机动车，是否追逐竞驶且情节恶劣，是否醉酒驾驶机动车，是否从事校车业务或者旅客运输且严重超过额定乘员载客或者严重超过规定时速行驶，是否违反危险化学品安全管理规定运输危险化学品且危及公共安全。"] },
   fun f =>
     f.drivesMotorVehicleOnRoad.and
       (((f.chasesRacesSeriously.or f.drunkDriving).or
         f.overloadingOrSpeedingSeverely).or f.transportsHazardousChemicalsEndangering)⟩

theorem art133_1_drunk_driving_elements_iff (f : DrunkDrivingElementFacts) :
    art133_1DrunkDrivingElements.expected f = .established ↔
      f.drivesMotorVehicleOnRoad = .established ∧
        (f.chasesRacesSeriously = .established ∨
          f.drunkDriving = .established ∨
            f.overloadingOrSpeedingSeverely = .established ∨
              f.transportsHazardousChemicalsEndangering = .established) := by
  unfold art133_1DrunkDrivingElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art133_1_drunk_driving_elements_negated_iff (f : DrunkDrivingElementFacts) :
    art133_1DrunkDrivingElements.expected f = .negated ↔
      f.drivesMotorVehicleOnRoad = .negated ∨
        (f.chasesRacesSeriously = .negated ∧
          f.drunkDriving = .negated ∧
            f.overloadingOrSpeedingSeverely = .negated ∧
              f.transportsHazardousChemicalsEndangering = .negated) := by
  unfold art133_1DrunkDrivingElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art133_1_drunk_driving_elements_edges :
    art133_1DrunkDrivingElements.expected
        ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art133_1DrunkDrivingElements.expected
        ⟨.established, .negated, .established, .negated, .negated⟩ = .established ∧
    art133_1DrunkDrivingElements.expected
        ⟨.established, .negated, .negated, .established, .negated⟩ = .established ∧
    art133_1DrunkDrivingElements.expected
        ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art133_1DrunkDrivingElements.expected
        ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art133_1DrunkDrivingElements.expected
        ⟨.negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    art133_1DrunkDrivingElements.expected
        ⟨.established, .undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第133条之一第2款：机动车所有人、管理人的直接责任 -/

@[legal_model] structure OwnerManagerLiabilityFacts where
  /-- 机动车所有人、管理人。 -/
  isOwnerOrManager : FactStatus
  /-- 对前款第三项、第四项行为负有直接责任。 -/
  directlyResponsibleForItem3OrItem4 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art133_1OwnerManagerLiability :
    LegalModel (OwnerManagerLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "2"
       "机动车所有人、管理人对前款第三项、第四项行为负有直接责任的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "机动车所有人、管理人对前款第三项（校车业务或者旅客运输严重超载或者严重超速）或者第四项（违规运输危险化学品危及公共安全）行为负有直接责任的，依照前款的规定处罚。"
     scopeNote := "只核第133条之一第2款的所有人、管理人责任：主体为机动车所有人或管理人，且对第1款第三项或者第四项行为负有直接责任；“所有人、管理人”“直接责任”的认定由外部事实或有权解释核定；第1款第一项、第二项不适用本款。"
     externalFacts := ["是否为机动车所有人或者管理人，是否对前款第三项、第四项行为负有直接责任。"] },
   fun f => f.isOwnerOrManager.and f.directlyResponsibleForItem3OrItem4⟩

theorem art133_1_owner_manager_liability_iff (f : OwnerManagerLiabilityFacts) :
    art133_1OwnerManagerLiability.expected f = .established ↔
      f.isOwnerOrManager = .established ∧
        f.directlyResponsibleForItem3OrItem4 = .established := by
  unfold art133_1OwnerManagerLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art133_1_owner_manager_liability_negated_iff (f : OwnerManagerLiabilityFacts) :
    art133_1OwnerManagerLiability.expected f = .negated ↔
      f.isOwnerOrManager = .negated ∨
        f.directlyResponsibleForItem3OrItem4 = .negated := by
  unfold art133_1OwnerManagerLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art133_1_owner_manager_liability_edges :
    art133_1OwnerManagerLiability.expected ⟨.established, .established⟩ = .established ∧
    art133_1OwnerManagerLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art133_1OwnerManagerLiability.expected ⟨.negated, .established⟩ = .negated ∧
    art133_1OwnerManagerLiability.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art133_1DrunkDrivingElements.reading.source.provision.article,
        art133_1DrunkDrivingElements.reading.source.provision.paragraph),
      (art133_1OwnerManagerLiability.reading.source.provision.article,
        art133_1OwnerManagerLiability.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 133 1 : ArticleId), "1"), ((.inserted 133 1 : ArticleId), "2")] := rfl

end CnLaw.Semantics.CriminalDrunkDriving
