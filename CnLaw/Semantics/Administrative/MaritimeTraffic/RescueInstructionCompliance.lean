import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海上交通安全法》第七十七条：服从救助指令与不配合的救助措施

现行《中华人民共和国海上交通安全法》（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）第七十七条：

遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。

遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。

本模块分两款核验第77条：
- 第1款：遇险对象服从海上搜救中心和现场指挥指令 ∧ 及时接受救助。
- 第2款：遇险对象不配合救助 ∧ 现场指挥根据险情危急情况采取相应救助措施。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 77, "1"⟩
  quotation := "遇险船舶、海上设施、航空器或者遇险人员应当服从海上搜救中心和现场指挥的指令，及时接受救助。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 77, "2"⟩
  quotation := "遇险船舶、海上设施、航空器不配合救助的，现场指挥根据险情危急情况，可以采取相应救助措施。"

@[legal_model] structure RescueComplianceFacts where
  /-- 遇险船舶、海上设施、航空器或者遇险人员。 -/
  distressedVesselFacilityAircraftOrPerson : FactStatus
  /-- 服从海上搜救中心和现场指挥的指令。 -/
  obeysSearchAndRescueCenterAndOnSceneCommand : FactStatus
  /-- 及时接受救助。 -/
  timelyAcceptsRescue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77RescueCompliance :
    LegalModel (RescueComplianceFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "遇险对象 ∧ 服从中心与现场指挥指令 ∧ 及时接受救助的，第77条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第77条第1款三要件：遇险对象、指令服从与及时接受救助的认定由外部事实或有权解释核定。"
     externalFacts := ["是否遇险船舶、海上设施、航空器或遇险人员，是否服从海上搜救中心和现场指挥指令，是否及时接受救助。"] },
   fun f =>
     (f.distressedVesselFacilityAircraftOrPerson.and
        f.obeysSearchAndRescueCenterAndOnSceneCommand).and
        f.timelyAcceptsRescue⟩

theorem art77_rescue_compliance_iff (f : RescueComplianceFacts) :
    art77RescueCompliance.expected f = .established ↔
      (f.distressedVesselFacilityAircraftOrPerson = .established ∧
        f.obeysSearchAndRescueCenterAndOnSceneCommand = .established ∧
        f.timelyAcceptsRescue = .established) := by
  unfold art77RescueCompliance
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art77_rescue_compliance_negated_iff (f : RescueComplianceFacts) :
    art77RescueCompliance.expected f = .negated ↔
      (f.distressedVesselFacilityAircraftOrPerson = .negated ∨
        f.obeysSearchAndRescueCenterAndOnSceneCommand = .negated ∨
        f.timelyAcceptsRescue = .negated) := by
  unfold art77RescueCompliance
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art77_rescue_compliance_edges :
    art77RescueCompliance.expected ⟨.established, .established, .established⟩ = .established ∧
    art77RescueCompliance.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art77RescueCompliance.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art77RescueCompliance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art77RescueCompliance.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure NonCooperativeRescueFacts where
  /-- 遇险船舶、海上设施、航空器不配合救助。 -/
  distressedVesselFacilityOrAircraftFailsToCooperate : FactStatus
  /-- 现场指挥。 -/
  onSceneCommander : FactStatus
  /-- 根据险情危急情况。 -/
  basedOnCriticalDistressSituation : FactStatus
  /-- 采取相应救助措施。 -/
  takesCorrespondingRescueMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77NonCooperativeRescue :
    LegalModel (NonCooperativeRescueFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "遇险对象不配合 ∧ 现场指挥 ∧ 根据险情危急情况 ∧ 采取相应救助措施的，第77条第2款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第77条第2款四要件：不配合、现场指挥、险情危急情况与相应救助措施的认定由外部事实或有权解释核定；“可以”作为裁量措施入参。"
     externalFacts := ["是否遇险船舶、海上设施、航空器不配合救助，是否现场指挥，是否险情危急，是否采取相应救助措施。"] },
   fun f =>
     ((f.distressedVesselFacilityOrAircraftFailsToCooperate.and
        f.onSceneCommander).and
        f.basedOnCriticalDistressSituation).and
        f.takesCorrespondingRescueMeasures⟩

theorem art77_non_cooperative_rescue_iff (f : NonCooperativeRescueFacts) :
    art77NonCooperativeRescue.expected f = .established ↔
      (f.distressedVesselFacilityOrAircraftFailsToCooperate = .established ∧
        f.onSceneCommander = .established ∧
        f.basedOnCriticalDistressSituation = .established ∧
        f.takesCorrespondingRescueMeasures = .established) := by
  unfold art77NonCooperativeRescue
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art77_non_cooperative_rescue_negated_iff (f : NonCooperativeRescueFacts) :
    art77NonCooperativeRescue.expected f = .negated ↔
      (f.distressedVesselFacilityOrAircraftFailsToCooperate = .negated ∨
        f.onSceneCommander = .negated ∨
        f.basedOnCriticalDistressSituation = .negated ∨
        f.takesCorrespondingRescueMeasures = .negated) := by
  unfold art77NonCooperativeRescue
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art77_non_cooperative_rescue_edges :
    art77NonCooperativeRescue.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art77NonCooperativeRescue.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art77NonCooperativeRescue.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art77NonCooperativeRescue.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art77NonCooperativeRescue.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art77NonCooperativeRescue.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art77RescueCompliance.reading.source.provision.article.base,
        art77RescueCompliance.reading.source.provision.paragraph),
     (art77NonCooperativeRescue.reading.source.provision.article.base,
        art77NonCooperativeRescue.reading.source.provision.paragraph)] =
      [(77, "1"), (77, "2")] := rfl

end CnLaw.Semantics.Administrative.MaritimeTraffic.RescueInstructionCompliance
