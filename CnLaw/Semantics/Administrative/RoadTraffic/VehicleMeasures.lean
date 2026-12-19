import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》车辆扣留、退还与收缴
2021-04-29 第三次修正并施行。第92、95、96、97、98、100条节选。
逐车、逐事由核对公安机关交通管理部门的措施。先查原始行为，再看其后补正。
否定只针对所查依据。事实冲突按未核处理，不合并其他扣留事由或计算处罚。
-/

namespace CnLaw.Semantics.RoadTraffic.VehicleMeasures
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定条件，供多项事实的组合证明使用"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取的否定条件，区分缺证与已否定"]
private theorem bothNo (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_model] def loadHold :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "3"
        "有前两款行为的，由公安机关交通管理部门扣留机动车至违法状态消除。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "1"
        "公路客运车辆载客超过额定乘员的，处二百元以上五百元以下罚款；超过额定乘员百分之二十或者违反规定载货的，处五百元以上二千元以下罚款。", .relatedProvision, "公路客运车辆行为。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 92 "2"
        "货运机动车超过核定载质量的，处二百元以上五百元以下罚款；超过核定载质量百分之三十或者违反规定载客的，处五百元以上二千元以下罚款。", .relatedProvision, "货运机动车行为。"⟩]
     conclusion := "两款行为任一成立即有扣留依据，违法状态消除时该依据终止。"
     scopeNote := "按同一车次核定两款行为，消除指所涉违法状态全部消除。"
     externalFacts := ["客运超员或违规载货、货运超载或违规载客是否发生，至核查时是否已消除。"] },
    fun passenger freight cleared => (passenger.or freight).and cleared.not⟩

theorem load_hold_until_clearance (p f c : FactStatus) :
    (loadHold.expected p f c = .established ↔
      (p = .established ∨ f = .established) ∧ c = .negated) ∧
    (loadHold.expected p f c = .negated ↔
      (p = .negated ∧ f = .negated) ∨ c = .established) := by
  cases p <;> cases f <;> cases c <;> decide

@[legal_model] def papersHold :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 95 "1"
        "上道路行驶的机动车未悬挂机动车号牌，未放置检验合格标志、保险标志，或者未随车携带行驶证、驾驶证的，公安机关交通管理部门应当扣留机动车，通知当事人提供相应的牌证、标志或者补办相应手续，"
     methods := [.literal]
     conclusion := "上路且任一项缺失，触发扣留机动车并通知当事人提供或补办的义务。"
     scopeNote := "查发现时的义务，不推定已扣车。"
     externalFacts := ["是否上道路行驶，是否未悬挂号牌、未放置检验合格标志或保险标志、未随车携带行驶证或驾驶证，逐项核定。"] },
    fun road plate inspection insurance registration licence =>
      road.and (plate.or (inspection.or (insurance.or (registration.or licence))))⟩

theorem papers_hold_and_notice (r p i b v d : FactStatus) :
    (papersHold.expected r p i b v d = .established ↔
      r = .established ∧ (p = .established ∨ i = .established ∨
        b = .established ∨ v = .established ∨ d = .established)) ∧
    (papersHold.expected r p i b v d = .negated ↔
      r = .negated ∨ (p = .negated ∧ i = .negated ∧ b = .negated ∧
        v = .negated ∧ d = .negated)) := by
  simp only [papersHold, FactStatus.and_eq_established_iff, bothNo,
    eitherYes, FactStatus.or_eq_negated_iff, and_self]

@[legal_model] def papersReturn :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 95 "1"
        "当事人提供相应的牌证、标志或者补办相应手续的，应当及时退还机动车。"
     methods := [.literal]
     conclusion := "本条实际扣车后，当事人提供相应的牌证、标志或补办相应手续，任一足以触发及时退车义务。"
     scopeNote := "只核本条退还依据，不从未补办推断继续扣留合法。"
     externalFacts := ["是否依本条实际扣车，当事人是否已提供相应的牌证、标志、是否已补办相应手续。"] },
    fun held supplied reissued => held.and (supplied.or reissued)⟩

theorem traffic_papers_return (h s b : FactStatus) :
    (papersReturn.expected h s b = .established ↔
      h = .established ∧ (s = .established ∨ b = .established)) ∧
    (papersReturn.expected h s b = .negated ↔
      h = .negated ∨ (s = .negated ∧ b = .negated)) := by
  simp only [papersReturn, FactStatus.and_eq_established_iff, bothNo,
    eitherYes, FactStatus.or_eq_negated_iff, and_self]

@[legal_model] def proofReturn :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 96 "4"
        "当事人提供相应的合法证明或者补办相应手续的，应当及时退还机动车。"
     methods := [.literal]
     conclusion := "本条实际扣车后，当事人提供相应的合法证明或补办相应手续，任一足以触发及时退车义务。"
     scopeNote := "只核本条退还依据，不从未补办推断继续扣留合法。"
     externalFacts := ["是否依本条实际扣车，当事人是否已提供相应的合法证明、是否已补办相应手续。"] },
    fun held supplied reissued => held.and (supplied.or reissued)⟩

theorem traffic_lawful_proof_return (h s b : FactStatus) :
    (proofReturn.expected h s b = .established ↔
      h = .established ∧ (s = .established ∨ b = .established)) ∧
    (proofReturn.expected h s b = .negated ↔
      h = .negated ∨ (s = .negated ∧ b = .negated)) := by
  simp only [proofReturn, FactStatus.and_eq_established_iff, bothNo,
    eitherYes, FactStatus.or_eq_negated_iff, and_self]

/-- 同车分别核对两种实际扣留依据。提供牌证、标志不自动证明另一条要求已满足。 -/
theorem traffic_return_distinct_evidence (proof : FactStatus) :
    papersReturn.expected .established .established .negated = .established ∧
    proofReturn.expected .established proof .negated = proof := by
  cases proof <;> decide

@[legal_model, legal_non_action] inductive Device where
  | siren
  | signalLamp
  deriving DecidableEq, Repr

@[legal_model] def devices :
    LegalModel (List Device) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 97 "1"
        "警报器、标志灯具"
     methods := [.literal]
     conclusion := "按设备分别审查非法安装。"
     scopeNote := "只取拆除对象。"
     externalFacts := ["设备种类由外部核实。"] },
    [.siren, .signalLamp]⟩

@[legal_model] def deviceTerms : LegalModel.EnumerationMapping devices :=
  { entries := [("警报器", [.siren]), ("标志灯具", [.signalLamp])] }

@[legal_model] def removeDevice :
    LegalModel (Device → (Device → FactStatus) → (Device → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 97 "1"
        "非法安装警报器、标志灯具的，由公安机关交通管理部门强制拆除，予以收缴，并处二百元以上二千元以下罚款。"
     methods := [.literal]
     conclusion := "非法安装哪种设备就强制拆除并收缴该设备。"
     scopeNote := "逐类核查。已安装而是否允许安装待核时，拆除依据未定。"
     externalFacts := ["各类设备是否实际安装，以及该车安装该类设备是否合法。"] },
    fun kind installed lawful => (installed kind).and (lawful kind).not⟩

/-- 每类设备只看本类安装事实和法律评价，另一类取任意值。 -/
theorem traffic_device_independence (k : Device) (i l : Device → FactStatus) :
    (removeDevice.expected k i l = .established ↔
      i k = .established ∧ l k = .negated) ∧
    (removeDevice.expected k i l = .negated ↔
      i k = .negated ∨ l k = .established) := by
  change ((i k).and (l k).not = .established ↔ _) ∧ ((i k).and (l k).not = .negated ↔ _)
  cases i k <;> cases l k <;> decide

example :
    let installed : Device → FactStatus := fun _ => .established
    let lawful : Device → FactStatus := fun | .siren => .negated | .signalLamp => .undetermined
    devices.expected.map (fun k => removeDevice.expected k installed lawful) =
      [.established, .undetermined] := by rfl

@[legal_model] def insuranceHold :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 98 "1"
        "机动车所有人、管理人未按照国家规定投保机动车第三者责任强制保险的，由公安机关交通管理部门扣留车辆至依照规定投保后，"
     methods := [.literal]
     conclusion := "所有人或管理人未依规定投保的，扣留至按规定投保后。"
     scopeNote := "两种身份均不能确认时不裁断。未投保与后续投保分时核实。"
     externalFacts := ["机动车所有人、管理人身份，最初未按规定投保交强险及其后依规定投保的事实。"] },
    fun owner manager uninsured cured =>
      if owner.or manager = .established then uninsured.and cured.not else .undetermined⟩

theorem traffic_insurance_role_pending (o m u c : FactStatus)
    (ho : o ≠ .established) (hm : m ≠ .established) :
    insuranceHold.expected o m u c = .undetermined := by
  simp [insuranceHold, eitherYes, ho, hm]

theorem traffic_insurance_hold_ends (o m u c : FactStatus)
    (role : o = .established ∨ m = .established) :
    (insuranceHold.expected o m u c = .established ↔
      u = .established ∧ c = .negated) ∧
    (insuranceHold.expected o m u c = .negated ↔
      u = .negated ∨ c = .established) := by
  simp only [insuranceHold, ite_eq_left ((eitherYes o m).mpr role)]
  cases u <;> cases c <;> decide

@[legal_model] def roadScrap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "1"
        "驾驶拼装的机动车或者已达到报废标准的机动车上道路行驶的，公安机关交通管理部门应当予以收缴，强制报废。"
     methods := [.literal]
     conclusion := "驾驶上路且拼装或已达报废标准，触发收缴并强制报废。"
     scopeNote := "仅核车辆处置。"
     externalFacts := ["上道路行驶、拼装及达到报废标准分别核定。"] },
    fun driven assembled expired => driven.and (assembled.or expired)⟩

theorem traffic_road_scrap_grounds (d a e : FactStatus) :
    (roadScrap.expected d a e = .established ↔
      d = .established ∧ (a = .established ∨ e = .established)) ∧
    (roadScrap.expected d a e = .negated ↔
      d = .negated ∨ (a = .negated ∧ e = .negated)) := by
  simp only [roadScrap, FactStatus.and_eq_established_iff, bothNo,
    eitherYes, FactStatus.or_eq_negated_iff, and_self]

@[legal_model] def saleScrap :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "3"
        "出售已达到报废标准的机动车的，没收违法所得，处销售金额等额的罚款，对该机动车依照本条第一款的规定处理。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "1"
        "驾驶拼装的机动车或者已达到报废标准的机动车上道路行驶的，公安机关交通管理部门应当予以收缴，强制报废。", .relatedProvision, "收缴和强制报废。"⟩]
     conclusion := "出售已达报废标准的车辆也须收缴、强制报废，无须另证上路。"
     scopeNote := "转引第一款的处置方式，不把拼装单独作为第三款条件。"
     externalFacts := ["是否出售、出售时是否已达报废标准。"] },
    fun sold expired => sold.and expired⟩

theorem traffic_sale_scrap_grounds (s e : FactStatus) :
    (saleScrap.expected s e = .established ↔ s = .established ∧ e = .established) ∧
    (saleScrap.expected s e = .negated ↔ s = .negated ∨ e = .negated) := by
  cases s <;> cases e <;> decide

theorem traffic_sale_without_road_use (a : FactStatus) :
    roadScrap.expected .negated a .established = .negated ∧
    saleScrap.expected .established .established = .established := by
  cases a <;> decide

-- 同时锁定各模型的主引与辅引位置。
example :
    [loadHold.reading,
     papersHold.reading,
     papersReturn.reading,
     proofReturn.reading,
     devices.reading,
     removeDevice.reading,
     insuranceHold.reading,
     roadScrap.reading,
     saleScrap.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph,
        r.supporting.map (fun x => (x.source.provision.article, x.source.provision.paragraph)))) =
    [(92, "3", [(92, "1"), (92, "2")]),
     (95, "1", []),
     (95, "1", []),
     (96, "4", []),
     (97, "1", []),
     (97, "1", []),
     (98, "1", []),
     (100, "1", []),
     (100, "3", [(100, "1")])] := by rfl

end CnLaw.Semantics.RoadTraffic.VehicleMeasures
