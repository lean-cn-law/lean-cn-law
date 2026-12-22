import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》机动车登记、检验与上路限制
2021-04-29 第三次修正并施行。第8、9、10、11、13、14条节选。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html

依次核对临时牌证、登记审查、申请时免检、号牌状态、定期检验和报废禁行。
每次只查同一机动车。三值分别表示成立、否定、未核定，否定某一触发条件不授予通行权。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration
open CnLaw CnLaw.Organization

/-- 尚未登记与临时上路需要共同决定取证义务。第二项另查该义务下是否缺证。 -/
@[legal_model] def temporaryPermit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 8 "1"
       "国家对机动车实行登记制度。机动车经公安机关交通管理部门登记后，方可上道路行驶。尚未登记的机动车，需要临时上道路行驶的，应当取得临时通行牌证。"
     methods := [.literal]
     conclusion := "已登记排除本句临时取证义务。已取得牌证只消除缺证状态。"
     scopeNote := "只查临时上路需要，不判断其他上路条件。"
     externalFacts := ["是否已由公安机关交通管理部门登记、是否需要临时上路、是否取得临时通行牌证。"] },
   fun registered needsTemporary hasPermit =>
     let duty := registered.not.and needsTemporary
     (duty, duty.and hasPermit.not)⟩

theorem temporary_permit_trigger (r t p : FactStatus) :
    ((temporaryPermit.expected r t p).1 = .established ↔ r = .negated ∧ t = .established) ∧
    ((temporaryPermit.expected r t p).1 = .negated ↔ r = .established ∨ t = .negated) := by
  cases r <;> cases t <;> cases p <;> decide

theorem temporary_permit_missing (r t p : FactStatus) :
    ((temporaryPermit.expected r t p).2 = .established ↔
      r = .negated ∧ t = .established ∧ p = .negated) ∧
    ((temporaryPermit.expected r t p).2 = .negated ↔
      r = .established ∨ t = .negated ∨ p = .established) := by
  cases r <;> cases t <;> cases p <;> decide

/-- 已受理且已完成审查。输入依法计入的工作日数，未知时不推定逾期。 -/
@[legal_model] def reviewInTime : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 9 "2"
       "公安机关交通管理部门应当自受理申请之日起五个工作日内完成机动车登记审查工作"
     methods := [.literal]
     conclusion := "五个工作日内包括第五个工作日。计时不随登记审查结论改变。"
     scopeNote := "限公安机关交通管理部门完成审查的时限，不核发证或说明理由。"
     externalFacts := ["从受理申请到完成审查，按适用起算规则和工作日历确定的计入日数。"] },
   fun days => match days with
     | none => .undetermined
     | some n => if n ≤ 5 then .established else .negated⟩

theorem registration_review_window (n : Nat) :
    (reviewInTime.expected (some n) = .established ↔ n < 6) ∧
    (reviewInTime.expected (some n) = .negated ↔ 5 < n) := by
  change ((if n ≤ 5 then FactStatus.established else .negated) = .established ↔ n < 6) ∧
    ((if n ≤ 5 then FactStatus.established else .negated) = .negated ↔ 5 < n)
  split <;> simp_all <;> omega

theorem registration_review_unknown (d : Option Nat) :
    reviewInTime.expected d = .undetermined ↔ d = none := by
  cases d with
  | none => decide
  | some n =>
    by_cases h : n < 6
    · rw [(registration_review_window n).1.mpr h]; simp
    · rw [(registration_review_window n).2.mpr (by omega)]; simp

example : [some 0, some 4, some 5, some 6, none].map reviewInTime.expected =
    [.established, .established, .established, .negated, .undetermined] := rfl

/-- 申请时是否仍须接受安全技术检验。企业认定须覆盖该车型的生产企业。 -/
@[legal_model] def applicationInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 10 "1"
       "申请机动车登记时，应当接受对该机动车的安全技术检验。但是，经国家机动车产品主管部门依据机动车国家安全技术标准认定的企业生产的机动车型，该车型的新车在出厂时经检验符合机动车国家安全技术标准，获得检验合格证的，免予安全技术检验。"
     methods := [.literal]
     conclusion := "免检要求企业认定、该车型新车、出厂检验达标、取得检验合格证同时成立。"
     scopeNote := "只核申请时检验义务。免检不免除安全技术标准要求。"
     externalFacts := ["企业是否经国家机动车产品主管部门依据国家安全技术标准认定。",
       "是否该车型新车、出厂时是否经检验符合国家安全技术标准、是否获得检验合格证。"] },
   fun recognized newCar passed certified =>
     ((recognized.and newCar).and (passed.and certified)).not⟩

theorem registration_exemption_iff (r n p c : FactStatus) :
    applicationInspection.expected r n p c = .negated ↔
      r = .established ∧ n = .established ∧ p = .established ∧ c = .established := by
  cases r <;> cases n <;> cases p <;> cases c <;> decide

theorem registration_inspection_required (r n p c : FactStatus) :
    applicationInspection.expected r n p c = .established ↔
      r = .negated ∨ n = .negated ∨ p = .negated ∨ c = .negated := by
  cases r <;> cases n <;> cases p <;> cases c <;> decide

/-- 核验机动车号牌的三项正面要求，不从状态推断故意。 -/
@[legal_model] def plateCondition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 11 "2"
       "机动车号牌应当按照规定悬挂并保持清晰、完整"
     methods := [.literal]
     conclusion := "按规定悬挂、保持清晰、保持完整须同时满足。"
     scopeNote := "仅核机动车号牌，不处理临时通行牌证的放置方式。"
     externalFacts := ["悬挂是否合规、号牌是否清晰、是否完整。"] },
   fun mounted clear intact => mounted.and (clear.and intact)⟩

theorem motor_plate_compliance (m c i : FactStatus) :
    (plateCondition.expected m c i = .established ↔
      m = .established ∧ c = .established ∧ i = .established) ∧
    (plateCondition.expected m c i = .negated ↔
      m = .negated ∨ c = .negated ∨ i = .negated) := by
  cases m <;> cases c <;> cases i <;> decide

/-- 第一项为定期检验义务，第二项为所列两件材料触发的检验机构应予检验的义务。
第二句沿用首句的车辆范围。本次是否自行上路送检单独记录，不影响两项义务。 -/
@[legal_model] def periodicInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 13 "1"
       "对登记后上道路行驶的机动车，应当依照法律、行政法规的规定，根据车辆用途、载客载货数量、使用年限等不同情况，定期进行安全技术检验。对提供机动车行驶证和机动车第三者责任强制保险单的，机动车安全技术检验机构应当予以检验"
     methods := [.literal]
     conclusion := "已登记且平时上道路行驶的机动车应定期检验。行驶证与强制保险单均提供时，检验机构应予检验。"
     scopeNote := "不计算检验日期或判断检验是否合格，不由材料不足推出可以拒检或附加条件。"
     externalFacts := ["是否登记、是否属于平时上道路行驶的机动车。",
       "本次是否自行上路送检。", "是否提供机动车行驶证、是否提供机动车第三者责任强制保险单。"] },
   fun registered roadUse _drivenToStation licence policy =>
     let periodic := registered.and roadUse
     (periodic, periodic.and (licence.and policy))⟩

theorem periodic_vehicle_scope (r roadUse trip l p : FactStatus) :
    ((periodicInspection.expected r roadUse trip l p).1 = .established ↔
      r = .established ∧ roadUse = .established) ∧
    ((periodicInspection.expected r roadUse trip l p).1 = .negated ↔
      r = .negated ∨ roadUse = .negated) := by
  cases r <;> cases roadUse <;> cases trip <;> cases l <;> cases p <;> decide

theorem inspection_station_trigger (r roadUse trip l p : FactStatus) :
    ((periodicInspection.expected r roadUse trip l p).2 = .established ↔
      r = .established ∧ roadUse = .established ∧ l = .established ∧ p = .established) ∧
    ((periodicInspection.expected r roadUse trip l p).2 = .negated ↔
      r = .negated ∨ roadUse = .negated ∨ l = .negated ∨ p = .negated) := by
  cases r <;> cases roadUse <;> cases trip <;> cases l <;> cases p <;> decide

/-- 申请时免检的车辆后来登记上路，材料未明也不消灭定期检验义务。 -/
theorem exempt_new_car_later_inspection (trip l p : FactStatus) :
    applicationInspection.expected .established .established .established .established = .negated ∧
    periodicInspection.expected .established .established trip l p = (.established, l.and p) := by
  cases trip <;> cases l <;> cases p <;> decide

/-- 区分达到报废标准与实际报废、注销。先判禁行，再核有无上路事实。 -/
@[legal_model] def retirementBan :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 14 "3"
       "达到报废标准的机动车不得上道路行驶。"
     methods := [.literal]
     conclusion := "达到报废标准即禁行，实际驶上道路才构成本句所禁情形。"
     scopeNote := "不判断报废标准的具体内容、注销登记进度或处罚。"
     externalFacts := ["是否达到适用的报废标准、是否上道路行驶。"] },
   fun reached onRoad => (reached, reached.and onRoad)⟩

theorem retirement_road_use (s o : FactStatus) :
    (retirementBan.expected s o).1 = s ∧
    ((retirementBan.expected s o).2 = .established ↔ s = .established ∧ o = .established) ∧
    ((retirementBan.expected s o).2 = .negated ↔ s = .negated ∨ o = .negated) := by
  cases s <;> cases o <;> decide

/-- 即使仍有登记且号牌三项合规，也不能据此排除报废禁行。 -/
theorem registered_vehicle_still_barred (t p : FactStatus) :
    (temporaryPermit.expected .established t p).1 = .negated ∧
    plateCondition.expected .established .established .established = .established ∧
    retirementBan.expected .established .established = (.established, .established) := by
  cases t <;> cases p <;> decide

example : temporaryPermit.expected .negated .established .established =
    (.established, .negated) := rfl
example : applicationInspection.expected .established .established .established .undetermined =
    .undetermined := rfl
example : plateCondition.expected .established .established .negated = .negated := rfl
example : retirementBan.expected .established .negated = (.established, .negated) := rfl
-- 平板车送检或送检方式待核时，若额外要求本次自行上路，两项会误判为否或待核。
example : periodicInspection.expected .established .established .negated .established .established =
    (.established, .established) := rfl
example : periodicInspection.expected .established .established .undetermined .established .established =
    (.established, .established) := rfl
-- 对任意送检方式，仅保险单待核时不能将材料条件判为否。
example (trip : FactStatus) :
    periodicInspection.expected .established .established trip .established .undetermined =
    (.established, .undetermined) := rfl

-- 按条文次序同时锁定主引及每一项辅引的位置。
example :
    [temporaryPermit.reading, reviewInTime.reading, applicationInspection.reading,
     plateCondition.reading, periodicInspection.reading, retirementBan.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map fun s => (s.source.provision.article, s.source.provision.paragraph))) =
    [((8,"1"), []), ((9,"2"), []), ((10,"1"), []), ((11,"2"), []),
     ((13,"1"), []), ((14,"3"), [])] := rfl

end CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration
