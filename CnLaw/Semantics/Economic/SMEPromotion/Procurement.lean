import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国中小企业促进法》政府采购预留、待遇与信息公开

2017-09-01 修订，依第61条自2018-01-01施行。第2条的企业范围用于第40条第3款。
第40条第2款按同部门、同年度的两层预留额核算。第4款分开查公开与指导服务。
年度预留不等于成交金额，也不能替代对具体项目适用采购政策的审查。
-/

namespace CnLaw.Semantics.SMEPromotion.Procurement
open CnLaw CnLaw.Organization

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_033", "2018-01-01", ⟨2, 0⟩, "1"⟩
  quotation := "本法所称中小企业，是指在中华人民共和国境内依法设立的，人员规模、经营规模相对较小的企业，包括中型企业、小型企业和微型企业。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_033", "2018-01-01", ⟨2, 0⟩, "2"⟩
  quotation := "中型企业、小型企业和微型企业划分标准由国务院负责中小企业促进工作综合管理的部门会同国务院有关部门，根据企业从业人员、营业收入、资产总额等指标，结合行业特点制定，报国务院批准。"

/-- 核实是否为境内依法设立的企业，再按适用行业标准核实是否属中型、小型或微型。 -/
@[legal_model] def withinSME (domesticEnterprise sizeInRange : FactStatus) : FactStatus :=
  domesticEnterprise.and sizeInRange

@[legal_model] def scopeRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art2p1
     methods := [.literal, .systematic]
     supporting := [⟨art2p2, .relatedProvision, "人员与经营规模依有关行业的划分标准认定。"⟩]
     conclusion := "依法在境内设立与符合规模条件须同时成立，中型企业也在内。"
     scopeNote := "限本法企业定义，不判定特定项目能否享受优惠或其他主体能否视同中小企业。"
     externalFacts := ["主体是否为境内依法设立的企业，按适用标准核定的规模类别。"] },
   withinSME⟩

theorem scope_iff (d s : FactStatus) :
    withinSME d s = .established ↔ d = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff d s

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_033", "2018-01-01", ⟨40, 0⟩, "2"⟩
  quotation := "向中小企业预留的采购份额应当占本部门年度政府采购项目预算总额的百分之三十以上；其中，预留给小型微型企业的比例不低于百分之六十。中小企业无法提供的商品和服务除外。"

/-- 依次返回中小企业预留占年度总额、小微预留占中小企业预留是否达标。
只有查明本年度无本款除外情形时，才按完整年度总额计算。各金额为整数分。
小微金额缺失或超过上层预留不抹去已能核实的第一项。 -/
@[legal_model] def shares (hasException : FactStatus)
    (budget reserved small : Option Nat) : FactStatus × FactStatus :=
  match budget, reserved with
  | some b, some r =>
    if hasException = .negated ∧ 0 < b ∧ r ≤ b then
      let outer : FactStatus := if 3 * b ≤ 10 * r then .established else .negated
      let inner : FactStatus :=
        match small with
        | some m =>
          if 0 < r ∧ m ≤ r then
            if 3 * r ≤ 5 * m then .established else .negated
          else .undetermined
        | none => .undetermined
      (outer, inner)
    else (.undetermined, .undetermined)
  | _, _ => (.undetermined, .undetermined)

@[legal_model] def shareRule :
    LegalModel (FactStatus → Option Nat → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := art40p2
     methods := [.literal]
     conclusion := "两项分别至少为30%和60%。第二项分母为实际预留给中小企业的金额。"
     scopeNote := "仅算无除外的部门年度预算。存在无法提供的商品或服务时另核分母，不自行扣减。"
     assumptions := ["同一部门及年度的预留方案，金额为分。分母非正、金额缺失或越过上层时相关比值待核。"]
     externalFacts := ["年度预算总额、中小企业与其中小微企业的预留额、中小企业无法提供的商品和服务是否存在。"] },
   shares⟩

/-- 上层是否达标不取决于下层金额是否已经查清。 -/
theorem outer_iff (e : FactStatus) (b r : Nat) (m : Option Nat) :
    (shares e (some b) (some r) m).1 = .established ↔
      e = .negated ∧ 0 < b ∧ r ≤ b ∧ 3 * b ≤ 10 * r := by
  simp only [shares]
  split <;> simp <;> grind

/-- 下层即使达标也不保证中小企业预留额本身够高。 -/
theorem inner_iff (e : FactStatus) (b r m : Nat) :
    (shares e (some b) (some r) (some m)).2 = .established ↔
      e = .negated ∧ 0 < b ∧ r ≤ b ∧ 0 < r ∧ m ≤ r ∧ 3 * r ≤ 5 * m := by
  simp only [shares]
  split <;> simp <;> grind

/-- 两层都达标时，小微预留至少占总额18%。此下界不单独构成合规测试。 -/
theorem necessary_eighteen (e : FactStatus) (b r m : Nat)
    (h : shares e (some b) (some r) (some m) = (.established, .established)) :
    9 * b ≤ 50 * m := by
  have ho := (outer_iff e b r (some m)).mp (by rw [h])
  have hi := (inner_iff e b r m).mp (by rw [h])
  omega

/-- 以分为单位，先把中小企业最低额向上取整，再把该金额的60%向上取整。
这组金额使两项都达标，任何两项达标方案的两个分量都不能更低。 -/
theorem minimum_plan (b : Nat) (hb : 0 < b) :
    let r := (3 * b + 9) / 10
    let m := (3 * r + 4) / 5
    shares .negated (some b) (some r) (some m) = (.established, .established) ∧
      ∀ x y, shares .negated (some b) (some x) (some y) = (.established, .established) →
        r ≤ x ∧ m ≤ y := by
  intro r m
  constructor
  · apply Prod.ext
    · apply (outer_iff ..).mpr
      exact ⟨rfl, hb, by omega, by omega⟩
    · apply (inner_iff ..).mpr
      exact ⟨rfl, hb, by omega, by omega, by omega, by omega⟩
  · intro x y h
    have ho := (outer_iff .negated b x (some y)).mp (by rw [h])
    have hi := (inner_iff .negated b x y).mp (by rw [h])
    omega

/-- 即使总额的18%向上取整至19分，104分预算的最低方案仍要求小微20分。 -/
example :
    shares .negated (some 104) (some 32) (some 19) = (.established, .negated) ∧
    shares .negated (some 104) (some 32) (some 20) = (.established, .established) := by
  decide

/-- 固定预算100分、小微18分，中小企业预留从29到31分，两个分母的约束分别起作用。 -/
theorem eighteen_not_sufficient :
    shares .negated (some 100) (some 29) (some 18) = (.negated, .established) ∧
    shares .negated (some 100) (some 30) (some 18) = (.established, .established) ∧
    shares .negated (some 100) (some 31) (some 18) = (.established, .negated) := by
  decide

/-- 有除外或未查清时不以整个年度总额强判。 -/
theorem exception_pending (e : FactStatus) (b r m : Option Nat) (h : e ≠ .negated) :
    shares e b r m = (.undetermined, .undetermined) := by
  cases b <;> cases r <;> simp [shares, h]

/-- 总额或上层预留缺失、总额为零、上层预留大于总额均不能判定。 -/
theorem invalid_base (e : FactStatus) (b r : Nat) (m : Option Nat) :
    shares e none none m = (.undetermined, .undetermined) ∧
    shares e none (some r) m = (.undetermined, .undetermined) ∧
    shares e (some b) none m = (.undetermined, .undetermined) ∧
    shares e (some 0) (some r) m = (.undetermined, .undetermined) ∧
    (b < r → shares e (some b) (some r) m = (.undetermined, .undetermined)) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [shares]
  · intro h
    simp [shares, Nat.not_le.mpr h]

/-- 正预算下零预留使第一项明确不达标，第二项不能把0/0判为达标。 -/
theorem zero_reserve (b : Nat) (h : 0 < b) (m : Option Nat) :
    shares .negated (some b) (some 0) m = (.negated, .undetermined) := by
  cases m <;> simp [shares, h] <;> omega

/-- 未知或超额的小微预留不能产生第二项结论。 -/
theorem inner_incomplete (e : FactStatus) (b r m : Nat) (h : r < m) :
    (shares e (some b) (some r) none).2 = .undetermined ∧
    (shares e (some b) (some r) (some m)).2 = .undetermined := by
  simp [shares, Nat.not_le.mpr h] <;> split <;> simp

/-- 预算101分时，上层至少31分，其中小微至少19分。 -/
example :
    shares .negated (some 101) (some 30) (some 19) = (.negated, .established) ∧
    shares .negated (some 101) (some 31) (some 18) = (.established, .negated) ∧
    shares .negated (some 101) (some 31) (some 19) = (.established, .established) := by
  decide

@[legal_source] def art40p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_033", "2018-01-01", ⟨40, 0⟩, "3"⟩
  quotation := "政府采购不得在企业股权结构、经营年限、经营规模和财务指标等方面对中小企业实行差别待遇或者歧视待遇。"

/-- 就某次政府采购，分别核定针对该企业的差别待遇和歧视待遇。 -/
@[legal_model] def treatmentBreach (d s differential discriminatory : FactStatus) : FactStatus :=
  (withinSME d s).and (differential.or discriminatory)

@[legal_model] def treatmentRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art40p3
     methods := [.literal, .systematic]
     supporting := [⟨art2p1, .relatedProvision, "同法中小企业范围。"⟩,
                    ⟨art2p2, .relatedProvision, "企业规模按行业标准核实。"⟩]
     conclusion := "对本法中小企业的差别待遇或歧视待遇任一成立，即违反本项禁令。"
     scopeNote := "限政府采购中的本项禁令。股权结构、经营年限、经营规模、财务指标等为开放列举。"
     externalFacts := ["境内依法设立与规模类别，所涉条件和待遇是否分别构成差别或歧视。"] },
   treatmentBreach⟩

theorem treatment_iff (d s x y : FactStatus) :
    treatmentBreach d s x y = .established ↔
      (d = .established ∧ s = .established) ∧ (x = .established ∨ y = .established) := by
  rw [treatmentBreach, FactStatus.and_eq_established_iff, scope_iff]
  cases x <;> cases y <;> simp [FactStatus.or]

@[legal_source] def art40p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_033", "2018-01-01", ⟨40, 0⟩, "4"⟩
  quotation := "政府采购部门应当在政府采购监督管理部门指定的媒体上及时向社会公开发布采购信息，为中小企业获得政府采购合同提供指导和服务。"

/-- 两个分量分别判断信息公开、指导服务义务的违反。部门身份属于两项的共同前提。 -/
@[legal_model] def departmentBreaches
    (department publicOnDesignatedMedia timely guidance service : FactStatus) :
    FactStatus × FactStatus :=
  (department.and (publicOnDesignatedMedia.and timely).not,
   department.and (guidance.and service).not)

@[legal_model] def departmentRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art40p4
     methods := [.literal]
     conclusion := "向社会公开须使用指定媒体并及时，指导与服务并列核查。两类义务独立。"
     scopeNote := "按同一采购事项查询。及时性指该指定媒体的公开，不能用其他媒体更早的消息替代。"
     externalFacts := ["政府采购部门身份、是否在监督管理部门指定媒体向社会发布及是否及时、是否为中小企业获得政府采购合同提供指导和服务。"] },
   departmentBreaches⟩

theorem department_iff (d p t g s : FactStatus) :
    ((departmentBreaches d p t g s).1 = .established ↔
      d = .established ∧ (p = .negated ∨ t = .negated)) ∧
    ((departmentBreaches d p t g s).2 = .established ↔
      d = .established ∧ (g = .negated ∨ s = .negated)) := by
  constructor
  · simp only [departmentBreaches, FactStatus.and_eq_established_iff]
    cases p <;> cases t <;> simp [FactStatus.and, FactStatus.not]
  · simp only [departmentBreaches, FactStatus.and_eq_established_iff]
    cases g <;> cases s <;> simp [FactStatus.and, FactStatus.not]

example :
    treatmentBreach .established .undetermined .established .negated = .undetermined ∧
    treatmentBreach .established .established .established .undetermined = .established ∧
    departmentBreaches .established .established .negated .established .established =
      (.established, .negated) ∧
    departmentBreaches .established .established .established .established .negated =
      (.negated, .established) := by
  decide

end CnLaw.Semantics.SMEPromotion.Procurement
