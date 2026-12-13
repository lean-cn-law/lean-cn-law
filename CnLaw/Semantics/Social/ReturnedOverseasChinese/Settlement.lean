import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国归侨侨眷权益保护法》出境定居与待遇保障
1991-01-01 起施行，采用 2009-08-27 第二次修正文本（cn_06_003）。
国家信访局 https://www.gjxfj.gov.cn/gjxfj/xxgk/fgwj/flfg/webinfo/2016/03/1460585589853219.htm

第20条两款分别判断权益保护和既有待遇照发，第28条再区分补发赔偿、处分和追刑。
同一人、同一笔待遇、同一事件。FactStatus 表示已确认、已排除或未查明。
仅判断本条相应效果，不审查出境许可、身份取得或待遇核定程序。
-/
namespace CnLaw.Semantics.ReturnedOverseasChinese
open CnLaw CnLaw.Organization

/-- 身份按本法核定。出境定居事实与批准事实分开记录，不能用申请替代。 -/
@[legal_model] structure Settlement where
  returned : FactStatus
  family : FactStatus
  settledAbroad : FactStatus
  approved : FactStatus

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_003", "2009-08-27", ⟨20, 0⟩, "1"⟩
  quotation := "归侨、侨眷可以按照国家有关规定申请出境定居，经批准出境定居的，任何组织或者个人不得损害其合法权益。"

/-- 两款共用的身份与出境定居事实。 -/
@[legal_model] def settled (s : Settlement) : FactStatus :=
  (s.returned.or s.family).and s.settledAbroad

@[legal_model] def nonImpairment : LegalModel (Settlement → FactStatus) :=
  ⟨{ source := art20p1
     methods := [.literal]
     conclusion := "后句明列批准，对经批准出境定居的任一类主体，任何组织或个人均负不得损害其合法权益的义务。"
     scopeNote := "仅判断后句的保护条件，不推断申请获准或其他情形可以侵害。"
     externalFacts := ["归侨或侨眷身份、出境定居事实及相应批准。"] },
   fun s => (settled s).and s.approved⟩

theorem nonImpairment_iff (s : Settlement) :
    nonImpairment.expected s = .established ↔
      ((s.returned = .established ∨ s.family = .established) ∧
        s.settledAbroad = .established) ∧ s.approved = .established := by
  have either_iff (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [nonImpairment, settled, FactStatus.and_eq_established_iff, either_iff]

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_003", "2009-08-27", ⟨20, 0⟩, "2"⟩
  quotation := "离休、退休、退职的归侨、侨眷职工出境定居的，其离休金、退休金、退职金、养老金照发。"

/-- 三项身份均含职工要件。末四项分别表示本笔是否为本人原应享有的相应待遇，
不从职工身份推定给付项目，也不把不同款项拼成一笔。 -/
@[legal_model] structure Payment where
  specialRetiree : FactStatus
  retiree : FactStatus
  withdrawn : FactStatus
  specialRetirementPay : FactStatus
  retirementPay : FactStatus
  withdrawalPay : FactStatus
  pension : FactStatus

@[legal_model] def continuation : LegalModel (Settlement → Payment → FactStatus) :=
  ⟨{ source := art20p2
     supporting := [⟨art20p1, .relatedProvision, "同条第1款后句明列批准，规范的是一般权益保护。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第2款另列三类职工，照发指延续本人已有的四类款项中相应的一项，不创设新待遇。"
     scopeNote := "只提取第2款明示条件，不另加第1款的批准字段。配套规定的获准及领取手续须另核。"
     assumptions := ["逐笔判断，四项给付事实均已包含对本人原有权利的核查状态。"]
     externalFacts := ["本法身份、出境定居、离休或退休或退职职工身份及本笔原应享有的待遇。"] },
   fun s p => ((settled s).and (p.specialRetiree.or (p.retiree.or p.withdrawn))).and
     (p.specialRetirementPay.or (p.retirementPay.or (p.withdrawalPay.or p.pension)))⟩

theorem continuation_iff (s : Settlement) (p : Payment) :
    continuation.expected s p = .established ↔
      (((s.returned = .established ∨ s.family = .established) ∧ s.settledAbroad = .established) ∧
        (p.specialRetiree = .established ∨ p.retiree = .established ∨ p.withdrawn = .established)) ∧
      (p.specialRetirementPay = .established ∨ p.retirementPay = .established ∨
       p.withdrawalPay = .established ∨ p.pension = .established) := by
  have either_iff (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [continuation, settled, FactStatus.and_eq_established_iff, either_iff]

/-- 单纯出境而未定居，不触发两款所检验的定居后效果。 -/
theorem no_settlement (s : Settlement) (p : Payment) (h : s.settledAbroad = .negated) :
    nonImpairment.expected s = .negated ∧ continuation.expected s p = .negated := by
  cases e : s.returned.or s.family <;> simp [nonImpairment, continuation, settled, h, e, FactStatus.and]

/-- 退休侨眷已定居，只有养老金可能适用。批准和养老金资格的缺证分别传递。 -/
theorem approval_and_pension (a b : FactStatus) :
    let s : Settlement := ⟨.negated, .established, .established, a⟩
    nonImpairment.expected s = a ∧
      continuation.expected s ⟨.negated, .established, .negated, .negated, .negated, .negated, b⟩ = b := by
  cases a <;> cases b <;> decide

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_003", "2009-08-27", ⟨28, 0⟩, "1"⟩
  quotation := "违反本法第二十条第二款规定，停发、扣发、侵占或者挪用出境定居的归侨、侨眷的离休金、退休金、退职金、养老金的，有关单位或者有关主管部门应当责令补发，并依法给予赔偿；对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"

/-- 前四项为本笔应照发待遇受到的侵害，须核实行为性质，不能仅凭到账时间判定。
两项直接责任针对受审查人员，犯罪构成针对该事件另行认定。 -/
@[legal_model] structure Incident where
  stopped : FactStatus
  withheld : FactStatus
  appropriated : FactStatus
  diverted : FactStatus
  supervisorDirectlyResponsible : FactStatus
  otherDirectlyResponsible : FactStatus
  crime : FactStatus

/-- 责令补发与依法赔偿共用触发条件。处分和追刑各有附加要件。 -/
@[legal_model] structure Effects where
  arrearsAndCompensation : FactStatus
  discipline : FactStatus
  prosecution : FactStatus
  deriving DecidableEq

@[legal_model] def remedies : LegalModel (Settlement → Payment → Incident → Effects) :=
  ⟨{ source := art28
     supporting := [⟨art20p2, .relatedProvision, "第28条明文转致第20条第2款，核对同一笔照发义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "四种侵害任一成立即由有关单位或者有关主管部门责令补发并依法赔偿。两类直接责任人员受行政处分，追刑另看犯罪构成。"
     scopeNote := "不计算赔偿额，不确定具体机关、处分种类或罪名，未证成犯罪不排除其他后果。"
     externalFacts := ["对本笔款项的停发、扣发、侵占、挪用，人员直接责任及犯罪构成。"] },
   fun s p i =>
     let breach := (continuation.expected s p).and
       (i.stopped.or (i.withheld.or (i.appropriated.or i.diverted)))
     ⟨breach, breach.and (i.supervisorDirectlyResponsible.or i.otherDirectlyResponsible),
      breach.and i.crime⟩⟩

theorem arrears_iff (s : Settlement) (p : Payment) (i : Incident) :
    (remedies.expected s p i).arrearsAndCompensation = .established ↔
      continuation.expected s p = .established ∧
      (i.stopped = .established ∨ i.withheld = .established ∨
       i.appropriated = .established ∨ i.diverted = .established) := by
  have either_iff (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [remedies, FactStatus.and_eq_established_iff, either_iff]

theorem personal_effects_iff (s : Settlement) (p : Payment) (i : Incident) :
    let r := remedies.expected s p i
    (r.discipline = .established ↔ r.arrearsAndCompensation = .established ∧
      (i.supervisorDirectlyResponsible = .established ∨ i.otherDirectlyResponsible = .established)) ∧
    (r.prosecution = .established ↔ r.arrearsAndCompensation = .established ∧
      i.crime = .established) := by
  have either_iff (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [remedies, FactStatus.and_eq_established_iff, either_iff, and_self]

/-- 即使犯罪事实另已查明，本笔不属照发范围也不能由第28条推出任一后果。 -/
theorem outside_scope (s : Settlement) (p : Payment) (i : Incident)
    (h : continuation.expected s p = .negated) :
    remedies.expected s p i = ⟨.negated, .negated, .negated⟩ := by
  simp [remedies, h, FactStatus.and]

/-- 退职归侨的退职金，仅挪用一项待核，其他直接责任人员已确定、犯罪未定。
依次检验挪用成立、排除与证据不足。 -/
theorem diversion_boundary (d : FactStatus) :
    remedies.expected ⟨.established, .negated, .established, .established⟩
      ⟨.negated, .negated, .established, .negated, .negated, .established, .negated⟩
      ⟨.negated, .negated, .negated, d, .negated, .established, .undetermined⟩ =
      ⟨d, d, d.and .undetermined⟩ := by
  cases d <;> decide

/-- 合成对照：离休归侨的离休金被扣发，主管人员直接负责，未构成犯罪。
仅将主管人员的直接责任改为未查明，补发赔偿仍成立，处分待定。 -/
theorem withholding_examples :
    let s : Settlement := ⟨.established, .negated, .established, .established⟩
    let p : Payment := ⟨.established, .negated, .negated, .established, .negated, .negated, .negated⟩
    let i : Incident := ⟨.negated, .established, .negated, .negated, .established, .negated, .negated⟩
    remedies.expected s p i = ⟨.established, .established, .negated⟩ ∧
    remedies.expected s p { i with supervisorDirectlyResponsible := .undetermined } =
      ⟨.established, .undetermined, .negated⟩ ∧
    remedies.expected s p { i with withheld := .negated } =
      ⟨.negated, .negated, .negated⟩ := by decide

end CnLaw.Semantics.ReturnedOverseasChinese
