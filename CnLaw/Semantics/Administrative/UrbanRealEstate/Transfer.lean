import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 城市房地产管理法 · 转让、划拨报批与商品房预售
2019-08-26 第三次修正，2020-01-01 施行。第38条第1项转致第39条，
第66条只转致其中第一款。第40条另查划拨。第45条的投资门槛独立取证。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html

只判断对应条款条件，不推断合同效力、登记结果或具体处罚。金额均为分。
-/
namespace CnLaw.Semantics.UrbanRealEstate
open CnLaw CnLaw.Organization

@[legal_source] def art39Fee : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨39, 0⟩, "1"⟩
  quotation := "（一）按照出让合同约定已经支付全部土地使用权出让金，并取得土地使用权证书；"

@[legal_source] def art39Development : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨39, 0⟩, "1"⟩
  quotation := "（二）按照出让合同约定进行投资开发，属于房屋建设工程的，完成开发投资总额的百分之二十五以上，属于成片开发土地的，形成工业用地或者其他建设用地条件。"

@[legal_source] def art45Investment : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（三）按提供预售的商品房计算，投入开发建设的资金达到工程建设总投资的百分之二十五以上，并已经确定施工进度和竣工交付日期；"

/-- 交叉相乘，避免除法截断。缺金额或总投资为零时，留待复核计价口径。 -/
@[legal_model] def quarter : Option Nat → Option Nat → FactStatus
  | some n, some (t + 1) => .ofBool (decide (t + 1 ≤ 4 * n))
  | _, _ => .undetermined

@[legal_model] def quarterRule : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art39Development
     supporting := [⟨art45Investment, .relatedProvision, "第45条第1款第3项的相同比例，另取分子分母。"⟩]
     methods := [.literal]
     conclusion := "达到四分之一即满足数值门槛。"
     assumptions := ["精确到分，比例须有正的分母。"]
     scopeNote := "两个项目只共用比例运算。"
     externalFacts := ["各自评估对象下的实绩和总投资金额。"] },
   quarter⟩

theorem quarter_iff (n t : Option Nat) :
    quarter n t = .established ↔
      ∃ a b, n = some a ∧ t = some b ∧ 0 < b ∧ b ≤ 4 * a := by
  cases n with
  | none => simp [quarter]
  | some a =>
    cases t with
    | none => simp [quarter]
    | some b =>
      cases b with
      | zero => simp [quarter]
      | succ b =>
        by_cases h : b + 1 ≤ 4 * a <;> simp [quarter, h, FactStatus.ofBool]

theorem missing_basis (n t : Option Nat) :
    quarter n t = .undetermined ↔ n = none ∨ t = none ∨ t = some 0 := by
  cases n with
  | none => simp [quarter]
  | some a =>
    cases t with
    | none => simp [quarter]
    | some b =>
      cases b with
      | zero => simp [quarter]
      | succ b =>
        by_cases h : b + 1 ≤ 4 * a <;> simp [quarter, h, FactStatus.ofBool]

/-- 同样的投入与两个不同的已核实基数。正好达标与总额多一分。 -/
theorem extra_fen (a : Nat) (h : 0 < a) :
    quarter (some a) (some (4 * a)) = .established ∧
    quarter (some a) (some (4 * a + 1)) = .negated := by
  constructor
  · exact (quarter_iff _ _).2 ⟨a, 4 * a, rfl, rfl, by omega, Nat.le_refl _⟩
  · have bad : ¬ 4 * a + 1 ≤ 4 * a := by omega
    simp [quarter, bad, FactStatus.ofBool]

/-- 第39条第1款。房屋建设与成片开发的归类分别输入，未确定类型不自动归入另一类。 -/
@[legal_model] structure Development where
  feePaid : FactStatus
  landCertificate : FactStatus
  investedAsAgreed : FactStatus
  housing : FactStatus
  completedInvestment : Option Nat
  developmentTotal : Option Nat
  tract : FactStatus
  constructionReady : FactStatus

@[legal_model] def developmentMet (d : Development) : FactStatus :=
  FactStatus.all [d.feePaid, d.landCertificate, d.investedAsAgreed,
    d.housing.not.or (quarter d.completedInvestment d.developmentTotal),
    d.tract.not.or d.constructionReady]

@[legal_model] def developmentRule : LegalModel (Development → FactStatus) :=
  ⟨{ source := art39Development
     supporting := [⟨art39Fee, .relatedProvision, "第1项的缴款和证书条件仍须满足。"⟩]
     methods := [.literal]
     conclusion := "房屋建设查完成开发投资比例，成片开发查工业或其他建设用地条件。"
     scopeNote := "只检查出让取得土地使用权后转让的第39条第1款。"
     externalFacts := ["全额按约缴款、取得证书、按约投资、两类归属及各自的开发情况。"] },
   developmentMet⟩

theorem development_iff (d : Development) :
    developmentMet d = .established ↔
      d.feePaid = .established ∧ d.landCertificate = .established ∧
      d.investedAsAgreed = .established ∧
      (d.housing = .negated ∨ quarter d.completedInvestment d.developmentTotal = .established) ∧
      (d.tract = .negated ∨ d.constructionReady = .established) := by
  have cond (x y : FactStatus) :
      x.not.or y = .established ↔ x = .negated ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [developmentMet, FactStatus.all, FactStatus.and_eq_established_iff, cond]

/-- 单纯成片开发，无须输入房屋投资数据，建设用地条件不能省。 -/
theorem tract_only (n t : Option Nat) (ready : FactStatus) :
    developmentMet ⟨.established, .established, .established, .negated, n, t,
      .established, ready⟩ = ready := by
  cases ready <;> rfl

@[legal_source] def art39House : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨39, 0⟩, "2"⟩
  quotation := "转让房地产时房屋已经建成的，还应当持有房屋所有权证书。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨38, 0⟩, "1"⟩
  quotation := "（一）以出让方式取得土地使用权的，不符合本法第三十九条规定的条件的；"

@[legal_model] def barred (granted built houseTitle : FactStatus) (d : Development) : FactStatus :=
  granted.and ((developmentMet d).and (built.not.or houseTitle)).not

@[legal_model] def transferRule :
    LegalModel (FactStatus → FactStatus → FactStatus → Development → FactStatus) :=
  ⟨{ source := art38
     supporting := [⟨art39Fee, .relatedProvision, "第39条第1款第1项。"⟩,
       ⟨art39Development, .relatedProvision, "第39条第1款第2项。"⟩,
       ⟨art39House, .relatedProvision, "第39条第2款另加已建成房屋的证书要求。"⟩]
     methods := [.systematic]
     conclusion := "出让取得且第39条任一适用条件确定不满足，即触发第38条第1项。"
     scopeNote := "不判断其余六项。"
     externalFacts := ["土地使用权取得方式、开发情况、建成与房屋所有权证书状态。"] },
   barred⟩

theorem barred_iff (g b c : FactStatus) (d : Development) :
    barred g b c d = .established ↔ g = .established ∧
      (developmentMet d = .negated ∨ b = .established ∧ c = .negated) := by
  rw [barred, FactStatus.and_eq_established_iff]
  apply and_congr_right'
  cases developmentMet d <;> cases b <;> cases c <;> decide

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨66, 0⟩, "1"⟩
  quotation := "违反本法第三十九条第一款的规定转让土地使用权的，由县级以上人民政府土地管理部门没收违法所得，可以并处罚款。"

/-- 实际转让的对象须是土地使用权。这里查本条行为要件，不计算没收额或并罚。 -/
@[legal_model] def sanctionGround (granted rightTransferred : FactStatus) (d : Development) :=
  (granted.and rightTransferred).and (developmentMet d).not

@[legal_model] def sanctionRule : LegalModel (FactStatus → FactStatus → Development → FactStatus) :=
  ⟨{ source := art66
     methods := [.systematic]
     supporting := [⟨art39Fee, .relatedProvision, "属于转致的第一款。"⟩,
       ⟨art39Development, .relatedProvision, "同款的另一项。"⟩]
     conclusion := "第66条行为要件只援引第39条第1款。"
     scopeNote := "未查违法所得、执法权限或处罚裁量。"
     externalFacts := ["是否出让取得、是否已转让土地使用权、第39条第1款各项事实。"] },
   sanctionGround⟩

theorem sanction_iff (g r : FactStatus) (d : Development) :
    sanctionGround g r d = .established ↔
      (g = .established ∧ r = .established) ∧ developmentMet d = .negated := by
  simp only [sanctionGround, FactStatus.and_eq_established_iff]
  cases developmentMet d <;> simp [FactStatus.not]

/-- 第1款已满足，仅因房屋建成后缺证而禁止转让，不能由此推出第66条要件成立。 -/
theorem title_only (d : Development) (h : developmentMet d = .established) :
    barred .established .established .negated d = .established ∧
    sanctionGround .established .established d = .negated := by
  rw [barred, sanctionGround, h]
  decide

example :
    let d : Development := ⟨.established, .established, .established, .established,
      some 80000, some 320000, .negated, .undetermined⟩
    barred .established .established .negated d = .established ∧
    sanctionGround .established .established d = .negated ∧
    barred .established .undetermined .negated d = .undetermined := by decide

@[legal_source] def art40Ordinary : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨40, 0⟩, "1"⟩
  quotation := "以划拨方式取得土地使用权的，转让房地产时，应当按照国务院规定，报有批准权的人民政府审批。有批准权的人民政府准予转让的，应当由受让方办理土地使用权出让手续，并依照国家有关规定缴纳土地使用权出让金。"

@[legal_source] def art40Special : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨40, 0⟩, "2"⟩
  quotation := "以划拨方式取得土地使用权的，转让房地产报批时，有批准权的人民政府按照国务院规定决定可以不办理土地使用权出让手续的，转让方应当按照国务院规定将转让房地产所获收益中的土地收益上缴国家或者作其他处理。"

/-- 拟转让房地产。输出依次为报批、受让方办出让并缴款、转让方处理土地收益。
第三个输入是有权政府作出免办出让手续的决定，不是当事人自行未办。 -/
@[legal_model] def allocation (allocated approved waiver : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  (allocated, allocated.and (approved.and waiver.not), allocated.and waiver)

@[legal_model] def allocationRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art40Ordinary
     supporting := [⟨art40Special, .relatedProvision, "第2款改变义务主体和处理内容。"⟩]
     methods := [.systematic]
     conclusion := "划拨转让仍须报批。免办出让手续决定使通常的受让方义务转为转让方对土地收益的处理。"
     scopeNote := "只查履行路径，不认定已获准或实际存在收益，不将免办当作免审批。"
     assumptions := ["第2款是办理出让手续规则的特别路径，按决定核对处理义务，不计算应缴金额。"]
     externalFacts := ["划拨取得、准予转让、政府依国务院规定作出的免办决定。"] },
   allocation⟩

theorem allocation_iff (a p w : FactStatus) :
    (allocation a p w).1 = a ∧
    ((allocation a p w).2.1 = .established ↔
      a = .established ∧ p = .established ∧ w = .negated) ∧
    ((allocation a p w).2.2 = .established ↔ a = .established ∧ w = .established) := by
  cases w <;> simp [allocation, FactStatus.and_eq_established_iff, FactStatus.not]

theorem no_double_path (a p w : FactStatus) :
    (allocation a p w).2.1 = .established → (allocation a p w).2.2 ≠ .established := by
  intro h k
  have hw := ((allocation_iff a p w).2.1.mp h).2.2
  have hk := ((allocation_iff a p w).2.2.mp k).2
  rw [hw] at hk
  contradiction

example : allocation .established .established .undetermined =
    (.established, .undetermined, .undetermined) ∧
    allocation .established .established .established =
    (.established, .negated, .established) := by decide

@[legal_source] def art45Land : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（一）已交付全部土地使用权出让金，取得土地使用权证书；"

@[legal_source] def art45Planning : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（二）持有建设工程规划许可证；"

@[legal_source] def art45Permit : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "（四）向县级以上人民政府房产管理部门办理预售登记，取得商品房预售许可证明。"

/-- 只就提供预售的商品房取数，登记与许可各自核实。 -/
@[legal_model] structure Presale where
  feePaid : FactStatus
  landCertificate : FactStatus
  planningPermit : FactStatus
  constructionFunds : Option Nat
  projectTotal : Option Nat
  progressSet : FactStatus
  deliveryDateSet : FactStatus
  registered : FactStatus
  permitted : FactStatus

@[legal_model] def presaleMet (p : Presale) : FactStatus :=
  FactStatus.all [p.feePaid, p.landCertificate, p.planningPermit,
    quarter p.constructionFunds p.projectTotal, p.progressSet, p.deliveryDateSet, p.registered, p.permitted]

@[legal_model] def presaleRule : LegalModel (Presale → FactStatus) :=
  ⟨{ source := art45Investment
     supporting := [⟨art45Land, .relatedProvision, "第一项的出让金与证书。"⟩,
       ⟨art45Planning, .relatedProvision, "第二项的规划许可。"⟩,
       ⟨art45Permit, .relatedProvision, "第四项的登记与预售许可。"⟩]
     methods := [.literal]
     conclusion := "按预售商品房计算投入比例，并核实同款的缴费、证照、登记及工期要求。"
     scopeNote := "仅查第45条第一款，不判断合同备案或资金用途。"
     externalFacts := ["对应工程与预售范围、投入及总额、施工进度与竣工交付日期是否确定、款项及证照登记证据。"] },
   presaleMet⟩

theorem presale_iff (p : Presale) :
    presaleMet p = .established ↔
      p.feePaid = .established ∧ p.landCertificate = .established ∧
      p.planningPermit = .established ∧
      (∃ a b, p.constructionFunds = some a ∧ p.projectTotal = some b ∧ 0 < b ∧ b ≤ 4 * a) ∧
      p.progressSet = .established ∧ p.deliveryDateSet = .established ∧
      p.registered = .established ∧ p.permitted = .established := by
  simp [presaleMet, FactStatus.all, FactStatus.and_eq_established_iff, quarter_iff]

/-- 同一投入的两份合成核算表。转让表中总投资是四倍，预售表只多一分。
两种归集范围取自各自条款，不声称同一项目必须有这两套数字。 -/
theorem independent_bases (a : Nat) (h : 0 < a) :
    developmentMet ⟨.established, .established, .established, .established,
      some a, some (4 * a), .negated, .undetermined⟩ = .established ∧
    presaleMet ⟨.established, .established, .established, some a, some (4 * a + 1),
      .established, .established, .established, .established⟩ = .negated := by
  simp only [developmentMet, presaleMet, (extra_fen a h).1, (extra_fen a h).2]
  decide

example :
    let p : Presale := ⟨.established, .established, .established, some 2500, some 10000,
      .established, .established, .established, .established⟩
    presaleMet p = .established ∧
    presaleMet {p with permitted := .negated} = .negated ∧
    presaleMet {p with progressSet := .undetermined} = .undetermined ∧
    presaleMet {p with constructionFunds := some 2499} = .negated ∧
    presaleMet {p with constructionFunds := some 2501} = .established := by decide

end CnLaw.Semantics.UrbanRealEstate
