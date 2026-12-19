import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.FixedFines.Ecology

/-!
# 《中华人民共和国循环经济促进法》修复、再制造与翻新产品的销售

2009-01-01 施行，2018-10-26 修正并自公布日起施行。本模块只取修正版。
原文 https://www.mee.gov.cn/ywgz/fgbz/fl/201811/t20181114_673624.shtml

第39条第1款、第40条第2款分别查标准和显著标识。第56条另查是否缺少对应标识，
再分流到限期改正、罚款选择、吊销与赔偿。一次核对同一销售行为，不合并处罚。
-/

namespace CnLaw.Semantics.CircularEconomy.Resale
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_015", "2018-10-26", ⟨39, 0⟩, "1"⟩
  quotation := "回收的电器电子产品，经过修复后销售的，必须符合再利用产品标准，并在显著位置标识为再利用产品。"

/-- present 查对应类别的标识是否存在，prominent 查位置是否显著。 -/
@[legal_model] structure Mark where
  present : FactStatus
  prominent : FactStatus

/-- 两项义务分别输出违反状态，避免以达标推定已履行标识义务。 -/
@[legal_model] def repairedSale (sold recoveredElectronics repaired reuseStandard : FactStatus)
    (m : Mark) : FactStatus × FactStatus :=
  let applies := sold.and (recoveredElectronics.and repaired)
  (applies.and reuseStandard.not, applies.and (m.present.and m.prominent).not)

@[legal_model] def repairedRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Mark → FactStatus × FactStatus) :=
  ⟨{ source := art39
     methods := [.literal]
     conclusion := "回收电器电子产品经修复后销售，符合再利用产品标准和显著标明再利用产品须分别满足。"
     scopeNote := "限第一款的修复后销售，不判断第二款拆解和再生利用的交售义务。"
     externalFacts := ["产品种类、回收、修复与销售顺序、适用标准及检测结果、标识内容和位置。"] },
   repairedSale⟩

theorem repaired_violations (s e r q : FactStatus) (m : Mark) :
    let applies := s = .established ∧ e = .established ∧ r = .established
    ((repairedSale s e r q m).1 = .established ↔ applies ∧ q = .negated) ∧
    ((repairedSale s e r q m).2 = .established ↔
      applies ∧ (m.present = .negated ∨ m.prominent = .negated)) := by
  simp only [repairedSale, FactStatus.and_eq_established_iff]
  constructor
  · cases q <;> simp [FactStatus.not]
  · cases m with
    | mk a b => cases a <;> cases b <;> simp [FactStatus.and, FactStatus.not]

@[legal_source] def art40 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_015", "2018-10-26", ⟨40, 0⟩, "2"⟩
  quotation := "销售的再制造产品和翻新产品的质量必须符合国家规定的标准，并在显著位置标识为再制造产品或者翻新产品。"

/-- 此处核对国家规定的质量标准。属于任一类产品即可进入本款。 -/
@[legal_model] def reworkedSale (sold remanufactured refurbished nationalStandard : FactStatus)
    (m : Mark) : FactStatus × FactStatus :=
  let applies := sold.and (remanufactured.or refurbished)
  (applies.and nationalStandard.not, applies.and (m.present.and m.prominent).not)

@[legal_model] def reworkedRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Mark → FactStatus × FactStatus) :=
  ⟨{ source := art40
     methods := [.literal]
     conclusion := "再制造产品和翻新产品均须达标并显著标识，不要求产品兼具两种属性。"
     scopeNote := "不将第一款列举的支持对象当作第二款的封闭范围。"
     externalFacts := ["销售、再制造及翻新属性、国家规定的标准及质量、标识是否对应产品及位置。"] },
   reworkedSale⟩

theorem reworked_violations (s a b q : FactStatus) (m : Mark) :
    let applies := s = .established ∧ (a = .established ∨ b = .established)
    ((reworkedSale s a b q m).1 = .established ↔ applies ∧ q = .negated) ∧
    ((reworkedSale s a b q m).2 = .established ↔
      applies ∧ (m.present = .negated ∨ m.prominent = .negated)) := by
  have h : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [reworkedSale, FactStatus.and_eq_established_iff, h]
  constructor
  · cases q <;> simp [FactStatus.not]
  · cases m with
    | mk u v => cases u <;> cases v <;> simp [FactStatus.and, FactStatus.not]

@[legal_source] def art56 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_015", "2018-10-26", ⟨56, 0⟩, "1"⟩
  quotation := "违反本法规定，有下列行为之一的，由地方人民政府市场监督管理部门责令限期改正，可以处五千元以上五万元以下的罚款；逾期不改正的，依法吊销营业执照；造成损失的，依法承担赔偿责任："

@[legal_source] def art56i : LawSource.SourceText where
  provision := ⟨.registered "cn_07_015", "2018-10-26", ⟨56, 0⟩, "1"⟩
  quotation := "（一）销售没有再利用产品标识的再利用电器电子产品的；"

@[legal_source] def art56ii : LawSource.SourceText where
  provision := ⟨.registered "cn_07_015", "2018-10-26", ⟨56, 0⟩, "1"⟩
  quotation := "（二）销售没有再制造或者翻新产品标识的再制造或者翻新产品的。"

/-- 第56条的“没有”需单独核定。有标识但位置不显著时，是否因此丧失
本条所需的标识效力由外部核定，尚无结论时传 undetermined。 -/
@[legal_model] def missingMark (m : Mark) (placementDisqualifies : FactStatus) : FactStatus :=
  m.present.not.or (m.prominent.not.and placementDisqualifies)

@[legal_model] def absenceRule : LegalModel (Mark → FactStatus → FactStatus) :=
  ⟨{ source := art56i
     supporting := [⟨art56ii, .relatedProvision, "同条第二项也要求没有相应标识。"⟩,
       ⟨art39, .relatedProvision, "再利用产品须显著标识。"⟩,
       ⟨art40, .relatedProvision, "再制造、翻新产品须显著标识。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未标识可确认缺失。位置不显著违反位置要求，是否足以按没有标识处理另核。"
     scopeNote := "只核标识要件。两项分别取证，不假定旧货字样当然等效。"
     externalFacts := ["对应标识存在与否、位置、个案位置瑕疵是否足以否定标识效力。"] },
   missingMark⟩

theorem missing_iff (m : Mark) (d : FactStatus) :
    missingMark m d = .established ↔ m.present = .negated ∨
      (m.prominent = .negated ∧ d = .established) := by
  cases m with
  | mk p v => cases p <;> cases v <;> cases d <;> decide

/-- 销售、产品种类、两项各自的标识缺失状态。第（一）项不额外要求已经修复。 -/
@[legal_model] structure Sale where
  sold : FactStatus
  reusedElectronics : FactStatus
  remanufactured : FactStatus
  refurbished : FactStatus
  reuseMarkMissing : FactStatus
  reworkMarkMissing : FactStatus

/-- 是否触发地方人民政府市场监督管理部门责令限期改正。 -/
@[legal_model] def order (f : Sale) : FactStatus :=
  f.sold.and ((f.reusedElectronics.and f.reuseMarkMissing).or
    ((f.remanufactured.or f.refurbished).and f.reworkMarkMissing))

@[legal_model] def orderRule : LegalModel (Sale → FactStatus) :=
  ⟨{ source := art56
     supporting := [⟨art56i, .relatedProvision, "再利用电器电子产品及其标识。"⟩,
       ⟨art56ii, .relatedProvision, "再制造或翻新产品及其标识。"⟩]
     methods := [.literal]
     conclusion := "两项中的任意一项成立即触发限期改正，不以质量不达标为要件。"
     scopeNote := "只核本条所列销售行为，不判断具体执法机关管辖。"
     externalFacts := ["销售和产品类别分别核定。按两项分别输入对应标识缺失结论，可用 missingMark 辅助核对。"] },
   order⟩

theorem order_iff (f : Sale) :
    order f = .established ↔ f.sold = .established ∧
      ((f.reusedElectronics = .established ∧ f.reuseMarkMissing = .established) ∨
       ((f.remanufactured = .established ∨ f.refurbished = .established) ∧
         f.reworkMarkMissing = .established)) := by
  have h (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [order, FactStatus.and_eq_established_iff, h]

/-- 同一台回收修复后出售的再利用电器，标识存在但不显著。
第39条位置义务已违反，改变缺失认定仅改变第56条结果。 -/
theorem placement_boundary (classification : FactStatus) :
    let m : Mark := ⟨.established, .negated⟩
    (repairedSale .established .established .established .established m).2 = .established ∧
    order ⟨.established, .established, .negated, .negated,
      missingMark m classification, .negated⟩ = classification := by
  cases classification <;> decide

/-- 翻新产品即使达标，缺标仍须限期改正。单有质量问题不能倒推出缺标。 -/
theorem quality_contrast (position : FactStatus) :
    let noMark : Mark := ⟨.negated, position⟩
    let goodMark : Mark := ⟨.established, .established⟩
    reworkedSale .established .negated .established .established noMark = (.negated, .established) ∧
    order ⟨.established, .negated, .negated, .established,
      .negated, missingMark noMark .undetermined⟩ = .established ∧
    reworkedSale .established .negated .established .negated goodMark = (.established, .negated) ∧
    order ⟨.established, .negated, .negated, .established,
      .negated, missingMark goodMark .undetermined⟩ = .negated := by
  cases position <;> decide

/-- 两个后果依次为依法吊销营业执照、依法承担赔偿责任的本条事由。
overdue 表示经责令限期改正而逾期仍未改正，causedLoss 表示该违法行为造成损失。 -/
@[legal_model] def further (f : Sale) (overdue causedLoss : FactStatus) : FactStatus × FactStatus :=
  ((order f).and overdue, (order f).and causedLoss)

@[legal_model] def furtherRule : LegalModel (Sale → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art56
     methods := [.literal]
     conclusion := "吊销要求逾期不改正，赔偿要求造成损失，二者各有前提，均不以选择罚款为条件。"
     scopeNote := "限本条实体事由，不判断程序合法性、实际吊销或赔偿数额。"
     externalFacts := ["所列销售行为、责令与期限届满后未改正的事实、损失及因果关系。"] },
   further⟩

theorem further_iff (f : Sale) (o d : FactStatus) :
    ((further f o d).1 = .established ↔ order f = .established ∧ o = .established) ∧
    ((further f o d).2 = .established ↔ order f = .established ∧ d = .established) := by
  simp only [further, FactStatus.and_eq_established_iff, and_self]

theorem independent_consequences (f : Sale) (h : order f = .established) (o d : FactStatus) :
    further f o d = (o, d) := by
  rw [further, h]
  cases o <;> cases d <;> decide

/-- 分为最小单位，0 表示不选择罚款，负面结论只排除本条普通处罚方案。 -/
@[legal_model] def fineChoice (f : Sale) (fen : Nat) : FactStatus :=
  (order f).and (.ofBool (accepts (.band true 5000 50000) fen))

@[legal_model] def fineRule : LegalModel (Sale → Nat → FactStatus) :=
  ⟨{ source := art56
     methods := [.literal]
     conclusion := "列举的销售行为成立时可不罚款，选择罚款时为五千至五万元，包含两端。"
     scopeNote := "只查本条普通罚款选择，不推断具体裁量、减免或多行为合并。"
     assumptions := ["以整数分表示拟罚金额，零指省略罚款。"]
     externalFacts := ["所列销售行为、拟罚金额。"] },
   fineChoice⟩

theorem fine_iff (f : Sale) (n : Nat) :
    fineChoice f n = .established ↔ order f = .established ∧
      (n = 0 ∨ (500000 ≤ n ∧ n ≤ 5000000)) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [fineChoice, FactStatus.and_eq_established_iff, h, accepts_band]

/-- 把各项是否已证实投影为布尔值，核对既有罚款模块的肯定结论。
不从布尔值 false 反推事实已否定，新模型还可保留未定。 -/
theorem fixed_fine_agreement (f : Sale) (n : Nat) :
    fineChoice f n = .established ↔
      accepts (FixedFine.CircularEconomy.route (decide (f.sold = .established))
        (decide (f.reusedElectronics = .established ∧ f.reuseMarkMissing = .established))
        (decide ((f.remanufactured = .established ∨ f.refurbished = .established) ∧
          f.reworkMarkMissing = .established))) n = true := by
  rw [fine_iff, order_iff, FixedFine.CircularEconomy.admissible_iff]
  simp

/-- 缺证只影响尚在可选范围内的方案。金额越界时可直接排除。 -/
theorem pending_fine (f : Sale) (n : Nat) (h : order f = .undetermined) :
    fineChoice f n = .undetermined ↔ n = 0 ∨ (500000 ≤ n ∧ n ≤ 5000000) := by
  have hb (b : Bool) :
      FactStatus.undetermined.and (.ofBool b) = .undetermined ↔ b = true := by
    cases b <;> decide
  simp [fineChoice, h, hb, accepts_band]

theorem fine_edges :
    let f : Sale := ⟨.established, .negated, .established, .negated, .negated, .established⟩
    [0, 499999, 500000, 500001, 4999999, 5000000, 5000001].map (fineChoice f) =
      [.established, .negated, .established, .established, .established, .established, .negated] ∧
    further f .undetermined .established = (.undetermined, .established) := by decide

end CnLaw.Semantics.CircularEconomy.Resale
