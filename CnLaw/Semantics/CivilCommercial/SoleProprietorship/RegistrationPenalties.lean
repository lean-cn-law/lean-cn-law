import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 个人独资企业登记、名称及执照违法责任
《中华人民共和国个人独资企业法》第33至35条，1999-08-30通过，2000-01-01施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html

按同一行为逐款独立核查本法规定的后果。抽取记录中补出的“个人”仅用于比对，
不据此增加身份限制。不处理跨法竞合、处罚减免、违法所得金额及刑事定罪。
-/
namespace CnLaw.Semantics.SoleProprietorship.RegistrationPenalties
open CnLaw CnLaw.Organization

/-- 各款列出的责任类型。罚款含本数，金额单位为分。 -/
@[legal_model, legal_non_action] inductive Consequence where
  | correction
  | timedCorrection
  | suspension
  | confiscation
  | fineUpTo (capFen : Nat)
  | revocationIfSerious
  | prosecutionIfCrime
  deriving DecidableEq, Repr

/-- fine 为罚款依据，withinCap 仅核拟议金额是否在上限内，零值不表示允许免罚。 -/
@[legal_model] structure Report where
  correction : FactStatus
  timedCorrection : FactStatus
  suspension : FactStatus
  confiscation : FactStatus
  fine : FactStatus
  withinCap : FactStatus
  revocation : FactStatus
  prosecution : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "逐项解释各款已绑定的责任清单，共用触发状态，附加责任单独取证。"]
def assess (terms : List Consequence) (basis serious crime : FactStatus) (amountFen : Nat) : Report :=
  { correction := if .correction ∈ terms then basis else .negated
    timedCorrection := if .timedCorrection ∈ terms then basis else .negated
    suspension := if .suspension ∈ terms then basis else .negated
    confiscation := if .confiscation ∈ terms then basis else .negated
    fine := if terms.any (fun | .fineUpTo _ => true | _ => false) then basis else .negated
    withinCap := match terms.findSome? (fun | .fineUpTo capFen => some capFen | _ => none) with
      | some capFen => if amountFen ≤ capFen then basis else .negated
      | none => .negated
    revocation := if .revocationIfSerious ∈ terms then basis.and serious else .negated
    prosecution := if .prosecutionIfCrime ∈ terms then basis.and crime else .negated }

/-- 第33条第1款。骗取登记须改正并处罚款，情节严重并处吊销。 -/
@[legal_model] def fraudTerms : LegalModel (List Consequence) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 33 "1"
    "违反本法规定，提交虚假文件或采取其他欺骗手段，取得企业登记的，责令改正，处以五千元以下的罚款；情节严重的，并处吊销营业执照。").literalModel
    "骗取登记须改正并处罚款，情节严重并处吊销。" "限本款独立依据，不确定实际罚款数额。"
    [.correction, .fineUpTo 500000, .revocationIfSerious]
    (externalFacts := ["虚假文件或其他欺骗手段、由此违法取得登记、情节严重。"])

@[legal_model] def fraudMap : LegalModel.EnumerationMapping fraudTerms :=
  fraudTerms.mapSingle
    "违反本法规定，提交虚假文件或采取其他欺骗手段，取得企业登记的，责令改正，处以五千元以下的罚款；情节严重的，并处吊销营业执照。"

@[norm_projection] def fraudProjection : LegalModel.EnumerationProjection fraudTerms :=
  fraudMap.statement .penalty "违反本法规定，提交虚假文件或采取其他欺骗手段，取得企业登记的个人"
    (decode := fraudMap.decodeExact
      "责令改正，处以五千元以下的罚款；情节严重的，并处吊销营业执照" fraudTerms.quotation)
    (prerequisites := ["违反本法规定，提交虚假文件或采取其他欺骗手段，取得企业登记"])
    (quantityConstraint := some "五千元以下")

@[legal_model] def fraudRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Report) := fraudTerms.withExpected
  (fun (falseFile otherDeceit obtainedByDeceit serious : FactStatus) (amountFen : Nat) =>
    assess fraudTerms.expected ((falseFile.or otherDeceit).and obtainedByDeceit) serious .undetermined amountFen)

theorem fraud_report (a b d s : FactStatus) (xFen : Nat) :
    fraudRule.expected a b d s xFen =
      let t := (a.or b).and d
      ⟨t, .negated, .negated, .negated, t,
       if xFen ≤ 500000 then t else .negated, t.and s, .negated⟩ := by rfl

/-- 第34条第1款。违法使用不符登记的名称须限期改正并处罚款。 -/
@[legal_model] def mismatchTerms : LegalModel (List Consequence) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 34 "1"
    "违反本法规定，个人独资企业使用的名称与其在登记机关登记的名称不相符合的，责令限期改正，处以二千元以下的罚款。").literalModel
    "违法使用不符登记的名称须限期改正并处罚款。" "限本款独立依据，不确定实际罚款数额。"
    [.timedCorrection, .fineUpTo 200000]
    (externalFacts := ["实际使用名称、该名称与登记名称违法不符。"])

@[legal_model] def mismatchMap : LegalModel.EnumerationMapping mismatchTerms :=
  mismatchTerms.mapSingle
    "违反本法规定，个人独资企业使用的名称与其在登记机关登记的名称不相符合的，责令限期改正，处以二千元以下的罚款。"

@[norm_projection] def mismatchProjection : LegalModel.EnumerationProjection mismatchTerms :=
  mismatchMap.statement .penalty "违反本法规定，个人独资企业使用的名称与其在登记机关登记的名称不相符合的个人独资企业"
    (decode := mismatchMap.decodeExact
      "责令限期改正，处以二千元以下的罚款" mismatchTerms.quotation)
    (prerequisites := ["违反本法规定，个人独资企业使用的名称与其在登记机关登记的名称不相符合"])
    (quantityConstraint := some "二千元以下")

@[legal_model] def mismatchRule : LegalModel
    (FactStatus → FactStatus → Nat → Report) := mismatchTerms.withExpected
  (fun (used inconsistent : FactStatus) (amountFen : Nat) =>
    assess mismatchTerms.expected (used.and inconsistent) .undetermined .undetermined amountFen)

theorem mismatch_report (u i : FactStatus) (xFen : Nat) :
    mismatchRule.expected u i xFen =
      let t := u.and i
      ⟨.negated, t, .negated, .negated, t,
       if xFen ≤ 200000 then t else .negated, .negated, .negated⟩ := by rfl

/-- 第35条第1款。任一行为即须改正、没收违法所得并罚款，严重时吊销。 -/
@[legal_model] def misuseTerms : LegalModel (List Consequence) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 35 "1"
    "涂改、出租、转让营业执照的，责令改正，没收违法所得，处以三千元以下的罚款；情节严重的，吊销营业执照。").literalModel
    "任一行为即须改正、没收违法所得并罚款，严重时吊销。" "限本款独立依据，不确定实际罚款数额。"
    [.correction, .confiscation, .fineUpTo 300000, .revocationIfSerious]
    (externalFacts := ["涂改、出租、转让、情节严重。"])

@[legal_model] def misuseMap : LegalModel.EnumerationMapping misuseTerms :=
  misuseTerms.mapSingle
    "涂改、出租、转让营业执照的，责令改正，没收违法所得，处以三千元以下的罚款；情节严重的，吊销营业执照。"

@[norm_projection] def misuseProjection : LegalModel.EnumerationProjection misuseTerms :=
  misuseMap.statement .penalty "涂改、出租、转让营业执照的个人"
    (decode := misuseMap.decodeExact
      "责令改正，没收违法所得，处以三千元以下的罚款；情节严重的，吊销营业执照" misuseTerms.quotation)
    (prerequisites := ["涂改、出租、转让营业执照"])
    (quantityConstraint := some "三千元以下")

@[legal_model] def misuseRule : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Report) := misuseTerms.withExpected
  (fun (altered leased transferred serious : FactStatus) (amountFen : Nat) =>
    assess misuseTerms.expected (altered.or (leased.or transferred)) serious .undetermined amountFen)

theorem misuse_report (a l r s : FactStatus) (xFen : Nat) :
    misuseRule.expected a l r s xFen =
      let t := a.or (l.or r)
      ⟨t, .negated, .negated, t, t,
       if xFen ≤ 300000 then t else .negated, t.and s, .negated⟩ := by rfl

/-- 第35条第2款。伪造须停业、没收违法所得并罚款，构成犯罪另追刑责。 -/
@[legal_model] def forgeryTerms : LegalModel (List Consequence) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_014", "1999-08-30"⟩ 35 "2"
    "伪造营业执照的，责令停业，没收违法所得，处以五千元以下的罚款。构成犯罪的，依法追究刑事责任。").literalModel
    "伪造须停业、没收违法所得并罚款，构成犯罪另追刑责。" "限本款独立依据，不确定实际罚款数额。"
    [.suspension, .confiscation, .fineUpTo 500000, .prosecutionIfCrime]
    (externalFacts := ["伪造、该行为构成犯罪。"])

@[legal_model] def forgeryMap : LegalModel.EnumerationMapping forgeryTerms :=
  forgeryTerms.mapSingle
    "伪造营业执照的，责令停业，没收违法所得，处以五千元以下的罚款。构成犯罪的，依法追究刑事责任。"

@[norm_projection] def forgeryProjection : LegalModel.EnumerationProjection forgeryTerms :=
  forgeryMap.statement .penalty "伪造营业执照的个人"
    (decode := forgeryMap.decodeExact
      "责令停业，没收违法所得，处以五千元以下的罚款；构成犯罪的，依法追究刑事责任" forgeryTerms.quotation)
    (prerequisites := ["伪造营业执照"])
    (quantityConstraint := some "五千元以下")

@[legal_model] def forgeryRule : LegalModel
    (FactStatus → FactStatus → Nat → Report) := forgeryTerms.withExpected
  (fun (forged crime : FactStatus) (amountFen : Nat) =>
    assess forgeryTerms.expected forged .undetermined crime amountFen)

theorem forgery_report (f c : FactStatus) (xFen : Nat) :
    forgeryRule.expected f c xFen =
      let t := f
      ⟨.negated, .negated, t, t, t,
       if xFen ≤ 500000 then t else .negated, .negated, t.and c⟩ := by rfl


/-- 未取得登记时，严重情节不能独立触发吊销。 -/
theorem fraud_revocation (a b d s : FactStatus) (xFen : Nat) :
    let r := fraudRule.expected a b d s xFen
    (r.revocation = .established ↔
      ((a = .established ∨ b = .established) ∧ d = .established) ∧ s = .established) ∧
    (r.revocation = .negated ↔
      ((a = .negated ∧ b = .negated) ∨ d = .negated) ∨ s = .negated) := by
  simp [fraud_report, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem mismatch_fine (u i : FactStatus) (xFen : Nat) :
    let r := mismatchRule.expected u i xFen
    (r.fine = .established ↔ u = .established ∧ i = .established) ∧
    (r.fine = .negated ↔ u = .negated ∨ i = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff u i, FactStatus.and_eq_negated_iff u i⟩

theorem misuse_confiscation (a l r s : FactStatus) (xFen : Nat) :
    let outcome := misuseRule.expected a l r s xFen
    (outcome.confiscation = .established ↔
      a = .established ∨ l = .established ∨ r = .established) ∧
    (outcome.confiscation = .negated ↔
      a = .negated ∧ l = .negated ∧ r = .negated) := by
  simp [misuse_report, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem forgery_crime (f c : FactStatus) (xFen : Nat) :
    let r := forgeryRule.expected f c xFen
    (r.prosecution = .established ↔ f = .established ∧ c = .established) ∧
    (r.prosecution = .negated ↔ f = .negated ∨ c = .negated) := by
  exact ⟨FactStatus.and_eq_established_iff f c, FactStatus.and_eq_negated_iff f c⟩

/-- 同一拟罚额能区分第35条两款的精确区间。 -/
theorem different_caps (xFen : Nat) (s c : FactStatus) :
    ((misuseRule.expected .negated .established .negated s xFen).withinCap = .negated ∧
     (forgeryRule.expected .established c xFen).withinCap = .established) ↔
    300000 < xFen ∧ xFen ≤ 500000 := by
  rw [misuse_report, forgery_report]
  by_cases h : xFen ≤ 300000
  · have hn : ¬ 300000 < xFen := by omega
    simp [h, hn, FactStatus.or]
  · have hp : 300000 < xFen := by omega
    by_cases k : xFen ≤ 500000 <;> simp [h, hp, k, FactStatus.or]

example : (fraudRule.expected .established .negated .negated .established 1).fine =
    .negated := by decide

example : fraudRule.expected .negated .established .established .undetermined 500000 =
    ⟨.established, .negated, .negated, .negated, .established, .established,
      .undetermined, .negated⟩ := by decide

example : (fraudRule.expected .undetermined .negated .established .negated 500001).fine =
    .undetermined ∧
    (fraudRule.expected .undetermined .negated .established .negated 500001).withinCap =
    .negated := by decide

example : (mismatchRule.expected .established .established 200000).withinCap = .established ∧
    (mismatchRule.expected .established .established 200001).withinCap = .negated ∧
    (mismatchRule.expected .negated .established 1).timedCorrection = .negated := by decide

example : misuseRule.expected .negated .undetermined .established .established 300000 =
    ⟨.established, .negated, .negated, .established, .established, .established,
      .established, .negated⟩ := by decide

example : forgeryRule.expected .established .undetermined 300001 =
    ⟨.negated, .negated, .established, .established, .established, .established,
      .negated, .undetermined⟩ := by decide

example : (forgeryRule.expected .negated .established 1).prosecution = .negated ∧
    (forgeryRule.expected .established .established 500001).prosecution = .established ∧
    (forgeryRule.expected .established .established 500001).withinCap = .negated := by decide

end CnLaw.Semantics.SoleProprietorship.RegistrationPenalties
