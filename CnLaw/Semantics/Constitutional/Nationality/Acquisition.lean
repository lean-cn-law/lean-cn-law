import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》出生取得、入籍与恢复
1980-09-10 通过、公布并施行（第18条）。`cn_02_005`。
官方公开文本见司法部行政复议网上服务平台所载文本；第7条第（三）项作“其他”，镜像 `法律/国籍法`（lexifina/china-law@8cfb75cf）该字作“其它”，引文从官方文本。

第3条不承认双重国籍，作为第8、13条“不得再保留外国国籍”的体系背景。
第4–6条分查出生取得三条路径；第5条除外须“定居外国”与“出生时即具有外国国籍”同时成立。
第7–8条查入籍申请条件与批准效果；第13条查恢复。
第9–12、14条退籍与禁限见既有 `PublicOffice.Eligibility` 中的 `Nationality` 命名空间，本专题不重复建模。
每次只查同一自然人、同一时点的核定事实。三值中，未定不作否定。
-/

namespace CnLaw.Semantics.Nationality.Acquisition
open CnLaw CnLaw.Organization

@[legal_source] def art3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 3, "1"⟩
  quotation := "中华人民共和国不承认中国公民具有双重国籍。"

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 4, "1"⟩
  quotation := "父母双方或一方为中国公民，本人出生在中国，具有中国国籍。"

@[legal_source] def art5 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 5, "1"⟩
  quotation := "父母双方或一方为中国公民，本人出生在外国，具有中国国籍；但父母双方或一方为中国公民并定居在外国，本人出生时即具有外国国籍的，不具有中国国籍。"

@[legal_source] def art6 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 6, "1"⟩
  quotation := "父母无国籍或国籍不明，定居在中国，本人出生在中国，具有中国国籍。"

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 7, "1"⟩
  quotation := "外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：\n\n一、中国人的近亲属；\n\n二、定居在中国的；\n\n三、有其他正当理由。"

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 8, "1"⟩
  quotation := "申请加入中国国籍获得批准的，即取得中国国籍；被批准加入中国国籍的，不得再保留外国国籍。"

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_005", "1980-09-10", 13, "1"⟩
  quotation := "曾有过中国国籍的外国人，具有正当理由，可以申请恢复中国国籍；被批准恢复中国国籍的，不得再保留外国国籍。"

/-- 出生取得共用的亲子与出生地事实。`parentChinese` 对应“父母双方或一方为中国公民”。 -/
@[legal_model] structure Birth where
  bornInChina : FactStatus
  parentChinese : FactStatus
  parentSettledAbroad : FactStatus
  foreignNationalityAtBirth : FactStatus
  parentsStatelessOrUnknown : FactStatus
  parentsSettledInChina : FactStatus

/-- 第4条：出生在中国且父母双方或一方为中国公民。 -/
@[legal_model] def byBirthInChina (b : Birth) : FactStatus :=
  b.bornInChina.and b.parentChinese

@[legal_model] def art4Rule : LegalModel (Birth → FactStatus) :=
  ⟨{ source := art4
     methods := [.literal]
     conclusion := "出生地与父母中国籍两项同时成立时依本条具有中国国籍。"
     scopeNote := "不处理第5、6条路径，也不因外国国籍自动排除。"
     externalFacts := ["出生地、父母双方或一方是否中国公民。"] }, byBirthInChina⟩

theorem art4_iff (b : Birth) :
    byBirthInChina b = .established ↔
      b.bornInChina = .established ∧ b.parentChinese = .established := by
  simp [byBirthInChina, FactStatus.and_eq_established_iff]

/-- 第5条除外：定居外国与出生时即具外国籍须同时成立。 -/
@[legal_model] def art5Exclusion (b : Birth) : FactStatus :=
  b.parentSettledAbroad.and b.foreignNationalityAtBirth

/-- 第5条：出生在外国且父母双方或一方为中国公民，且未落入除外。 -/
@[legal_model] def byBirthAbroad (b : Birth) : FactStatus :=
  b.bornInChina.not.and (b.parentChinese.and (art5Exclusion b).not)

@[legal_model] def art5Rule : LegalModel ((Birth → FactStatus) × (Birth → FactStatus)) :=
  ⟨{ source := art5
     methods := [.literal]
     conclusion := "除外须两项同时成立；仅定居外国或仅出生时有外国籍，均不单独排除中国国籍。"
     scopeNote := "出生在外国以否定“出生在中国”表示；不裁定外国法如何赋予外国籍。"
     externalFacts := ["出生地、父母中国籍、父母是否定居外国、出生时是否已具外国国籍。"] },
   (byBirthAbroad, art5Exclusion)⟩

@[legal_auxiliary "三值析取的纯逻辑消去引理"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的纯逻辑消去引理"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem art5_exclusion_iff (b : Birth) :
    art5Exclusion b = .established ↔
      b.parentSettledAbroad = .established ∧ b.foreignNationalityAtBirth = .established := by
  simp [art5Exclusion, FactStatus.and_eq_established_iff]

@[legal_auxiliary "三值合取为否定的纯逻辑消去引理"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art5_iff (b : Birth) :
    byBirthAbroad b = .established ↔
      b.bornInChina = .negated ∧ b.parentChinese = .established ∧
        (b.parentSettledAbroad = .negated ∨ b.foreignNationalityAtBirth = .negated) := by
  have hx :
      (art5Exclusion b).not = .established ↔
        b.parentSettledAbroad = .negated ∨ b.foreignNationalityAtBirth = .negated := by
    calc
      (art5Exclusion b).not = .established ↔ art5Exclusion b = .negated := not_est _
      _ ↔ b.parentSettledAbroad.and b.foreignNationalityAtBirth = .negated := by
          rfl
      _ ↔ b.parentSettledAbroad = .negated ∨ b.foreignNationalityAtBirth = .negated :=
          and_eq_negated_iff _ _
  simp [byBirthAbroad, FactStatus.and_eq_established_iff, not_est, hx]

/-- 仅定居外国、出生时外国籍未成立时，不落入第5条除外。 -/
theorem art5_settled_alone_not_exclusion (b : Birth)
    (h : b.parentSettledAbroad = .established)
    (h2 : b.foreignNationalityAtBirth = .negated) :
    art5Exclusion b = .negated := by
  simp [art5Exclusion, h, h2, FactStatus.and]

/-- 仅出生时有外国籍、未定居外国时，不落入第5条除外。 -/
theorem art5_foreign_alone_not_exclusion (b : Birth)
    (h : b.parentSettledAbroad = .negated)
    (h2 : b.foreignNationalityAtBirth = .established) :
    art5Exclusion b = .negated := by
  simp [art5Exclusion, h, h2, FactStatus.and]

/-- 出生在中国时第5条路径不成立，第4条仍可独立成立。 -/
theorem place_of_birth_separates (b : Birth)
    (hChina : b.bornInChina = .established)
    (hParent : b.parentChinese = .established) :
    byBirthInChina b = .established ∧ byBirthAbroad b ≠ .established := by
  constructor
  · exact (art4_iff b).2 ⟨hChina, hParent⟩
  · intro h
    simp [byBirthAbroad, hChina, FactStatus.not, FactStatus.and] at h

/-- 第6条：父母无国籍或国籍不明并定居中国，本人出生在中国。 -/
@[legal_model] def byStatelessParents (b : Birth) : FactStatus :=
  b.parentsStatelessOrUnknown.and (b.parentsSettledInChina.and b.bornInChina)

@[legal_model] def art6Rule : LegalModel (Birth → FactStatus) :=
  ⟨{ source := art6
     methods := [.literal]
     conclusion := "三项同时成立时依本条具有中国国籍。"
     scopeNote := "不与第4条父母为中国公民的路径混用。"
     externalFacts := ["父母无国籍或国籍不明、父母定居中国、本人出生在中国。"] },
   byStatelessParents⟩

theorem art6_iff (b : Birth) :
    byStatelessParents b = .established ↔
      b.parentsStatelessOrUnknown = .established ∧
        b.parentsSettledInChina = .established ∧ b.bornInChina = .established := by
  simp [byStatelessParents, FactStatus.and_eq_established_iff]

/-- 入籍申请事实。申请人须为外国人或无国籍人，由外部主体资格另核。 -/
@[legal_model] structure Naturalization where
  foreignOrStateless : FactStatus
  willingObey : FactStatus
  nearRelativeOfChinese : FactStatus
  settledInChina : FactStatus
  otherGoodReason : FactStatus
  approved : FactStatus

/-- 第7条：愿意遵守宪法法律，并具备三项条件之一。 -/
@[legal_model] def naturalizationEligible (n : Naturalization) : FactStatus :=
  n.foreignOrStateless.and
    (n.willingObey.and
      ((n.nearRelativeOfChinese.or n.settledInChina).or n.otherGoodReason))

@[legal_model] def art7Rule : LegalModel (Naturalization → FactStatus) :=
  ⟨{ source := art7
     methods := [.literal]
     conclusion := "三项正当条件择一即可，不能互相吸收；意愿与外国人/无国籍人资格另核。"
     scopeNote := "本条只判断可以申请批准的条件，不代替公安部审批。"
     externalFacts := ["外国人或无国籍人身份、守法意愿、近亲属、定居、其他正当理由。"] },
   naturalizationEligible⟩

theorem naturalization_eligible_iff (n : Naturalization) :
    naturalizationEligible n = .established ↔
      n.foreignOrStateless = .established ∧ n.willingObey = .established ∧
        (n.nearRelativeOfChinese = .established ∨ n.settledInChina = .established ∨
          n.otherGoodReason = .established) := by
  have h1 (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := either a b
  simp [naturalizationEligible, FactStatus.and_eq_established_iff, h1, or_assoc]

/-- 第8条前半句：获得批准即取得中国国籍。 -/
@[legal_model] def acquiresOnApproval (n : Naturalization) : FactStatus :=
  n.approved

/-- 第8条后半句：被批准加入的，不得再保留外国国籍。 -/
@[legal_model] def mustNotRetainForeignOnNaturalization (n : Naturalization) : FactStatus :=
  n.approved

@[legal_model] def art8Rule : LegalModel
    ((Naturalization → FactStatus) × (Naturalization → FactStatus)) :=
  ⟨{ source := art8
     methods := [.literal, .systematic]
     supporting :=
       [⟨art3, .relatedProvision, "不承认双重国籍，与不得再保留外国国籍一致。"⟩]
     conclusion := "批准同时产生取得效果与不得保留外国国籍的义务；未批准则两者均不依本条成立。"
     scopeNote := "不预断未交出外国护照等事实是否构成保留；义务成立与履行分开。"
     externalFacts := ["公安部是否批准加入。"] },
   (acquiresOnApproval, mustNotRetainForeignOnNaturalization)⟩

theorem art8_effects (n : Naturalization) :
    acquiresOnApproval n = n.approved ∧
      mustNotRetainForeignOnNaturalization n = n.approved := ⟨rfl, rfl⟩

theorem art8_approval_boundary :
    let n : Naturalization :=
      ⟨.established, .established, .established, .negated, .negated, .established⟩
    naturalizationEligible n = .established ∧
      acquiresOnApproval n = .established ∧
      mustNotRetainForeignOnNaturalization n = .established ∧
    let n' := { n with approved := .negated }
    acquiresOnApproval n' = .negated ∧
      mustNotRetainForeignOnNaturalization n' = .negated := by
  decide

/-- 恢复中国国籍的申请事实。 -/
@[legal_model] structure Restoration where
  formerlyChinese : FactStatus
  goodReason : FactStatus
  approved : FactStatus

/-- 第13条前半：曾有中国国籍的外国人，具有正当理由，可以申请恢复。 -/
@[legal_model] def restorationEligible (r : Restoration) : FactStatus :=
  r.formerlyChinese.and r.goodReason

/-- 第13条后半：被批准恢复的，不得再保留外国国籍。 -/
@[legal_model] def mustNotRetainForeignOnRestoration (r : Restoration) : FactStatus :=
  r.approved

/-- 批准恢复即恢复中国国籍（与第8条取得对称，原文以“恢复”表述）。 -/
@[legal_model] def restoresOnApproval (r : Restoration) : FactStatus :=
  r.approved

@[legal_model] def art13Rule : LegalModel
    ((Restoration → FactStatus) × (Restoration → FactStatus) × (Restoration → FactStatus)) :=
  ⟨{ source := art13
     methods := [.literal, .systematic]
     supporting :=
       [⟨art3, .relatedProvision, "不承认双重国籍，与不得再保留外国国籍一致。"⟩,
        ⟨art8, .relatedProvision, "入籍批准的取得与不得保留结构可对照。"⟩]
     conclusion := "资格与批准分开；批准产生恢复效果与不得保留外国国籍义务。"
     scopeNote := "不解释“正当理由”的具体类型；申请人现为外国人由外部核验。"
     externalFacts := ["曾有中国国籍、正当理由、公安部是否批准恢复。"] },
   (restorationEligible, restoresOnApproval, mustNotRetainForeignOnRestoration)⟩

theorem restoration_eligible_iff (r : Restoration) :
    restorationEligible r = .established ↔
      r.formerlyChinese = .established ∧ r.goodReason = .established := by
  simp [restorationEligible, FactStatus.and_eq_established_iff]

theorem art13_effects (r : Restoration) :
    restoresOnApproval r = r.approved ∧
      mustNotRetainForeignOnRestoration r = r.approved := ⟨rfl, rfl⟩

/-- 合成：第5条除外两项齐备时，纵有父母中国籍与出生在外国，亦不依第5条取得。 -/
theorem art5_exclusion_blocks_abroad (b : Birth)
    (hBorn : b.bornInChina = .negated)
    (hParent : b.parentChinese = .established)
    (hEx : art5Exclusion b = .established) :
    byBirthAbroad b = .negated := by
  simp [byBirthAbroad, hBorn, hParent, hEx, FactStatus.not, FactStatus.and]

/-- 合成：入籍三项条件仅近亲属成立时仍具备第7条资格；未批准则无第8条效果。 -/
theorem naturalization_relative_route :
    let n : Naturalization :=
      ⟨.established, .established, .established, .undetermined, .negated, .undetermined⟩
    naturalizationEligible n = .established ∧
      acquiresOnApproval n = .undetermined ∧
      mustNotRetainForeignOnNaturalization n = .undetermined := by
  decide

end CnLaw.Semantics.Nationality.Acquisition
