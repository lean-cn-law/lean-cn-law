import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国生态环境法典》危险废物污染防治核心规则

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 施行。
本模块以固定镜像 `lexifina/china-law@8cfb75cfc5` 的第 528、533、534、
535、536、537、538、543、544 条为法源，锚定危险废物定义、擅自处置禁令、
经营许可与委托限制、贮存一年期限及批准/法定例外、跨省转移批准、客货
同车禁令、转作他用前消除污染处理、过境转移禁令和医疗废物分类交处置义务。

每项事实按 `FactStatus` 三值记录：已证实、已否定、未核定。开放标准、
“擅自”“严重污染”“性质不相容”等要件及“国家规定”内容由外部核定，不
由模型推定。贮存一年期限按 `CnLaw.Kernel.TimePeriod` 公历逐年计算，不
折算为固定天数。第 529–532、535 条第 1–2 款、539–542、545 条以及各条
未建模款项留待后续专题；本模块不主张发现立法缺陷，具体适用待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.HazardousWaste

open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 三值逻辑辅助等式 -/

@[legal_auxiliary "三值逻辑中否定成立等价于原值为否定，供禁令与但书模型使用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑中析取成立等价于至少一项成立，供择一行为要件使用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中合取为否定等价于至少一项为否定，供义务不履行要件使用"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑中任一因子为否定时合取为否定"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑中任一因子为否定时合取为否定"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑中任一因子为肯定时析取为肯定"]
private theorem or_established_right (a : FactStatus) : a.or .established = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑中任一因子为肯定时析取为肯定"]
private theorem or_established_left (a : FactStatus) : FactStatus.established.or a = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑中任一因子为否定时析取等于另一因子"]
private theorem or_negated_right (a : FactStatus) : a.or .negated = a := by
  cases a <;> rfl

/-! ## 第 528 条：危险废物定义 -/

@[legal_source] def art528 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 528, "1"⟩
  quotation := "本法所称危险废物，是指列入国家危险废物名录或者根据国家规定的危险废物鉴别标准和鉴别方法认定的具有危险特性的固体废物。"

@[legal_model] structure WasteFacts where
  /-- 该物质属于固体废物。 -/
  solidWaste : FactStatus
  /-- 该物质列入国家危险废物名录。 -/
  listed : FactStatus
  /-- 根据国家规定的危险废物鉴别标准和鉴别方法认定具有危险特性。 -/
  identifiedHazardous : FactStatus

@[legal_model] def hazardousWaste : LegalModel (WasteFacts → FactStatus) :=
  ⟨{ source := art528
     methods := [.literal]
     conclusion := "须为固体废物，且列入国家危险废物名录或者依国家规定标准和方法认定具有危险特性，二者择一。"
     scopeNote := "仅判断本法危险废物定义；名录条目、鉴别标准和鉴别方法内容以及认定结论由外部核定。"
     externalFacts := ["是否属于固体废物、是否列入现行国家危险废物名录、鉴别认定是否具有危险特性。"] },
   fun f => f.solidWaste.and (f.listed.or f.identifiedHazardous)⟩

theorem hazardousWaste_iff (f : WasteFacts) :
    hazardousWaste.expected f = .established ↔
      f.solidWaste = .established ∧
        (f.listed = .established ∨ f.identifiedHazardous = .established) := by
  simp only [hazardousWaste, FactStatus.and_eq_established_iff, or_eq_established_iff]

theorem listed_suffices (f : WasteFacts)
    (hs : f.solidWaste = .established)
    (hl : f.listed = .established) :
    hazardousWaste.expected f = .established := by
  simp [hazardousWaste, hs, hl, FactStatus.or, FactStatus.and]

theorem hazardousWaste_open (f : WasteFacts)
    (hs : f.solidWaste = .established)
    (hl : f.listed = .undetermined)
    (hi : f.identifiedHazardous = .undetermined) :
    hazardousWaste.expected f = .undetermined := by
  simp [hazardousWaste, hs, hl, hi, FactStatus.or, FactStatus.and]

/-! ## 第 533 条第 2 款：擅自倾倒、堆放、丢弃、抛撒、遗撒或者焚烧禁令 -/

@[legal_source] def art533p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 533, "2"⟩
  quotation := "任何单位和个人不得擅自倾倒、堆放、丢弃、抛撒、遗撒或者焚烧危险废物。"

@[legal_model] structure DisposalFacts where
  /-- 倾倒危险废物。 -/
  dumping : FactStatus
  /-- 堆放危险废物。 -/
  piling : FactStatus
  /-- 丢弃危险废物。 -/
  discarding : FactStatus
  /-- 抛撒危险废物。 -/
  scattering : FactStatus
  /-- 遗撒危险废物。 -/
  leaking : FactStatus
  /-- 焚烧危险废物。 -/
  incinerating : FactStatus
  /-- 该行为系擅自实施，即无相应依据或授权。 -/
  unauthorized : FactStatus

@[legal_model] def unauthorizedDisposal : LegalModel (DisposalFacts → FactStatus) :=
  ⟨{ source := art533p2
     methods := [.literal]
     conclusion := "倾倒、堆放、丢弃、抛撒、遗撒、焚烧危险废物六类行为择一，且系擅自实施，即触及本款禁令。"
     scopeNote := "仅判断本款禁令；是否另有合法授权或依据由外部核定，不将“擅自”改写为绝对禁止。"
     externalFacts := ["是否实施所列任一行为；该行为是否未经相应依据或授权而擅自实施。"] },
   fun f =>
     (((((f.dumping.or f.piling).or f.discarding).or f.scattering).or f.leaking).or
        f.incinerating).and f.unauthorized⟩

theorem unauthorized_disposal_iff (f : DisposalFacts) :
    unauthorizedDisposal.expected f = .established ↔
      (f.dumping = .established ∨ f.piling = .established ∨
        f.discarding = .established ∨ f.scattering = .established ∨
        f.leaking = .established ∨ f.incinerating = .established) ∧
      f.unauthorized = .established := by
  simp only [unauthorizedDisposal, FactStatus.and_eq_established_iff,
    or_eq_established_iff, or_assoc]

theorem authorized_disposal_not_prohibited (f : DisposalFacts)
    (ha : f.unauthorized = .negated) :
    unauthorizedDisposal.expected f = .negated := by
  simp [unauthorizedDisposal, ha, and_negated_right]

theorem unauthorized_disposal_open (f : DisposalFacts)
    (hd : f.dumping = .established)
  (hu : f.unauthorized = .undetermined) :
    unauthorizedDisposal.expected f = .undetermined := by
  simp [unauthorizedDisposal, hd, hu, or_established_left, FactStatus.and]

/-! ## 第 534 条：危险废物经营许可与禁止委托无证主体 -/

@[legal_source] def art534p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 534, "1"⟩
  quotation := "从事收集、贮存、利用、处置危险废物经营活动的单位，应当按照国家规定取得许可证。许可证的具体管理办法由国务院制定。"

@[legal_source] def art534p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 534, "2"⟩
  quotation := "禁止无许可证或者不按照许可证的要求从事危险废物收集、贮存、利用、处置的经营活动。"

@[legal_source] def art534p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 534, "3"⟩
  quotation := "禁止将危险废物提供或者委托给无许可证的单位和个人从事收集、贮存、利用、处置活动。"

@[legal_model] structure OperationFacts where
  /-- 从事收集、贮存、利用、处置危险废物经营活动。 -/
  businessActivity : FactStatus
  /-- 已取得国家规定要求的危险废物经营许可证。 -/
  holdsPermit : FactStatus
  /-- 经营活动按照许可证的要求进行。 -/
  followsPermit : FactStatus

@[legal_model] def permitDuty : LegalModel (OperationFacts → FactStatus) :=
  ⟨{ source := art534p1
     methods := [.literal]
     conclusion := "从事经营活动的单位应当取得许可证；经营且无证即未履行该项义务。"
     scopeNote := "仅判断取得许可证义务是否未履行；许可证具体管理办法依国务院规定另核。"
     externalFacts := ["是否从事所列经营活动；是否已取得许可证。"] },
   fun f => f.businessActivity.and f.holdsPermit.not⟩

@[legal_model] def unlicensedOperation : LegalModel (OperationFacts → FactStatus) :=
  ⟨{ source := art534p2
     methods := [.literal]
     supporting := [
       ⟨art534p1, .relatedProvision, "第1款要求取得许可证，第2款禁止无证经营。"⟩,
       ⟨art534p3, .relatedProvision, "第3款另行禁止将危险废物提供或者委托给无证主体。"⟩]
     conclusion := "经营活动中无许可证，或者不按照许可证要求进行，二者择一即触及第2款禁令。"
     scopeNote := "仅判断第2款禁止情形；未取得许可证与不按证要求分别取证，许可条件和裁量另核。"
     externalFacts := ["是否从事经营活动；是否持有许可证；经营活动是否符合许可证要求。"] },
   fun f => f.businessActivity.and (f.holdsPermit.not.or f.followsPermit.not)⟩

@[legal_model] structure EntrustFacts where
  /-- 将危险废物提供或者委托给他人从事收集、贮存、利用、处置活动。 -/
  providedOrEntrusted : FactStatus
  /-- 接收方属于无许可证的单位或者个人。 -/
  recipientUnlicensed : FactStatus

@[legal_model] def unlicensedEntrust : LegalModel (EntrustFacts → FactStatus) :=
  ⟨{ source := art534p3
     methods := [.literal]
     supporting := [
       ⟨art534p1, .relatedProvision, "无许可证指未依第1款取得许可证。"⟩]
     conclusion := "将危险废物提供或者委托给无许可证的单位或者个人从事所列活动，即触及第3款禁令。"
     scopeNote := "仅判断接收方是否无证；不把个人一律推定为无证，个人或单位的持证事实由外部核定。"
     externalFacts := ["是否提供或者委托；接收方是否持有许可证。"] },
   fun f => f.providedOrEntrusted.and f.recipientUnlicensed⟩

theorem permit_duty_iff (f : OperationFacts) :
    permitDuty.expected f = .established ↔
      f.businessActivity = .established ∧ f.holdsPermit = .negated := by
  simp [permitDuty, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem unlicensed_operation_iff (f : OperationFacts) :
    unlicensedOperation.expected f = .established ↔
      f.businessActivity = .established ∧
        (f.holdsPermit = .negated ∨ f.followsPermit = .negated) := by
  simp only [unlicensedOperation, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

theorem licensed_compliant_operation_allowed (f : OperationFacts)
    (ha : f.businessActivity = .established)
    (hp : f.holdsPermit = .established)
    (hf : f.followsPermit = .established) :
    permitDuty.expected f = .negated ∧ unlicensedOperation.expected f = .negated := by
  simp [permitDuty, unlicensedOperation, ha, hp, hf,
    FactStatus.not, or_negated_right, and_negated_right]

theorem no_permit_operation_prohibited (f : OperationFacts)
    (ha : f.businessActivity = .established)
    (hp : f.holdsPermit = .negated) :
    unlicensedOperation.expected f = .established := by
  simp [unlicensedOperation, ha, hp, FactStatus.not, or_established_left,
    FactStatus.established_and]

theorem operation_and_entrust_open (f : OperationFacts) (g : EntrustFacts)
    (ha : f.businessActivity = .established)
    (hp : f.holdsPermit = .undetermined)
    (hf : f.followsPermit = .undetermined)
    (hg : g.providedOrEntrusted = .established)
    (hr : g.recipientUnlicensed = .undetermined) :
    unlicensedOperation.expected f = .undetermined ∧
      unlicensedEntrust.expected g = .undetermined := by
  constructor
  · simp [unlicensedOperation, ha, hp, hf, FactStatus.not, FactStatus.or, FactStatus.and]
  · simp [unlicensedEntrust, hg, hr, FactStatus.and]

theorem unlicensed_entrust_iff (f : EntrustFacts) :
    unlicensedEntrust.expected f = .established ↔
      f.providedOrEntrusted = .established ∧ f.recipientUnlicensed = .established := by
  simp [unlicensedEntrust, FactStatus.and_eq_established_iff]

theorem licensed_recipient_not_prohibited (f : EntrustFacts)
    (hr : f.recipientUnlicensed = .negated) :
    unlicensedEntrust.expected f = .negated := by
  simp [unlicensedEntrust, hr, and_negated_right]

/-! ## 第 535 条第 3 款：贮存一年上限、延期批准与法定例外 -/

@[legal_source] def art535p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 535, "3"⟩
  quotation := "从事收集、贮存、利用、处置危险废物经营活动的单位，贮存危险废物不得超过一年；确需延长期限的，应当报经颁发许可证的生态环境主管部门批准；法律、行政法规另有规定的除外。"

/-- 按 `TimePeriod` 从起算日不计入计算一年届满日，再判断观察日是否超过届满日。
届满日当日不算超过，次日超过；日期无效或观察日早于起算日时保留未决。 -/
@[legal_auxiliary "按公历逐年计算一年期限届满日并比较贮存观察日，避免以固定天数近似法定一年"]
def exceedsOneYear (start observed : Ymd) : FactStatus :=
  if !start.valid || !observed.valid || observed.lt start then
    .undetermined
  else
    match TimePeriod.computeRawPeriodEnd start (.years 1) .excludeStartDay
        (fun _ => .workday) with
    | .determined lastDay =>
        if lastDay.lt observed then .established else .negated
    | .unknown _ => .undetermined

@[legal_model] structure StorageFacts where
  /-- 主体属于从事收集、贮存、利用、处置危险废物经营活动的单位。 -/
  businessUnit : FactStatus
  /-- 贮存起始日。 -/
  start : Ymd
  /-- 被审查的贮存观察日。 -/
  observed : Ymd
  /-- 已报经颁发许可证的生态环境主管部门批准延长贮存期限。 -/
  extensionApproved : FactStatus
  /-- 法律、行政法规另有规定。 -/
  statutoryException : FactStatus

@[legal_model] def storageLimit : LegalModel (StorageFacts → FactStatus) :=
  ⟨{ source := art535p3
     methods := [.literal, .systematic]
     supporting := [
       ⟨art534p1, .relatedProvision, "颁发许可证的机关及经营单位范围衔接第534条第1款。"⟩]
     conclusion := "经营活动单位贮存超过一年，且既未经延期批准、又无法律或行政法规另有规定时，触及期限禁令。"
     scopeNote := "仅判断第3款期限禁令；一年按公历逐年计算，届满日当日不超期，次日超期。仅在第535条第3款主体范围内适用，不向其他产生单位扩张。法定例外限于法律、行政法规。"
     externalFacts := ["是否属于经营活动单位；贮存起算日与观察日；是否已获延期批准；是否存在法律、行政法规另有规定。"] },
   fun f =>
     f.businessUnit.and
       ((exceedsOneYear f.start f.observed).and
         (f.extensionApproved.or f.statutoryException).not)⟩

theorem storage_limit_iff (f : StorageFacts) :
    storageLimit.expected f = .established ↔
      f.businessUnit = .established ∧
      exceedsOneYear f.start f.observed = .established ∧
      f.extensionApproved = .negated ∧ f.statutoryException = .negated := by
  simp only [storageLimit, FactStatus.and_eq_established_iff,
    not_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem storage_limit_lawful (f : StorageFacts)
    (hb : f.businessUnit = .established)
    (h : f.extensionApproved = .established ∨ f.statutoryException = .established) :
    storageLimit.expected f = .negated := by
  rcases h with h | h <;>
    simp [storageLimit, hb, h, FactStatus.not, or_established_left,
      or_established_right, and_negated_right]

theorem storage_limit_non_business (f : StorageFacts)
    (hb : f.businessUnit = .negated) :
    storageLimit.expected f = .negated := by
  simp [storageLimit, hb, and_negated_left]

theorem storage_limit_open (f : StorageFacts)
    (hb : f.businessUnit = .established)
    (hy : exceedsOneYear f.start f.observed = .established)
    (ha : f.extensionApproved = .undetermined)
    (he : f.statutoryException = .negated) :
    storageLimit.expected f = .undetermined := by
  simp [storageLimit, hb, hy, ha, he, FactStatus.not, or_negated_right,
    FactStatus.established_and]

theorem storage_limit_year_edges (approved exception : FactStatus) :
    storageLimit.expected
        { businessUnit := .established
          start := { year := 2026, month := 1, day := 1 }
          observed := { year := 2027, month := 1, day := 1 }
          extensionApproved := approved
          statutoryException := exception } = .negated ∧
      (approved = .negated → exception = .negated →
        storageLimit.expected
          { businessUnit := .established
            start := { year := 2026, month := 1, day := 1 }
            observed := { year := 2027, month := 1, day := 2 }
            extensionApproved := approved
            statutoryException := exception } = .established) := by
  constructor
  · have h : exceedsOneYear { year := 2026, month := 1, day := 1 }
        { year := 2027, month := 1, day := 1 } = .negated := by
      decide
    simp [storageLimit, h, and_negated_left, and_negated_right]
  · intro ha he
    have h : exceedsOneYear { year := 2026, month := 1, day := 1 }
        { year := 2027, month := 1, day := 2 } = .established := by
      decide
    simp [storageLimit, h, ha, he, FactStatus.not, or_negated_right,
      FactStatus.and_established]

theorem storage_limit_leap_year_edges (approved exception : FactStatus)
    (ha : approved = .negated) (he : exception = .negated) :
    storageLimit.expected
        { businessUnit := .established
          start := { year := 2024, month := 2, day := 29 }
          observed := { year := 2025, month := 2, day := 28 }
          extensionApproved := approved
          statutoryException := exception } = .negated ∧
      storageLimit.expected
        { businessUnit := .established
          start := { year := 2024, month := 2, day := 29 }
          observed := { year := 2025, month := 3, day := 1 }
          extensionApproved := approved
          statutoryException := exception } = .established := by
  constructor
  · have h : exceedsOneYear { year := 2024, month := 2, day := 29 }
        { year := 2025, month := 2, day := 28 } = .negated := by
      decide
    simp [storageLimit, h, and_negated_left, and_negated_right]
  · have h : exceedsOneYear { year := 2024, month := 2, day := 29 }
        { year := 2025, month := 3, day := 1 } = .established := by
      decide
    simp [storageLimit, h, ha, he, FactStatus.not, or_negated_right,
      FactStatus.and_established]

theorem storage_limit_invalid_date_open :
    storageLimit.expected
        { businessUnit := .established
          start := { year := 2026, month := 1, day := 1 }
          observed := { year := 2027, month := 13, day := 1 }
          extensionApproved := .negated
          statutoryException := .negated } = .undetermined ∧
      storageLimit.expected
        { businessUnit := .established
          start := { year := 2026, month := 1, day := 1 }
          observed := { year := 2025, month := 1, day := 1 }
          extensionApproved := .negated
          statutoryException := .negated } = .undetermined := by
  decide

/-! ## 第 536 条第 2 款：跨省转移批准 -/

@[legal_source] def art536p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 536, "2"⟩
  quotation := "跨省、自治区、直辖市转移危险废物的，应当向危险废物移出地省级人民政府生态环境主管部门申请。移出地省级人民政府生态环境主管部门应当及时商经接受地省级人民政府生态环境主管部门同意后，在规定期限内批准转移该危险废物，并将批准信息通报相关省级人民政府生态环境主管部门和交通运输主管部门。未经批准的，不得转移。"

@[legal_model] structure CrossProvinceTransferFacts where
  /-- 转移跨省、自治区、直辖市进行。 -/
  crossProvince : FactStatus
  /-- 已取得移出地省级人民政府生态环境主管部门批准。 -/
  approved : FactStatus

@[legal_model] def crossProvinceTransferBan :
    LegalModel (CrossProvinceTransferFacts → FactStatus) :=
  ⟨{ source := art536p2
     methods := [.literal]
     conclusion := "跨省、自治区、直辖市转移危险废物且未经批准的，不得转移。"
     scopeNote := "仅判断“未经批准的，不得转移”；申请、商经接受地同意、期限和通报等程序及机关职责另核。"
     externalFacts := ["转移是否跨省、自治区、直辖市；是否已取得省级生态环境主管部门批准。"] },
   fun f => f.crossProvince.and f.approved.not⟩

theorem cross_province_transfer_iff (f : CrossProvinceTransferFacts) :
    crossProvinceTransferBan.expected f = .established ↔
      f.crossProvince = .established ∧ f.approved = .negated := by
  simp [crossProvinceTransferBan, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem approved_transfer_not_prohibited (f : CrossProvinceTransferFacts)
    (hc : f.crossProvince = .established)
    (ha : f.approved = .established) :
    crossProvinceTransferBan.expected f = .negated := by
  simp [crossProvinceTransferBan, hc, ha, FactStatus.not, and_negated_right]

theorem cross_province_transfer_open (f : CrossProvinceTransferFacts)
    (hc : f.crossProvince = .established)
    (ha : f.approved = .undetermined) :
    crossProvinceTransferBan.expected f = .undetermined := by
  simp [crossProvinceTransferBan, hc, ha, FactStatus.not, FactStatus.and]

theorem same_province_not_triggered (f : CrossProvinceTransferFacts)
    (hc : f.crossProvince = .negated) :
    crossProvinceTransferBan.expected f = .negated := by
  simp [crossProvinceTransferBan, hc, and_negated_left]

/-! ## 第 537 条第 2 款：禁止危险废物与旅客同车运输 -/

@[legal_source] def art537p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 537, "2"⟩
  quotation := "禁止将危险废物与旅客在同一运输工具上载运。"

@[legal_model] structure CoLoadingFacts where
  /-- 该运输工具载运危险废物。 -/
  hazardousWasteCarried : FactStatus
  /-- 该运输工具载运旅客。 -/
  passengersCarried : FactStatus
  /-- 危险废物与旅客处于同一运输工具。 -/
  sameVehicle : FactStatus

@[legal_model] def coLoadingBan : LegalModel (CoLoadingFacts → FactStatus) :=
  ⟨{ source := art537p2
     methods := [.literal]
     conclusion := "危险废物与旅客在同一运输工具上载运，三项事实同时成立即触及禁令。"
     scopeNote := "仅判断第2款同车禁令；第1款防污染措施及危险货物运输规定另核，本条无但书。"
     externalFacts := ["是否载运危险废物；是否载运旅客；是否处于同一运输工具。"] },
   fun f => f.hazardousWasteCarried.and (f.passengersCarried.and f.sameVehicle)⟩

theorem co_loading_iff (f : CoLoadingFacts) :
    coLoadingBan.expected f = .established ↔
      f.hazardousWasteCarried = .established ∧ f.passengersCarried = .established ∧
        f.sameVehicle = .established := by
  simp only [coLoadingBan, FactStatus.and_eq_established_iff]

theorem co_loading_boundaries (f : CoLoadingFacts) :
    (f.sameVehicle = .negated → coLoadingBan.expected f = .negated) ∧
      (f.hazardousWasteCarried = .established → f.passengersCarried = .established →
        f.sameVehicle = .undetermined → coLoadingBan.expected f = .undetermined) := by
  constructor
  · intro hs
    simp [coLoadingBan, hs, and_negated_right]
  · intro hw hp hs
    simp [coLoadingBan, hw, hp, hs, FactStatus.and]

/-! ## 第 538 条：转作他用的消除污染处理前置 -/

@[legal_source] def art538 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 538, "1"⟩
  quotation := "收集、贮存、运输、利用、处置危险废物的场所、设施、设备和容器、包装物及其他物品转作他用时，应当按照国家规定经过消除污染处理，方可使用。"

@[legal_model] structure ReuseFacts where
  /-- 该场所、设施、设备、容器、包装物或其他物品曾用于收集、贮存、运输、利用、处置危险废物。 -/
  priorHazardousUse : FactStatus
  /-- 该等场所、设施、设备、容器、包装物或其他物品转作他用。 -/
  convertedToOtherUse : FactStatus
  /-- 已按照国家规定经过消除污染处理。 -/
  decontaminationDone : FactStatus

@[legal_model] def conversionPrecondition : LegalModel (ReuseFacts → FactStatus) :=
  ⟨{ source := art538
     methods := [.literal]
     conclusion := "曾用于危险废物相关活动的场所、设施、设备、容器、包装物及其他物品转作他用时，未按国家规定经过消除污染处理的，使用前置条件未满足。"
     scopeNote := "仅判断消除污染处理前置条件是否未满足，不判断是否实际使用、污染程度或处罚；国家规定的处理要求由外部核定。"
     externalFacts := ["是否曾用于所列危险废物活动；是否转作他用；是否已按国家规定完成消除污染处理。"] },
   fun f =>
     f.priorHazardousUse.and (f.convertedToOtherUse.and f.decontaminationDone.not)⟩

theorem conversion_precondition_iff (f : ReuseFacts) :
    conversionPrecondition.expected f = .established ↔
      f.priorHazardousUse = .established ∧ f.convertedToOtherUse = .established ∧
        f.decontaminationDone = .negated := by
  simp only [conversionPrecondition, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem conversion_precondition_boundaries (f : ReuseFacts) :
    (f.priorHazardousUse = .established → f.convertedToOtherUse = .established →
      f.decontaminationDone = .established → conversionPrecondition.expected f = .negated) ∧
      (f.priorHazardousUse = .established → f.convertedToOtherUse = .established →
        f.decontaminationDone = .undetermined →
        conversionPrecondition.expected f = .undetermined) ∧
      (f.convertedToOtherUse = .negated → conversionPrecondition.expected f = .negated) := by
  constructor
  · intro hu hc hd
    simp [conversionPrecondition, hu, hc, hd, FactStatus.not, and_negated_right]
  · constructor
    · intro hu hc hd
      simp [conversionPrecondition, hu, hc, hd, FactStatus.not, FactStatus.and]
    · intro hc
      simp [conversionPrecondition, hc, and_negated_left, and_negated_right]

/-! ## 第 543 条：禁止过境转移危险废物 -/

@[legal_source] def art543 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 543, "1"⟩
  quotation := "禁止经中华人民共和国过境转移危险废物。"

@[legal_model] structure TransitFacts where
  /-- 转移对象属于本法危险废物。 -/
  hazardousWaste : FactStatus
  /-- 经中华人民共和国过境转移。 -/
  transitThroughPrc : FactStatus

@[legal_model] def transitBan : LegalModel (TransitFacts → FactStatus) :=
  ⟨{ source := art543
     methods := [.literal]
     supporting := [
       ⟨art528, .relatedProvision, "过境转移对象“危险废物”依第528条定义核定。"⟩]
     conclusion := "经中华人民共和国过境转移危险废物的，触及本条绝对禁令，无但书。"
     scopeNote := "仅判断过境转移危险废物禁令；是否属于危险废物依第528条外部核定，不增设例外。"
     externalFacts := ["转移对象是否属于第528条危险废物；是否经中华人民共和国过境转移。"] },
   fun f => f.hazardousWaste.and f.transitThroughPrc⟩

theorem transit_ban_iff (f : TransitFacts) :
    transitBan.expected f = .established ↔
      f.hazardousWaste = .established ∧ f.transitThroughPrc = .established := by
  simp [transitBan, FactStatus.and_eq_established_iff]

theorem transit_boundaries (f : TransitFacts) :
    (f.hazardousWaste = .negated → transitBan.expected f = .negated) ∧
      (f.hazardousWaste = .established → f.transitThroughPrc = .undetermined →
        transitBan.expected f = .undetermined) := by
  constructor
  · intro hh
    simp [transitBan, hh, and_negated_left]
  · intro hh ht
    simp [transitBan, hh, ht, FactStatus.and]

/-! ## 第 544 条：医疗废物分类收集交处置与防泄漏 -/

@[legal_source] def art544p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 544, "1"⟩
  quotation := "医疗废物按照国家危险废物名录管理。县级以上地方人民政府应当加强医疗废物集中处置能力建设。"

@[legal_source] def art544p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 544, "3"⟩
  quotation := "医疗卫生机构应当依法分类收集本单位产生的医疗废物，交由医疗废物集中处置单位处置。医疗废物集中处置单位应当及时收集、运输和处置医疗废物。"

@[legal_source] def art544p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 544, "4"⟩
  quotation := "医疗卫生机构和医疗废物集中处置单位，应当采取有效措施，防止医疗废物流失、泄漏、渗漏、扩散。"

@[legal_model] structure MedicalHandoverFacts where
  /-- 医疗卫生机构产生医疗废物。 -/
  generatesMedicalWaste : FactStatus
  /-- 已依法分类收集本单位产生的医疗废物。 -/
  classifiedCollection : FactStatus
  /-- 已将医疗废物交由他人处置。 -/
  handedOver : FactStatus
  /-- 接收方属于医疗废物集中处置单位。 -/
  recipientCentralized : FactStatus

@[legal_model] def medicalHandover :
    LegalModel (MedicalHandoverFacts → FactStatus × FactStatus) :=
  ⟨{ source := art544p3
     methods := [.literal]
     supporting := [
       ⟨art544p1, .relatedProvision, "医疗废物按国家危险废物名录管理；本款课以医疗卫生机构分类收集和交集中处置单位义务。"⟩]
     conclusion := "医疗卫生机构产生医疗废物时，须分类收集并交由医疗废物集中处置单位处置，二项要求须同时满足。"
     scopeNote := "仅判断医疗卫生机构分类收集及该项交处置要求是否未满足；集中处置单位自身收集运输处置义务、及时性及其他款项另核。"
     externalFacts := ["是否产生医疗废物；是否依法分类收集；是否实际交付；接收方是否为医疗废物集中处置单位。"] },
   fun f =>
     let requirement := f.classifiedCollection.and (f.handedOver.and f.recipientCentralized)
     (f.generatesMedicalWaste, f.generatesMedicalWaste.and requirement.not)⟩

@[legal_model] structure MedicalPreventionFacts where
  /-- 主体属于医疗卫生机构。 -/
  medicalInstitution : FactStatus
  /-- 主体属于医疗废物集中处置单位。 -/
  centralizedUnit : FactStatus
  /-- 已采取有效措施防止医疗废物流失、泄漏、渗漏、扩散。 -/
  effectiveMeasures : FactStatus

@[legal_model] def medicalPrevention : LegalModel (MedicalPreventionFacts → FactStatus) :=
  ⟨{ source := art544p4
     methods := [.literal]
     conclusion := "医疗卫生机构或者医疗废物集中处置单位未采取有效措施防止流失、泄漏、渗漏、扩散的，防范义务未满足。"
     scopeNote := "仅判断是否采取有效措施这一防范义务；实际是否发生流失等事件及因果关系不由此直接推定，措施是否有效由外部核定。"
     externalFacts := ["主体是否属于医疗卫生机构或集中处置单位；是否已采取有效措施防止流失、泄漏、渗漏、扩散。"] },
   fun f => (f.medicalInstitution.or f.centralizedUnit).and f.effectiveMeasures.not⟩

theorem medical_handover_iff (f : MedicalHandoverFacts) :
    (medicalHandover.expected f).2 = .established ↔
      f.generatesMedicalWaste = .established ∧
        (f.classifiedCollection = .negated ∨ f.handedOver = .negated ∨
          f.recipientCentralized = .negated) := by
  simp only [medicalHandover, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff]

theorem medical_handover_boundaries (f : MedicalHandoverFacts) :
    (f.generatesMedicalWaste = .established → f.classifiedCollection = .established →
      f.handedOver = .established → f.recipientCentralized = .established →
      (medicalHandover.expected f).2 = .negated) ∧
      (f.generatesMedicalWaste = .established → f.classifiedCollection = .established →
        f.handedOver = .undetermined → f.recipientCentralized = .established →
        (medicalHandover.expected f).2 = .undetermined) ∧
      (f.generatesMedicalWaste = .negated → (medicalHandover.expected f).2 = .negated) := by
  constructor
  · intro hg hc hh hr
    simp [medicalHandover, hg, hc, hh, hr, FactStatus.and, FactStatus.not]
  · constructor
    · intro hg hc hh hr
      simp [medicalHandover, hg, hc, hh, hr, FactStatus.and, FactStatus.not]
    · intro hg
      simp [medicalHandover, hg, and_negated_left]

theorem medical_prevention_iff (f : MedicalPreventionFacts) :
    medicalPrevention.expected f = .established ↔
      (f.medicalInstitution = .established ∨ f.centralizedUnit = .established) ∧
        f.effectiveMeasures = .negated := by
  simp only [medicalPrevention, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

theorem medical_prevention_boundaries (f : MedicalPreventionFacts) :
    ((f.medicalInstitution = .established ∨ f.centralizedUnit = .established) →
      f.effectiveMeasures = .established → medicalPrevention.expected f = .negated) ∧
      ((f.medicalInstitution = .established ∨ f.centralizedUnit = .established) →
        f.effectiveMeasures = .undetermined → medicalPrevention.expected f = .undetermined) ∧
      (f.medicalInstitution = .negated → f.centralizedUnit = .negated →
        medicalPrevention.expected f = .negated) := by
  constructor
  · intro hs hm
    rcases hs with hs | hs <;>
      simp [medicalPrevention, hs, hm, FactStatus.not,
        or_established_left, or_established_right, and_negated_right]
  · constructor
    · intro hs hm
      rcases hs with hs | hs <;>
        simp [medicalPrevention, hs, hm, FactStatus.not,
          or_established_left, or_established_right, FactStatus.established_and]
    · intro hi hc
      simp [medicalPrevention, hi, hc, FactStatus.or, and_negated_left]

-- 对照双语映射的条款顺序，防止规则结果未变而法源定位错移。
example :
    [art528, art533p2, art534p1, art534p2, art534p3, art535p3, art536p2,
     art537p2, art538, art543, art544p1, art544p3, art544p4].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(528, "1"), (533, "2"), (534, "1"), (534, "2"), (534, "3"),
     (535, "3"), (536, "2"), (537, "2"), (538, "1"), (543, "1"),
     (544, "1"), (544, "3"), (544, "4")] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.HazardousWaste
