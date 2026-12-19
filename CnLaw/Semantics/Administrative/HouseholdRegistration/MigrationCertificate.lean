import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国户口登记条例》迁移证件与迁入登记

全国骨架现行文本（`cn_04_001`，1958-01-09 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `e422be1afdcd` 所涉第 13 条迁移证遗失后的申报路径，
并建模紧邻的第 10 条迁出登记、第 11 条应征入伍迁出及第 13 条迁入申报：
- 第 10 条：迁出前申报迁出登记、领取迁移证件、注销户口；农村迁往城市须持
  录用、录取或准予迁入证明；迁往边防地区须经县、市、市辖区公安机关批准。
- 第 11 条：被征集服现役的公民凭入伍通知书申报迁出登记、注销户口，不发迁移证件。
- 第 13 条第 1 款：到达迁入地后，城市三日内、农村十日内，由本人或户主持
  迁移证件申报迁入登记并缴销迁移证件。
- 第 13 条第 2 款：没有迁移证件的公民仅列举复员转业退伍军人、回国华侨留学生、
  被释放人员三类可凭其他证件申报迁入登记；条文本身未明定普通迁移人证书遗失、
  毁损后的补办或替代申报路径。
- 公安部公通字〔2021〕12号第 47 条另明列遗失或过期可向签发公安机关申请补领、
  换领迁移证件，并凭所得迁移证件申请登记；该补领路径与无迁移证件的替代申报
  不同，毁损情形另核。本模块区分原证是否曾获发、遗失、毁损或过期、申请补领、
  已获有效迁移证及仅持其他替代材料，从状态导出当前持证，并区分直接持原证与
  经补领取得新证两条申报路径。

共用口径：日期用自然数日序号，到达日与申报日按闭区间比较；无日期事实保留未定。
“三日内/十日内”按到达日至申报日的日序号差处理，具体期间起算与顺延规则另核。
候选解释均为待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.HouseholdRegistration
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_true_of (p : Prop) [Decidable p] (h : p) : decide p = true := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_false_of (p : Prop) [Decidable p] (h : ¬ p) : decide p = false := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 10 条：迁出登记、证明与边防批准 -/

@[legal_source] def art10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "1"⟩
  quotation := "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。"

@[legal_source] def art10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "2"⟩
  quotation := "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。"

@[legal_source] def art10p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 10, "3"⟩
  quotation := "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。"

@[legal_model] structure MoveOutFacts where
  /-- 迁出前已向户口登记机关申报迁出登记。 -/
  declaredMoveOut : FactStatus
  /-- 已领取迁移证件。 -/
  obtainedCertificate : FactStatus
  /-- 已注销户口。 -/
  cancelledHousehold : FactStatus
  /-- 属于由农村迁往城市。 -/
  ruralToUrban : FactStatus
  /-- 劳动部门录用证明、学校录取证明、准予迁入证明分别取证。 -/
  employmentProof : FactStatus
  schoolProof : FactStatus
  cityEntryApproval : FactStatus
  /-- 属于迁往边防地区。 -/
  borderArea : FactStatus
  /-- 经常住地县、市、市辖区公安机关批准。 -/
  borderApproval : FactStatus

@[legal_model] def ruralToUrbanProof (f : MoveOutFacts) : FactStatus :=
  f.employmentProof.or (f.schoolProof.or f.cityEntryApproval)

@[legal_model] def ruralToUrbanRequirement (f : MoveOutFacts) : FactStatus :=
  f.ruralToUrban.not.or (ruralToUrbanProof f)

@[legal_model] def borderRequirement (f : MoveOutFacts) : FactStatus :=
  f.borderArea.not.or f.borderApproval

@[legal_model] def moveOutChain (f : MoveOutFacts) : FactStatus :=
  FactStatus.all [f.declaredMoveOut, f.obtainedCertificate, f.cancelledHousehold,
    ruralToUrbanRequirement f, borderRequirement f]

@[legal_model] def moveOutModel : LegalModel (MoveOutFacts → FactStatus) :=
  ⟨{ source := art10p1
     methods := [.literal, .systematic]
     supporting := [⟨art10p2, .relatedProvision, "农村迁往城市的证明要求。"⟩,
       ⟨art10p3, .relatedProvision, "迁往边防地区的批准要求。"⟩]
     conclusion := "迁出登记、领取迁移证件、注销户口是基础要求；农村迁城与迁往边防另加证明或批准条件。"
     scopeNote := "仅核对第 10 条迁出条件，不判断机关受理及迁入地登记。"
     externalFacts := ["迁出申报、领取证件、注销户口、迁移方向、所持证明及边防批准。"] },
   moveOutChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem moveOutChain_iff (f : MoveOutFacts) :
    moveOutChain f = .established ↔
      f.declaredMoveOut = .established ∧ f.obtainedCertificate = .established ∧
      f.cancelledHousehold = .established ∧
      ruralToUrbanRequirement f = .established ∧
      borderRequirement f = .established := by
  unfold moveOutChain
  simp [FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem ruralToUrbanRequirement_iff (f : MoveOutFacts) :
    ruralToUrbanRequirement f = .established ↔
      f.ruralToUrban = .negated ∨ f.employmentProof = .established ∨
        f.schoolProof = .established ∨ f.cityEntryApproval = .established := by
  unfold ruralToUrbanRequirement ruralToUrbanProof
  simp only [or_est_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem borderRequirement_iff (f : MoveOutFacts) :
    borderRequirement f = .established ↔
      f.borderArea = .negated ∨ f.borderApproval = .established := by
  unfold borderRequirement
  rw [or_est_iff, not_est_iff]

/-! ## 第 11 条：应征入伍迁出与不发迁移证件 -/

@[legal_source] def art11 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 11, "1"⟩
  quotation := "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。"

@[legal_model] def militaryMoveOut (conscripted notice declare cancel : FactStatus) : FactStatus :=
  FactStatus.all [conscripted, notice, declare, cancel]

@[legal_model] def militaryMoveOutModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11
     methods := [.literal]
     conclusion := "应征入伍公民凭入伍通知书申报迁出登记并注销户口，本条规定不发迁移证件。"
     scopeNote := "仅核对第 11 条迁出条件，不判断军人户口登记的其他特别规定。"
     externalFacts := ["被征集服现役、持有入伍通知书、申报迁出登记及注销户口。"] },
   militaryMoveOut⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem militaryMoveOut_iff (c n d k : FactStatus) :
    militaryMoveOut c n d k = .established ↔
      c = .established ∧ n = .established ∧ d = .established ∧ k = .established := by
  unfold militaryMoveOut
  simp [FactStatus.all_eq_established_iff]

/-! ## 第 13 条第 1 款：迁入时限、证件与缴销 -/

@[legal_source] def art13p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "1"⟩
  quotation := "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。"

/-- 城市三日、农村十日；ruralArea 为真表示农村。缺到达日或申报日保留未定。 -/
@[legal_model] def migrationWindow (ruralArea : Bool)
    (arrival declare : Option Nat) : FactStatus :=
  match arrival, declare with
  | some a, some d =>
      .ofBool (decide (a ≤ d ∧ d ≤ a + (if ruralArea then 10 else 3)))
  | _, _ => .undetermined

@[legal_model] def migrationTimingModel :
    LegalModel (Bool → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal]
     conclusion := "城市在到达后三日内、农村在到达后十日内申报迁入；到达日与申报日均按自然日序号刻画。"
     scopeNote := "仅核对申报期限端点，不判断期间起算、顺延及本人或户主身份。"
     assumptions := ["到达日与申报日为自然数日序号，起止端点均计入。"]
     externalFacts := ["城市或农村类别、实际到达日与申报日。"] },
   migrationWindow⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_iff (rural : Bool) (a d : Nat) :
    migrationWindow rural (some a) (some d) = .established ↔
      a ≤ d ∧ d ≤ a + (if rural then 10 else 3) := by
  simp only [migrationWindow]
  by_cases h : a ≤ d ∧ d ≤ a + (if rural then 10 else 3)
  · rw [decide_true_of _ h]
    simp [FactStatus.ofBool, h]
  · rw [decide_false_of _ h]
    simp [FactStatus.ofBool, h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_boundary :
    migrationWindow false (some 50) (some 53) = .established ∧
    migrationWindow false (some 50) (some 54) = .negated ∧
    migrationWindow true (some 50) (some 60) = .established ∧
    migrationWindow true (some 50) (some 61) = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem migrationWindow_unknown (rural : Bool) (a : Option Nat) (d : Nat) :
    migrationWindow rural a none = .undetermined ∧
    migrationWindow rural none (some d) = .undetermined := by
  cases a <;> simp [migrationWindow]

/-! ## 第 13 条第 2 款：无迁移证件的三类凭证与遗失路径 -/

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2"⟩
  quotation := "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记："

@[legal_source] def art13p2_1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.1"⟩
  quotation := "（一）复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；"

@[legal_source] def art13p2_2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.2"⟩
  quotation := "（二）从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；"

@[legal_source] def art13p2_3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_001", "1958-01-09", ArticleId.ordinary 13, "2.3"⟩
  quotation := "（三）被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。"

@[legal_model] structure MoveInFacts where
  /-- 原迁移证件曾依第 10 条依法获发。 -/
  originalCertificateIssued : FactStatus
  /-- 原迁移证件已遗失（记载原证遗失事实，不直接等同于当前无有效迁移证）。 -/
  originalCertificateLost : FactStatus
  /-- 原迁移证件已毁损或超过有效期限（非遗失失效）。 -/
  originalCertificateDamagedOrExpired : FactStatus
  /-- 已向签发公安机关申请补领或换领迁移证件。 -/
  reissueApplied : FactStatus
  /-- 已取得补发或换发的有效迁移证件。 -/
  reissuedCertificateObtained : FactStatus
  /-- 仅持有其他替代材料（并非有效迁移证件）。 -/
  substituteMaterialsOnly : FactStatus
  /-- 已按第 13 条第 1 款缴销迁移证件。 -/
  surrenderedCertificate : FactStatus
  /-- 第 13 条第 2 款第一类：复员、转业或退伍军人及兵役机关证件。 -/
  demobilizedOrRetired : FactStatus
  militaryCertificate : FactStatus
  /-- 第 13 条第 2 款第二类：回国华侨或留学生及护照/入境证件。 -/
  returningOverseasOrStudent : FactStatus
  entryDocument : FactStatus
  /-- 第 13 条第 2 款第三类：被法院、检察院或公安机关释放及释放证件。 -/
  releasedByAuthority : FactStatus
  releaseDocument : FactStatus
  /-- 本条例之外存在可适用的迁移证补领或换领规则（如公通字〔2021〕12号第47条）。 -/
  reissueRuleApplicable : FactStatus

@[legal_model] def listedDocumentBasis (f : MoveInFacts) : FactStatus :=
  (f.demobilizedOrRetired.and f.militaryCertificate).or
    ((f.returningOverseasOrStudent.and f.entryDocument).or
      (f.releasedByAuthority.and f.releaseDocument))

/-- 由状态导出的原迁移证件当前有效：原证曾依法获发、未遗失且未毁损或过期。
从未获发原证（如第 11 条应征入伍不发迁移证件）或原证毁损、过期的，均不成立。 -/
@[legal_model] def originalCertificateValid (f : MoveInFacts) : FactStatus :=
  f.originalCertificateIssued.and
    (f.originalCertificateLost.not.and f.originalCertificateDamagedOrExpired.not)

/-- 由状态导出的当前持有效迁移证件：原证直接有效，或已取得补发、换发的有效
迁移证件；仅持其他替代材料不构成持证。 -/
@[legal_model] def currentMigrationCertificate (f : MoveInFacts) : FactStatus :=
  (originalCertificateValid f).or f.reissuedCertificateObtained

/-- 仅依本条例第 13 条文义可申报迁入的凭证基础：直接持有有效原迁移证件，或
属于第 2 款列举三类人员并持对应证件。依外部规则补领、换领取得新证的申报
路径单列于 `documentRouteViaReissue`。 -/
@[legal_model] def documentRouteLiteral (f : MoveInFacts) : FactStatus :=
  (originalCertificateValid f).or (listedDocumentBasis f)

/-- 外部补领、换领路径：存在外部规则、已申请并取得有效迁移证件后申报。
该路径所得仍是有效迁移证件，与仅持其他替代材料的无证申报不同。 -/
@[legal_model] def documentRouteViaReissue (f : MoveInFacts) : FactStatus :=
  (documentRouteLiteral f).or
    (f.reissueRuleApplicable.and (f.reissueApplied.and f.reissuedCertificateObtained))

/-- 候选替代申报读法：普通迁移人遗失迁移证后仅持其他替代材料，未取得有效
迁移证件时亦可申报迁入。此读法超出第 13 条文义，亦不同于公通字〔2021〕12号
第 47 条凭补领所得迁移证件申报的路径，仅作未核验候选。 -/
@[legal_model] def documentRouteWithSubstitute (f : MoveInFacts) : FactStatus :=
  (documentRouteLiteral f).or
    (f.originalCertificateLost.and f.substituteMaterialsOnly)

/-- 第 13 条第 1 款持迁移证件者缴销证件的义务链；无有效迁移证件者不由此款要求缴销。 -/
@[legal_model] def surrenderChain (f : MoveInFacts) : FactStatus :=
  (currentMigrationCertificate f).not.or f.surrenderedCertificate

@[legal_model] def moveInDocumentModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p2
     methods := [.literal, .systematic]
     supporting := [⟨art13p1, .relatedProvision, "第 13 条第 1 款要求持迁移证件申报并缴销。"⟩,
       ⟨art13p2_1, .relatedProvision, "第一类无迁移证件人员的凭证。"⟩,
       ⟨art13p2_2, .relatedProvision, "第二类无迁移证件人员的凭证。"⟩,
       ⟨art13p2_3, .relatedProvision, "第三类无迁移证件人员的凭证。"⟩]
     conclusion := "直接持有效原迁移证件者，或没有迁移证件但属于第 13 条第 2 款列举三类人员并持对应证件者，可依本条例文义申报迁入；仅持其他替代材料不当然构成凭证基础；依外部规则补领、换领所得新证的申报路径另行核对。"
     scopeNote := "仅核对条例明文列举的凭证基础，不判断补领、换领程序、遗失或毁损证件补办、行政机关裁量或替代申报是否可行。"
     externalFacts := ["原证是否曾获发、是否遗失、毁损或过期、是否取得补发或换发迁移证件、三类特定身份及对应证件、是否仅持其他替代材料。"] },
   documentRouteLiteral⟩

@[legal_model] def reissueRouteModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p2
     methods := [.literal, .systematic]
     supporting := [⟨art13p1, .relatedProvision, "第 13 条第 1 款要求持迁移证件申报迁入并缴销。"⟩]
     conclusion := "依公通字〔2021〕12号第47条，遗失或过期可向签发公安机关申请补领、换领并凭所得迁移证件申请登记；所得为新有效迁移证件，补领申报路径据此单列，持证者仍应缴销。"
     scopeNote := "仅核对条例明文与补领取得新证后的路径衔接，不判断毁损、异地受理或原机关无法联系情形。"
     externalFacts := ["原证遗失或过期、是否申请补领及是否取得补发或换发有效迁移证件。"] },
   documentRouteViaReissue⟩

@[legal_model] def substituteReadingModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p2
     methods := [.systematic, .purposive]
     supporting := [⟨art13p1, .relatedProvision, "迁移证件申报与缴销的一般要求。"⟩]
     conclusion := "假设普通迁移人遗失迁移证后仅持其他替代材料亦可申报迁入；此读法既无本条例明文，也不同于公通字〔2021〕12号第47条补领后凭所得迁移证件申报的路径。"
     scopeNote := "仅为待复核候选解释，不进入现行规则集，不认定立法瑕疵或解释空白；毁损情形另核。"
     externalFacts := ["原证是否遗失、是否仅持其他替代材料及是否已取得有效迁移证件。"] },
   documentRouteWithSubstitute⟩

@[legal_model] def surrenderModel : LegalModel (MoveInFacts → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal]
     conclusion := "持有效迁移证件（含补领、换领所得有效迁移证件）申报迁入的，应缴销迁移证件；无有效迁移证件的按第 2 款申报，不产生缴销问题。"
     scopeNote := "仅核对缴销义务触发，不判断缴销程序细节或遗失后补领程序。"
     externalFacts := ["原证是否曾获发且有效、是否遗失、毁损或过期、是否已获补发、换发迁移证件，以及是否已缴销。"] },
   surrenderChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。
当前持证须原证曾获发且未遗失、未毁损或过期，或已取得补发、换发有效迁移证件；
从未获发原证或原证毁损、过期且未补领的，不成立。 -/
theorem currentMigrationCertificate_iff (f : MoveInFacts) :
    currentMigrationCertificate f = .established ↔
      (f.originalCertificateIssued = .established ∧
        f.originalCertificateLost = .negated ∧
        f.originalCertificateDamagedOrExpired = .negated) ∨
      f.reissuedCertificateObtained = .established := by
  unfold currentMigrationCertificate originalCertificateValid
  simp only [or_est_iff, FactStatus.and_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
条例文义路径仅覆盖直接持有有效原迁移证件，或第 2 款列举三类人员并持对应
证件；经补领、换领取得新证的申报不在本条文字面路径内。 -/
theorem documentRouteLiteral_iff (f : MoveInFacts) :
    documentRouteLiteral f = .established ↔
      (f.originalCertificateIssued = .established ∧
        f.originalCertificateLost = .negated ∧
        f.originalCertificateDamagedOrExpired = .negated) ∨
      (f.demobilizedOrRetired = .established ∧ f.militaryCertificate = .established) ∨
      (f.returningOverseasOrStudent = .established ∧ f.entryDocument = .established) ∨
      (f.releasedByAuthority = .established ∧ f.releaseDocument = .established) := by
  unfold documentRouteLiteral listedDocumentBasis originalCertificateValid
  simp only [or_est_iff, FactStatus.and_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem documentRouteViaReissue_iff (f : MoveInFacts) :
    documentRouteViaReissue f = .established ↔
      documentRouteLiteral f = .established ∨
      (f.reissueRuleApplicable = .established ∧ f.reissueApplied = .established ∧
        f.reissuedCertificateObtained = .established) := by
  unfold documentRouteViaReissue
  simp only [or_est_iff, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem documentRouteWithSubstitute_iff (f : MoveInFacts) :
    documentRouteWithSubstitute f = .established ↔
      documentRouteLiteral f = .established ∨
      (f.originalCertificateLost = .established ∧
        f.substituteMaterialsOnly = .established) := by
  unfold documentRouteWithSubstitute
  simp only [or_est_iff, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem surrenderChain_iff (f : MoveInFacts) :
    surrenderChain f = .established ↔
      currentMigrationCertificate f = .negated ∨ f.surrenderedCertificate = .established := by
  unfold surrenderChain
  rw [or_est_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem missingDocument_blocks_literal (f : MoveInFacts)
    (hcert : currentMigrationCertificate f = .negated)
    (hlisted : listedDocumentBasis f = .negated) :
    documentRouteLiteral f = .negated := by
  have horig : originalCertificateValid f = .negated := by
    have h := hcert
    unfold currentMigrationCertificate at h
    exact ((FactStatus.or_eq_negated_iff _ _).mp h).1
  unfold documentRouteLiteral
  rw [horig, hlisted]
  rfl

/-! 遗失原证、补领前后与仅持替代材料的合成样本。 -/

/-- 原证遗失、未申请补领、未获有效迁移证，仅持其他替代材料且不属于三类人员。 -/
@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def lostCertificateWitness : MoveInFacts :=
  { originalCertificateIssued := .established, originalCertificateLost := .established,
    originalCertificateDamagedOrExpired := .negated,
    reissueApplied := .negated, reissuedCertificateObtained := .negated,
    substituteMaterialsOnly := .established, surrenderedCertificate := .negated,
    demobilizedOrRetired := .negated, militaryCertificate := .negated,
    returningOverseasOrStudent := .negated, entryDocument := .negated,
    releasedByAuthority := .negated, releaseDocument := .negated,
    reissueRuleApplicable := .established }

/-- 原证遗失后已申请补领并取得有效迁移证件，尚未缴销。 -/
@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def reissuedCertificateWitness : MoveInFacts :=
  { originalCertificateIssued := .established, originalCertificateLost := .established,
    originalCertificateDamagedOrExpired := .negated,
    reissueApplied := .established, reissuedCertificateObtained := .established,
    substituteMaterialsOnly := .negated, surrenderedCertificate := .negated,
    demobilizedOrRetired := .negated, militaryCertificate := .negated,
    returningOverseasOrStudent := .negated, entryDocument := .negated,
    releasedByAuthority := .negated, releaseDocument := .negated,
    reissueRuleApplicable := .established }

/-- 从未获发迁移证件（如第 11 条应征入伍不发迁移证件），且不属第 13 条第 2 款
列举三类人员、未持任何所列证件。 -/
@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def neverIssuedWitness : MoveInFacts :=
  { originalCertificateIssued := .negated, originalCertificateLost := .negated,
    originalCertificateDamagedOrExpired := .negated,
    reissueApplied := .negated, reissuedCertificateObtained := .negated,
    substituteMaterialsOnly := .negated, surrenderedCertificate := .negated,
    demobilizedOrRetired := .negated, militaryCertificate := .negated,
    returningOverseasOrStudent := .negated, entryDocument := .negated,
    releasedByAuthority := .negated, releaseDocument := .negated,
    reissueRuleApplicable := .negated }

/-- 原证曾获发但已毁损或过期，未补领、换领，不属列举三类人员。 -/
@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def damagedOrExpiredWitness : MoveInFacts :=
  { originalCertificateIssued := .established, originalCertificateLost := .negated,
    originalCertificateDamagedOrExpired := .established,
    reissueApplied := .negated, reissuedCertificateObtained := .negated,
    substituteMaterialsOnly := .negated, surrenderedCertificate := .negated,
    demobilizedOrRetired := .negated, militaryCertificate := .negated,
    returningOverseasOrStudent := .negated, entryDocument := .negated,
    releasedByAuthority := .negated, releaseDocument := .negated,
    reissueRuleApplicable := .negated }

/-- 原证遗失且未获有效迁移证、仅持其他替代材料时，严格条文与补领路径均无
本条例内申报凭证基础，且当前不持有可缴销的有效迁移证。
防误报；不作为缺陷入库；待法学复核。 -/
theorem literal_text_no_route :
    documentRouteLiteral lostCertificateWitness = .negated ∧
    documentRouteViaReissue lostCertificateWitness = .negated ∧
    currentMigrationCertificate lostCertificateWitness = .negated := by
  decide

/-- 补领取得有效迁移证件后，当前持证与补领路径成立，而条例文义路径不成立，
两条路径不再混同；未缴销时缴销义务成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem reissue_obtained_consistent :
    currentMigrationCertificate reissuedCertificateWitness = .established ∧
    documentRouteLiteral reissuedCertificateWitness = .negated ∧
    documentRouteViaReissue reissuedCertificateWitness = .established ∧
    surrenderChain reissuedCertificateWitness = .negated := by
  decide

/-- 从未获发迁移证件，或原证毁损、过期且未补领、无第 2 款列举证件时，当前
持证与条例文义路径均为否定，且不产生缴销要求。
防误报；不作为缺陷入库；待法学复核。 -/
theorem invalid_original_certificate_no_route :
    currentMigrationCertificate neverIssuedWitness = .negated ∧
    documentRouteLiteral neverIssuedWitness = .negated ∧
    surrenderChain neverIssuedWitness = .established ∧
    currentMigrationCertificate damagedOrExpiredWitness = .negated ∧
    documentRouteLiteral damagedOrExpiredWitness = .negated ∧
    surrenderChain damagedOrExpiredWitness = .established := by
  decide

/-- 严格条文读法与无证替代申报读法在一致输入（原证遗失、未取得补发证件、
仅持其他替代材料）上对普通遗失证件者能否申报迁入给出相反结果。
防误报；不作为缺陷入库；待法学复核。 -/
theorem substitute_readings_disagree :
    DisagreeOn
      (fun f : MoveInFacts =>
        f.originalCertificateLost = .established ∧
        f.reissuedCertificateObtained = .negated ∧
        f.substituteMaterialsOnly = .established ∧
        listedDocumentBasis f = .negated)
      (fun f => documentRouteLiteral f = .established)
      (fun f => documentRouteWithSubstitute f = .established) := by
  refine ⟨lostCertificateWitness, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [lostCertificateWitness, listedDocumentBasis, FactStatus.or, FactStatus.and]
  · simp [documentRouteWithSubstitute, documentRouteLiteral,
      originalCertificateValid, listedDocumentBasis,
      lostCertificateWitness, FactStatus.or, FactStatus.and, FactStatus.not]
  · intro h
    simp [documentRouteLiteral, originalCertificateValid, listedDocumentBasis,
      lostCertificateWitness, FactStatus.or, FactStatus.and, FactStatus.not] at h

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 严格文义候选：适用于当前无有效迁移证件者，以第 13 条明列的三类凭证为
全部申报基础；依补领、换领规则取得新证的路径另行核对。 -/
@[legal_model] def literalCandidate : Interpretation.Candidate MoveInFacts where
  id := "household-13-literal-documents"
  provisionId := "cn_04_001#art13"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国户口登记条例第 13 条"
             effectiveDate := some 19580109
             scopeNote := "仅按条文列举判断迁入申报凭证基础；适用于当前无有效迁移证件者，仅第 2 款列举三类人员可凭对应证件申报。" }
  status := .unverified
  applies := fun f => currentMigrationCertificate f = .negated
  holds := fun f => documentRouteLiteral f = .established

/-- 无证替代申报候选：假设普通迁移人遗失迁移证后仅持替代材料即可申报；
与公通字〔2021〕12号第47条补领后凭所得迁移证件申报不同（待复核）。 -/
@[legal_model] def substituteCandidate : Interpretation.Candidate MoveInFacts where
  id := "household-13-substitute-materials"
  provisionId := "cn_04_001#art13"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "户口登记条例第 13 条遗失迁移证后仅凭其他替代材料申报的假设"
             effectiveDate := some 19580109
             scopeNote := "公通字〔2021〕12号第47条明列遗失或过期可向签发公安机关申请补领、换领，并凭所得迁移证件申请登记；无证替代申报与补领不同，毁损情形另核；条文本身并无明文。" }
  status := .unverified
  applies := fun f => f.originalCertificateLost = .established
  holds := fun f => documentRouteWithSubstitute f = .established

@[legal_model] def interpretationCandidates (_ : Unit) : List (Interpretation.Candidate MoveInFacts) :=
  [literalCandidate, substituteCandidate]

@[legal_model] def interpretationCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate MoveInFacts)) :=
  ⟨{ source := art13p2
     methods := [.literal, .systematic]
     supporting := [⟨art13p1, .relatedProvision, "第 13 条第 1 款要求持迁移证件申报迁入。"⟩]
     conclusion := "就普通迁移人遗失迁移证后是否可仅凭其他替代材料申报，并列严格文义与无证替代申报两项待复核解释；补领、换领后凭所得迁移证件申报的路径另行核对。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["原证是否遗失、是否已取得补发证件、是否仅持其他替代材料及是否属于三类列举人员。"] },
   interpretationCandidates⟩

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (interpretationCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalCandidate.isCurrent = false ∧ substituteCandidate.isCurrent = false := by
  simp [interpretationCandidatesModel, interpretationCandidates, literalCandidate, substituteCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.HouseholdRegistration
