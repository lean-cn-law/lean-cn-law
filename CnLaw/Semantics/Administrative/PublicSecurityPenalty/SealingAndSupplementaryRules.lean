import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations
import CnLaw.Semantics.Administrative.HainanFtp.DutyFreeDiscredit
import CnLaw.Semantics.Criminal.Sentencing.OccupationalBan

/-!
# 《中华人民共和国治安管理处罚法》（2025年修订）第134–136、138、142–144条与记录封存跨法冲突

主法源：《中华人民共和国治安管理处罚法》（2025年6月27日第十四届全国人大常委会第十六次会议修订，
主席令第四十九号，2026年1月1日施行，`cn_04_046`，版本键 `"2026-01-01"`，统一引用 `securityFamily .v2025`）。
官方原文来源：`http://www.npc.gov.cn/npc/c2/c30834/202506/t20250627_446254.html`。

避撞声明：不触碰在审 PR #4166（第1–26条）、#4167（第28–46条）、#4169（第61–89条）及仓库既有5个模块
（`DecisionProcedure`、`FineCollectionDetentionSuspension`、`PersonalPropertyRights`、
`ProcedureInspectionSeizure`、`ProcedureInvestigationRecusal`），仅覆盖第134–136、138、142–144条空白区间。

阅读与核验导航：
1. **第136条（核心：治安违法记录封存与两类法定查询例外）**：
   原则上禁止向任何单位和个人提供或者公开；仅限（1）有关国家机关为办案需要，或（2）有关单位根据国家规定进行查询，
   且依法进行查询的单位须负法定保密义务。
2. **跨法硬规范冲突证明（核心发现）**：
   桥接 `HainanFtp.DutyFreeDiscredit`（第3/5条因“行政处罚”在信用中国（海南）等网站公示三年，`PeriodSpec.years 3`）
   与 `Criminal.Sentencing.OccupationalBan`（刑法第37条之一从业禁止仅适用于“被判处刑罚的”犯罪行为）。
   严格证明：当仅受治安管理处罚的行为人被地方失信惩戒条款纳入公开公示且缺乏上位“国家规定”明文查询授权时，
   与全国人大常委会新《治安管理处罚法》第136条存在直接规范冲突。
3. **第134、135、138、142–144条（执法监督与附则）**：
   覆盖公职人员通报监察机关、罚缴分离上缴国库、办案个人信息严禁他用或出售、海警机构海上治安职权、
   及 `2026-01-01` 施行边界。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.SealingAndSupplementaryRules

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.CrossReferenceRenumber
open CnLaw.Semantics.Administrative.HainanFtp.DutyFreeDiscredit
open CnLaw.Semantics.Criminal.Sentencing.OccupationalBan

/-! ## 一、第136条：治安违法记录封存与法定例外查询 -/

/-- 第136条治安违法记录对外提供、公开或查询输入。 -/
@[legal_model] structure Art136AccessInput where
  isPublicSecurityViolationRecord : FactStatus
  isPublicDisclosure : FactStatus
  stateOrganForCaseHandling : FactStatus
  unitAuthorizedByNationalRule : FactStatus
  querierMaintainsConfidentiality : FactStatus
  deriving DecidableEq, Repr

/-- 第136条：判定对治安违法记录的提供/公开是否获准，以及查询单位是否履行保密义务。 -/
@[legal_model] def art136RecordSealing :
    LegalModel (Art136AccessInput → FactStatus × FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 136 "1"
       "违反治安管理的记录应当予以封存，不得向任何单位和个人提供或者公开，但有关国家机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的违法记录的情况予以保密。"
     methods := [.literal]
     conclusion := "凡属治安违法记录，一律禁止对外公开；向单位或个人提供须属于“有关国家机关为办案需要”或“有关单位根据国家规定进行查询”两类例外之一，且依法查询的单位负保密义务。"
     scopeNote := "仅核第136条封存与查询门控，不替代上位“国家规定”的具体识别。"
     externalFacts := ["记录是否属违反治安管理记录", "是否属对外公开", "是否系国家机关办案需要或单位依国家规定查询", "查询后是否保密"] },
   fun x =>
     let validException := x.stateOrganForCaseHandling.or x.unitAuthorizedByNationalRule
     let accessPermitted := x.isPublicSecurityViolationRecord.and
       (x.isPublicDisclosure.not.and validException)
     let confidentialityCompliant := accessPermitted.and x.querierMaintainsConfidentiality
     (accessPermitted, confidentialityCompliant)⟩

theorem art136_sealing_and_exceptions_iff (x : Art136AccessInput) :
    ((art136RecordSealing.expected x).1 = .established ↔
      x.isPublicSecurityViolationRecord = .established ∧
      x.isPublicDisclosure = .negated ∧
      (x.stateOrganForCaseHandling = .established ∨
       x.unitAuthorizedByNationalRule = .established)) ∧
    ((art136RecordSealing.expected x).1 = .negated ↔
      x.isPublicSecurityViolationRecord = .negated ∨
      x.isPublicDisclosure = .established ∨
      (x.stateOrganForCaseHandling = .negated ∧
       x.unitAuthorizedByNationalRule = .negated)) ∧
    ((art136RecordSealing.expected x).2 = .established ↔
      (art136RecordSealing.expected x).1 = .established ∧
      x.querierMaintainsConfidentiality = .established) ∧
    ((art136RecordSealing.expected x).2 = .negated ↔
      (art136RecordSealing.expected x).1 = .negated ∨
      x.querierMaintainsConfidentiality = .negated) := by
  simp only [art136RecordSealing, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, and_assoc, or_assoc]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## 二、跨法硬规范冲突定理：第136条封存 × 免税购物失信三年公示 × 刑法第37条之一从业禁止 -/

/-- 第136条与地方失信公开公示条款规范冲突判定。 -/
@[legal_model] def art136VsLocalDiscreditPublicityConflict :
    LegalModel (Art3Input → Bool → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 136 "1"
       "违反治安管理的记录应当予以封存，不得向任何单位和个人提供或者公开，但有关国家机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的违法记录的情况予以保密。"
     supporting := [
       ⟨⟨⟨.pending "hainan_ftp_duty_free_discredit_2022"
            "海南自由贸易港免税购物失信惩戒若干规定",
          "2022-01-01", .ordinary 5, "2"⟩,
         "县级以上人民政府发展改革、市场监督管理部门应当在信用中国（海南）、国家企业信用信息公示系统（海南）等网站上公示严重失信主体名单，公示期三年。"⟩,
        .companionNorm,
        "《海南自由贸易港免税购物失信惩戒若干规定》第5条第2款规定公示期三年。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅受治安管理处罚（无刑事犯罪）而被纳入地方失信名单公开公示的，与新《治安管理处罚法》第136条“不得公开”形成硬规范冲突（`.established`）；若涉刑事犯罪或非治安管理处罚，则不触发第136条冲突（`.negated`）。"
     scopeNote := "桥接 `HainanFtp.DutyFreeDiscredit.art3Listed` 与 `publicityPeriod`（三年）；同时区分刑法第37条之一从业禁止（仅以被判处刑罚的犯罪为前提，不触及治安违法记录封存）。" },
   fun x isPublicSecurityPenaltyOnly =>
     if art3Listed x && !x.criminalPunishmentOrExemption && isPublicSecurityPenaltyOnly then
       .established
     else
       .negated⟩

theorem art136_conflicts_with_public_security_discredit_publicity :
    art136VsLocalDiscreditPublicityConflict.expected
      ⟨.naturalPerson, false, 2, false, false⟩ true = .established ∧
    publicityPeriod = .years 3 ∧
    withinPublicityPeriod ⟨2026, 1, 1⟩ ⟨2026, 6, 1⟩ = true ∧
    art136VsLocalDiscreditPublicityConflict.expected
      ⟨.naturalPerson, true, 0, false, false⟩ true = .negated ∧
    occupationalBanStartModel.expected .prisonTermServed 100 = some 100 ∧
    art136VsLocalDiscreditPublicityConflict.expected
      ⟨.naturalPerson, false, 2, false, false⟩ false = .negated := by
  decide

/-! ## 三、第134、135、138、142、144条：监督、海警职权与施行边界 -/

/-- 第134条：被处罚人是公职人员且依法需要给予政务处分的，应当及时通报监察机关等有关单位。 -/
@[legal_model] def art134PublicOfficialNotice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 134 "1"
       "公安机关作出治安管理处罚决定，发现被处罚人是公职人员，依照《中华人民共和国公职人员政务处分法》的规定需要给予政务处分的，应当依照有关规定及时通报监察机关等有关单位。"
     methods := [.literal]
     conclusion := "被处罚人系公职人员且依政务处分法需要给予政务处分时，触发通报监察机关等有关单位义务。"
     scopeNote := "仅核两项合取条件，通报期限与方式另依有关规定。" },
   fun isPublicOfficial requiresGovSanction => isPublicOfficial.and requiresGovSanction⟩

theorem art134_official_notice_iff (a b : FactStatus) :
    (art134PublicOfficialNotice.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (art134PublicOfficialNotice.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  simp [art134PublicOfficialNotice, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第135条：罚款决定与收缴分离、全额上缴国库、禁止返还与禁止挂钩经费保障。 -/
@[legal_model] def art135FineSeparationCompliant :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 135 "1"
       "公安机关依法实施罚款处罚，应当依照有关法律、行政法规的规定，实行罚款决定与罚款收缴分离；收缴的罚款应当全部上缴国库，不得返还、变相返还，不得与经费保障挂钩。"
     methods := [.literal]
     conclusion := "四项要件齐备方符合罚缴分离与收支两条线要求，任一项违背即不合规。"
     scopeNote := "不含法定当场收缴例外程序。" },
   fun separated remittedInFull noRebate noBudgetLink =>
     separated.and (remittedInFull.and (noRebate.and noBudgetLink))⟩

theorem art135_fine_separation_iff (a b c d : FactStatus) :
    (art135FineSeparationCompliant.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧
    (art135FineSeparationCompliant.expected a b c d = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) := by
  simp [art135FineSeparationCompliant, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第138条：办案中获得的个人信息与样本不得用于无关用途，不得出售、提供给其他单位或个人。 -/
@[legal_model] def art138PersonalInfoUseAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 138 "1"
       "公安机关及其人民警察不得将在办理治安案件过程中获得的个人信息，依法提取、采集的相关信息、样本用于与治安管理、查处犯罪无关的用途，不得出售、提供给其他单位或者个人。"
     methods := [.literal]
     conclusion := "仅当用于治安管理或查处犯罪目的且不存在出售或对外提供情形时方属合法使用。"
     scopeNote := "违反本条的处分与刑事责任衔接第139条第12项。" },
   fun relatedToSecurityOrCrime soldOrProvidedExternally =>
     relatedToSecurityOrCrime.and soldOrProvidedExternally.not⟩

theorem art138_personal_info_iff (a b : FactStatus) :
    (art138PersonalInfoUseAllowed.expected a b = .established ↔ a = .established ∧ b = .negated) ∧
    (art138PersonalInfoUseAllowed.expected a b = .negated ↔ a = .negated ∨ b = .established) := by
  simp [art138PersonalInfoUseAllowed, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

/-- 第142条：海警机构履行海上治安管理职责，除法律另有规定外行使本法规定的公安机关职权。 -/
@[legal_model] def art142CoastGuardAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily securityFamily .v2025 142 "1"
       "海警机构履行海上治安管理职责，行使本法规定的公安机关的职权，但是法律另有规定的除外。"
     methods := [.literal]
     conclusion := "履行海上治安管理职责且无法律另有规定时，海警机构享有本法规定的公安机关职权。"
     scopeNote := "直接适用于海南自贸港海上治安与涉海旅游执法衔接。" },
   fun maritimeDuty lawProvidesOtherwise =>
     maritimeDuty.and lawProvidesOtherwise.not⟩

theorem art142_coast_guard_iff (a b : FactStatus) :
    (art142CoastGuardAuthority.expected a b = .established ↔ a = .established ∧ b = .negated) ∧
    (art142CoastGuardAuthority.expected a b = .negated ↔ a = .negated ∨ b = .established) := by
  simp [art142CoastGuardAuthority, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff]

/-- 第144条：本法自2026年1月1日起施行（公历 YYYYMMDD 精确比较）。 -/
@[legal_model] def art144InForce2025Revision : LegalModel (Nat → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 144 "1"
       "本法自2026年1月1日起施行。"
     methods := [.literal]
     conclusion := "以公历整数 YYYYMMDD（`20260101`）为界判定2025年修订版是否已施行。"
     scopeNote := "严格按历法日期比较，无固定天数近似。" },
   fun yyyymmdd => decide (20260101 ≤ yyyymmdd)⟩

theorem art144_in_force_iff :
    art144InForce2025Revision.expected 20251231 = false ∧
    art144InForce2025Revision.expected 20260100 = false ∧
    art144InForce2025Revision.expected 20260101 = true := by
  decide

theorem anchor_locations :
    art134PublicOfficialNotice.provision.article = .ordinary 134 ∧
    art135FineSeparationCompliant.provision.article = .ordinary 135 ∧
    art136RecordSealing.provision.article = .ordinary 136 ∧
    art136VsLocalDiscreditPublicityConflict.provision.article = .ordinary 136 ∧
    (art136VsLocalDiscreditPublicityConflict.supporting.map (fun s => s.provision.article)) =
      [.ordinary 5] ∧
    art138PersonalInfoUseAllowed.provision.article = .ordinary 138 ∧
    art142CoastGuardAuthority.provision.article = .ordinary 142 ∧
    art144InForce2025Revision.provision.article = .ordinary 144 := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.SealingAndSupplementaryRules
