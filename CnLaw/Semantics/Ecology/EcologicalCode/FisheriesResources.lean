import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国生态环境法典 · 渔业资源养护与捕捞养殖核心规则（第794–801条）

《中华人民共和国生态环境法典》（2026 年通过，2026-08-15 施行；官方来源
2026-08-15 版，条号以全国骨架 `CnLawNational/S/Ecology/S001` 为准）。
本模块只对可判定的义务、禁令及其例外建立三值模型，不处理纯政策宣示或转致条款：

- 第796条第2款：水产种质资源保护区内捕捞须经省级以上渔业渔政主管部门批准。
- 第796条第3款：禁止“非法”占用或者破坏水产种质资源保护区；“非法”为构成要件，
  有合法依据时不构成该款禁止，不是绝对禁止。
- 第797条第3款：禁止向开放水域投放不符合生态要求的水生外来种、杂交种等水生生物；
  “等”为开放列举，“不符合生态要求”留待外部核定。
- 第797条第4款：重要渔业水域工程建设严重影响渔业资源时，建设单位须依法建造过鱼设施
  或者采取其他保护措施，两个履行方式为选择关系。
- 第799条第3款：按捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等作业；
  “无证作业”是否落入本款第二句存在两种合法读法，并列保留并在分歧时保持未定。
- 第799条第4款：禁止捕捞经济苗种或禁捕怀卵亲本，误捕须及时放生，符合法定用途、
  经省级以上批准并在指定区域、时间、限额内捕捞的为例外。
- 第801条第1款：违反禁渔区、禁渔期规定的捕捞与航行、停泊分别判断。
- 第801条第2款：对违反前款规定的船舶，服务提供与渔获物处置各自受限，
  处置禁令另以渔获物系非法捕捞为要件。
- 第801条第3款：破坏性捕捞方法、禁用渔具、最小网目尺寸与幼鱼比例边界分别建模。

第794、795、798、800条中的政策倡导、部门职责、转致《渔业法》的养殖证、养殖尾水标准、
最低水位线协商及水下作业协商等，非本专题可独立判定的禁令/义务，未在此扩张为实体规则；
第798条第1款明文转致《中华人民共和国渔业法》，不替被转致法律作实体判断。
三值事实状态只记录已证成、已否定或未核定；未核定不推定成立，也不推定合法。
引用原文均逐字取自锚点 `lexifina/china-law@8cfb75cfc5` 的生态环境法典条文。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.FisheriesResources
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑引理 -/

@[legal_auxiliary "三值逻辑合取为否定的等价式，与具体法条内容无关"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为成立的等价式，供条件群组证明复用"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定与负状态互换，用于禁令例外判断"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值全称为否定的成员等价式，用于多项法定要件的合取判断"]
private theorem all_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by decide
  | x :: xs => by
      rw [FactStatus.all, and_negated_iff, all_negated_iff xs]
      constructor
      · rintro (h | ⟨y, hy, hy'⟩)
        · exact ⟨x, List.mem_cons.2 (Or.inl rfl), h⟩
        · exact ⟨y, List.mem_cons.2 (Or.inr hy), hy'⟩
      · rintro ⟨y, hy, hy'⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hy'
        · exact Or.inr ⟨y, hy, hy'⟩

/-! ## 第796条：水产种质资源保护区 -/

/-- 第796条第2款：在保护区内捕捞且未取得省级以上渔业渔政主管部门批准。 -/
@[legal_model] def zoneFishing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 796 "2"
        "未经省级以上人民政府渔业渔政主管部门批准，任何单位和个人不得在水产种质资源保护区内从事捕捞活动。"
     methods := [.literal]
     conclusion := "在保护区内从事捕捞活动且未经省级以上渔业渔政主管部门批准的，触及本款禁令；批准、水域和捕捞三项按三值分别保存。"
     scopeNote := "仅判断第796条第2款对捕捞活动的禁止；不判断保护区的划定程序，也不把其他水域的捕捞一并纳入。"
     assumptions := ["“任何单位和个人”统一适用，不因主体类别改变。"]
     externalFacts := ["该水域是否属于水产种质资源保护区、是否实际从事捕捞活动、是否取得省级以上人民政府渔业渔政主管部门批准（低层级批准不构成本款批准）。"] },
   fun inZone fishing approved => (inZone.and fishing).and approved.not⟩

/-- 三项要件同时成立才触及禁令；批准未核定时保持未定。 -/
theorem zoneFishing_iff (z f a : FactStatus) :
    zoneFishing.expected z f a = .established ↔
      z = .established ∧ f = .established ∧ a = .negated := by
  cases z <;> cases f <;> cases a <;> decide

/-- 第796条第3款：非法占用或者破坏保护区；“非法”限定违法性。 -/
@[legal_model] def zoneEncroachment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 796 "3"
        "禁止非法占用或者破坏水产种质资源保护区。"
     methods := [.literal, .systematic]
     conclusion := "占用或者破坏任一行为成立且缺乏合法依据，才触及本款禁令；存在合法依据时即便有占用或破坏事实也不落入“非法”。"
     scopeNote := "仅判断第796条第3款的非法占用或破坏；不判断合法管理、执法或者科研利用行为是否另有依据，也不把“非法”省略为绝对禁止。"
     externalFacts := ["是否实际占用或者破坏保护区，以及是否存在法律、法规、批准决定或者依法实施的管理措施等合法依据。"] },
   fun occupy destroy lawfulBasis =>
     (occupy.or destroy).and lawfulBasis.not⟩

/-- “非法”是独立构成要件：存在合法依据时不构成第796条第3款禁止。 -/
theorem zoneEncroachment_iff (o d b : FactStatus) :
    (zoneEncroachment.expected o d b = .established ↔
      (o = .established ∨ d = .established) ∧ b = .negated) ∧
    (b = .established → zoneEncroachment.expected o d b = .negated) := by
  constructor
  · cases o <;> cases d <;> cases b <;> decide
  · intro hb
    subst hb
    cases o <;> cases d <;> rfl

/-! ## 第797条：水生生物资源养护与工程建设补救 -/

/-- 第797条第3款：向开放水域投放不符合生态要求的水生外来种、杂交种等水生生物。 -/
@[legal_model] def nonconformingRelease :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 797 "3"
        "禁止向开放水域投放不符合生态要求的水生外来种、杂交种等水生生物。"
     methods := [.literal]
     conclusion := "向开放水域投放、对象属于水生外来种或者杂交种或者“等”所指其他水生生物、且不符合生态要求，三项同时成立才触及禁令。"
     scopeNote := "仅判断第797条第3款的投放行为；“等”为开放列举，不由本条推出全部外来种投放一律禁止，也不判断引进审批等被转致规范。"
     externalFacts := ["是否向开放水域投放；投放对象是否属于水生外来种、杂交种或者“等”所指其他水生生物；是否不符合生态要求。"] },
   fun openWater alien hybrid other nonconforming =>
     (openWater.and ((alien.or hybrid).or other)).and nonconforming⟩

/-- 仅确认属于外来种尚不足够，必须同时不符合生态要求。 -/
theorem nonconformingRelease_iff
    (ow alien hybrid other nonconforming : FactStatus) :
    nonconformingRelease.expected ow alien hybrid other nonconforming = .established ↔
      ow = .established ∧
        (alien = .established ∨ hybrid = .established ∨ other = .established) ∧
        nonconforming = .established := by
  cases ow <;> cases alien <;> cases hybrid <;> cases other <;>
    cases nonconforming <;> decide

example :
    nonconformingRelease.expected .established .established .negated .negated .negated =
      .negated := by decide

example :
    nonconformingRelease.expected .established .established .negated .negated .undetermined =
      .undetermined := by decide

/-- 第797条第4款：重要渔业水域工程建设严重影响渔业资源时的补救义务。 -/
@[legal_model] def mitigationBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 797 "4"
        "在重要渔业水域开展建闸、筑坝、航道建设、港口建设等工程建设，对渔业资源有严重影响的，建设单位应当依法建造过鱼设施或者采取其他渔业资源保护措施。"
     methods := [.literal]
     conclusion := "在重要渔业水域的工程建设对渔业资源有严重影响时，建设单位须以依法建造过鱼设施或者采取其他保护措施任一方式履行；两项均未履行的才构成未履行。"
     scopeNote := "仅判断第797条第4款建设单位的保护义务；“等工程建设”不封闭于明列四类工程，严重影响的程度留待外部核定。"
     externalFacts := ["工程是否位于重要渔业水域、是否属于建闸筑坝航道港口等工程建设、是否对渔业资源有严重影响、过鱼设施是否依法建造、其他渔业资源保护措施是否依法采取。"] },
   fun importantWater project severeImpact fishway otherMeasure =>
     (importantWater.and (project.and severeImpact)).and
       (fishway.or otherMeasure).not⟩

/-- 两个履行方式为选择关系：任一履行即不构成未履行；均未履行才成立。 -/
theorem mitigationBreach_iff
    (i p s f o : FactStatus) :
    mitigationBreach.expected i p s f o = .established ↔
      i = .established ∧ p = .established ∧ s = .established ∧
        f = .negated ∧ o = .negated := by
  cases i <;> cases p <;> cases s <;> cases f <;> cases o <;> decide

/-! ## 第799条：捕捞许可证作业与保护对象例外 -/

/-- 第799条第3款明列的作业条件；其他许可记载条件另以辅助角色处理。 -/
@[legal_model, legal_non_action] inductive LicenseTerm where
  | operationType | place | timeLimit | gearQuantity | catchLimit | other
  deriving DecidableEq

attribute [legal_auxiliary "捕捞许可证记载的“等”所涵盖的其他作业条件，原文未逐项列举"] LicenseTerm.other

@[legal_model] def licenseTerms : LegalModel (List LicenseTerm) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 799 "3"
        "国家对捕捞业实行捕捞许可证制度。从事捕捞作业的单位和个人，应当按照捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等进行作业。"
     methods := [.literal]
     conclusion := "本句逐项列出作业类型、场所、时限、渔具数量和捕捞限额五项，“等”保持开放。"
     scopeNote := "仅列本句明列的五项许可条件，其他许可记载条件另核。" },
   [.operationType, .place, .timeLimit, .gearQuantity, .catchLimit]⟩

@[legal_model] def licenseTermsMapping : LegalModel.EnumerationMapping licenseTerms where
  entries := [("作业类型", [.operationType]), ("场所", [.place]), ("时限", [.timeLimit]),
              ("渔具数量", [.gearQuantity]), ("捕捞限额", [.catchLimit])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 五项明列条件及“等”所指其他条件的违反状态；任一违反即触及按证作业要求。 -/
@[legal_model] def licenseTermBreach (breach : LicenseTerm → FactStatus) : FactStatus :=
  (((((breach .operationType).or (breach .place)).or (breach .timeLimit)).or
      (breach .gearQuantity)).or (breach .catchLimit))

/-- 主模型：持证时逐项核对；无证情形依两种读法冲突保留未定。 -/
@[legal_model] def licenseCompliance :
    LegalModel (FactStatus → (LicenseTerm → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 799 "3"
        "国家对捕捞业实行捕捞许可证制度。从事捕捞作业的单位和个人，应当按照捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等进行作业。"
     methods := [.literal, .systematic]
     conclusion := "持有效许可证时，作业类型、场所、时限、渔具数量、捕捞限额及其他许可记载条件任一违反即触及本句义务；无证作业是否落入本句，因两种合法读法分歧保持未定。"
     scopeNote := "仅核第799条第3款第二句按证作业要求；无证捕捞依捕捞许可证制度及被转致法律处理，本模型不代替其定性，也不从无证推算其他违法。"
     assumptions := ["逐项输入为该项许可记载是否已被违反的事实状态；未核定时保持未定。"]
     externalFacts := ["是否持有适用于该次捕捞的有效许可证、各许可记载内容、各项是否被违反、许可记载的其他条件是否被违反。"] },
   fun licensed breach other =>
     match licensed with
     | .established => (licenseTermBreach breach).or other
     | .negated => .undetermined
     | .undetermined => .undetermined⟩

/-- 字面读法：本句以持证为前提，未持证时不依本句认定违反，保持未定。 -/
@[legal_model] def licenseComplianceLiteral :
    LegalModel (FactStatus → (LicenseTerm → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 799 "3"
        "国家对捕捞业实行捕捞许可证制度。从事捕捞作业的单位和个人，应当按照捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等进行作业。"
     methods := [.literal]
     conclusion := "第二句以“捕捞许可证规定”为适用前提，未取得许可证时本句不单独认定违反，保持未定。"
     scopeNote := "并列保留的候选读法之一，未取得独立有权解释确认；无证捕捞的处理另见许可证制度及被转致法律。" },
   fun licensed breach other =>
     match licensed with
     | .established => (licenseTermBreach breach).or other
     | _ => .undetermined⟩

/-- 严格读法：无证作业必然无法按照许可证规定作业，故认定触及本句。 -/
@[legal_model] def licenseComplianceStrict :
    LegalModel (FactStatus → (LicenseTerm → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 799 "3"
        "国家对捕捞业实行捕捞许可证制度。从事捕捞作业的单位和个人，应当按照捕捞许可证规定的作业类型、场所、时限、渔具数量和捕捞限额等进行作业。"
     methods := [.literal, .systematic]
     conclusion := "无证作业无从按照许可证规定作业，因而认定触及第二句；许可证是否存在未核定时仍保持未定。"
     scopeNote := "并列保留的候选读法之一，未取得独立有权解释确认；不与字面读法单独择一。" },
   fun licensed breach other =>
     match licensed with
     | .established => (licenseTermBreach breach).or other
     | .negated => .established
     | .undetermined => .undetermined⟩

/-- 持证时按五项明列条件与开放的其他条件判断是否触及按证作业义务。 -/
theorem licenseCompliance_iff
    (licensed : FactStatus) (breach : LicenseTerm → FactStatus) (other : FactStatus) :
    licenseCompliance.expected licensed breach other = .established ↔
      licensed = .established ∧
        (((((breach .operationType = .established ∨ breach .place = .established) ∨
            breach .timeLimit = .established) ∨ breach .gearQuantity = .established) ∨
          breach .catchLimit = .established) ∨ other = .established) := by
  cases licensed with
  | established =>
      simp only [licenseCompliance, licenseTermBreach, or_established_iff, true_and]
  | negated => simp [licenseCompliance]
  | undetermined => simp [licenseCompliance]

/-- 无证作业时两种读法分歧，主模型保持未定；持证时两读法一致。 -/
theorem licenseReadings_diverge
    (breach : LicenseTerm → FactStatus) (other : FactStatus) :
    licenseCompliance.expected .negated breach other = .undetermined ∧
    licenseComplianceLiteral.expected .negated breach other = .undetermined ∧
    licenseComplianceStrict.expected .negated breach other = .established ∧
    licenseCompliance.expected .established breach other =
      licenseComplianceLiteral.expected .established breach other ∧
    licenseCompliance.expected .established breach other =
      licenseComplianceStrict.expected .established breach other := by
  simp [licenseCompliance, licenseComplianceLiteral, licenseComplianceStrict]

/-- 第799条第4款的两项后果：非法捕捞受保护对象、误捕未及时放生。 -/
@[legal_model] structure ProtectedCatchBreach where
  illegalCatch : FactStatus
  failureToRelease : FactStatus
  deriving DecidableEq

@[legal_model] def protectedCatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus → ProtectedCatchBreach) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 799 "4"
        "禁止捕捞有重要经济价值的水生动物苗种或者禁捕的怀卵亲本；捕捞作业时误捕的，应当及时放生；因科学研究、养殖、捕捞过坝、增殖放流或者其他特殊需要确需捕捞的，应当经省级以上人民政府渔业渔政主管部门批准，在指定的区域和时间内，按照限额捕捞。"
     methods := [.literal, .systematic]
     conclusion := "捕捞经济苗种或者禁捕的怀卵亲本原则上受禁；符合法定特殊需要、经省级以上渔业渔政主管部门批准、在指定区域和时间内并按照限额捕捞的除外。误捕的应及时放生。"
     scopeNote := "仅判断第799条第4款；特殊需要是否成立、是否确需、批准层级、指定区域时间与限额均按外部事实核定。只有部分例外要件成立时，不能认定已获例外；部分要件明确否定时，原则禁止成立。"
     assumptions := ["“误捕”限于本款前段所列保护对象，是否及时依外部事实核定。"]
     externalFacts := ["是否捕捞有重要经济价值的水生动物苗种或者禁捕的怀卵亲本；是否属于科学研究、养殖、捕捞过坝、增殖放流或者其他特殊需要且确需捕捞；是否经省级以上人民政府渔业渔政主管部门批准；是否在指定区域、时间并按限额捕捞；是否误捕及是否及时放生。"] },
   fun fry broodstock need approved inArea inTime quota incidental released =>
     let exceptionScope := FactStatus.all [need, approved, inArea, inTime, quota]
     { illegalCatch := (fry.or broodstock).and exceptionScope.not
       failureToRelease := incidental.and released.not }⟩

/-- 例外为多项要件的合取：任一例外要件被否定即回归原则禁止；仅未核定时保持未定。 -/
theorem protectedCatch_iff
    (fry broodstock need approved inArea inTime quota incidental released : FactStatus) :
    let r := protectedCatch.expected fry broodstock need approved inArea inTime quota
      incidental released
    (r.illegalCatch = .established ↔
      (fry = .established ∨ broodstock = .established) ∧
        (need = .negated ∨ approved = .negated ∨ inArea = .negated ∨
          inTime = .negated ∨ quota = .negated)) ∧
    (r.failureToRelease = .established ↔
      incidental = .established ∧ released = .negated) := by
  dsimp only [protectedCatch]
  constructor
  · rw [FactStatus.and_eq_established_iff, or_established_iff, not_eq_established_iff,
      all_negated_iff]
    constructor
    · rintro ⟨h1, y, hy, hy'⟩
      refine ⟨h1, ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy1
      · exact Or.inl hy'
      rcases List.mem_cons.1 hy1 with rfl | hy2
      · exact Or.inr (Or.inl hy')
      rcases List.mem_cons.1 hy2 with rfl | hy3
      · exact Or.inr (Or.inr (Or.inl hy'))
      rcases List.mem_cons.1 hy3 with rfl | hy4
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy')))
      rcases List.mem_cons.1 hy4 with rfl | hy5
      · exact Or.inr (Or.inr (Or.inr (Or.inr hy')))
      rcases List.not_mem_nil hy5
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with h | h | h | h | h
      · exact ⟨need, List.mem_cons.2 (Or.inl rfl), h⟩
      · exact ⟨approved, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), h⟩
      · exact ⟨inArea, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))), h⟩
      · exact ⟨inTime, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))))), h⟩
      · exact ⟨quota, List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))))))), h⟩
  · rw [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第801条：禁渔区、禁渔期与禁用方法渔具 -/

/-- 第801条第1款的两项禁令分别判断。 -/
@[legal_model] structure ClosureBreach where
  fishing : FactStatus
  vesselNavigation : FactStatus
  deriving DecidableEq

/-- 禁渔区规定与禁渔期规定违反任一即触发；捕捞活动与航行、停泊分别判断。 -/
@[legal_model] def closureOperations :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ClosureBreach) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "1"
        "禁止违反禁渔区、禁渔期的规定从事捕捞活动。禁止渔业船舶违反禁渔区、禁渔期的规定航行、停泊。"
     methods := [.literal]
     conclusion := "禁渔区规定与禁渔期规定并列，违反任一即触发；从事捕捞活动与渔业船舶航行、停泊分属两项独立禁令。"
     scopeNote := "仅判断第801条第1款两项禁令；禁渔区、禁渔期的具体范围、期间、作业类型和法定例外由适用规定外部核定。"
     externalFacts := ["是否从事捕捞活动、渔业船舶是否航行或者停泊、是否违反适用的禁渔区规定、是否违反适用的禁渔期规定。"] },
   fun fishing vessel areaBreach periodBreach =>
     { fishing := fishing.and (areaBreach.or periodBreach)
       vesselNavigation := vessel.and (areaBreach.or periodBreach) }⟩

/-- 两项禁令分别与禁渔区、禁渔期任一违反合取；不要求两区两期同时违反。 -/
theorem closureBreach_iff (fishing vessel area period : FactStatus) :
    let r := closureOperations.expected fishing vessel area period
    (r.fishing = .established ↔
      fishing = .established ∧ (area = .established ∨ period = .established)) ∧
    (r.vesselNavigation = .established ↔
      vessel = .established ∧ (area = .established ∨ period = .established)) := by
  dsimp only [closureOperations]
  constructor
  · rw [FactStatus.and_eq_established_iff, or_established_iff]
  · rw [FactStatus.and_eq_established_iff, or_established_iff]

/-- 第801条第2款对违规船舶的服务与渔获物处置两类禁止。 -/
@[legal_model] structure ClosureSupportBreach where
  service : FactStatus
  handling : FactStatus
  deriving DecidableEq

/-- 服务禁止以船舶违反前款为要件；渔获物处置另须该渔获物系非法捕捞。 -/
@[legal_model] def closureSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      ClosureSupportBreach) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "2"
        "对违反前款规定的渔业船舶，任何单位和个人不得为其提供供油、供水、供冰等服务，不得代冻、转载、运输、收购、加工、销售其非法捕捞的渔获物。"
     methods := [.literal, .systematic]
     conclusion := "对违反第801条第1款的船舶提供供油、供水、供冰等服务即触及服务禁令；代冻、转载、运输、收购、加工、销售其渔获物另须该渔获物属于非法捕捞。"
     scopeNote := "仅判断第801条第2款两类禁止；“等服务”保持开放。船舶仅违反航行、停泊规定而渔获物并非非法捕捞时，服务禁令可成立而渔获物处置禁令不成立。"
     supporting := [⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "1"
        "禁止违反禁渔区、禁渔期的规定从事捕捞活动。禁止渔业船舶违反禁渔区、禁渔期的规定航行、停泊。",
        .relatedProvision, "同条前款界定“违反前款规定”的船舶范围。"⟩]
     externalFacts := ["船舶是否违反第801条第1款、是否提供供油供水供冰等服务、渔获物是否属于非法捕捞、是否实施代冻转载运输收购加工销售行为。"] },
   fun fishingBreach vesselBreach serviceProvided illegalCatch handlingPerformed =>
     let prior := fishingBreach.or vesselBreach
     { service := prior.and serviceProvided
       handling := prior.and (illegalCatch.and handlingPerformed) }⟩

/-- 服务禁令与渔获物处置禁令的要件差异：后者需要非法捕捞的渔获物。 -/
theorem closureSupport_iff
    (fishingBreach vesselBreach serviceProvided illegalCatch handlingPerformed : FactStatus) :
    let r := closureSupport.expected fishingBreach vesselBreach serviceProvided illegalCatch
      handlingPerformed
    (r.service = .established ↔
      (fishingBreach = .established ∨ vesselBreach = .established) ∧
        serviceProvided = .established) ∧
    (r.handling = .established ↔
      (fishingBreach = .established ∨ vesselBreach = .established) ∧
        illegalCatch = .established ∧ handlingPerformed = .established) := by
  dsimp only [closureSupport]
  constructor
  · rw [FactStatus.and_eq_established_iff, or_established_iff]
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      or_established_iff]

/-- 第801条第3款禁止的破坏性捕捞方法与禁用渔具。 -/
@[legal_model] def destructivePractice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "3"
        "禁止使用炸鱼、毒鱼、电鱼等破坏渔业资源和渔业水域生态环境的方法进行捕捞。禁止制造、销售、使用禁用的渔具。禁止使用小于最小网目尺寸的网具进行捕捞。捕捞的渔获物中幼鱼不得超过规定的比例。"
     methods := [.literal]
     conclusion := "使用破坏性捕捞方法、制造禁用渔具、销售禁用渔具、使用禁用渔具四项独立受禁，任一项成立即触及本款相应禁令；最小网目尺寸和幼鱼比例另行建模。"
     scopeNote := "仅核第801条第3款前两句；“等破坏……的方法”不封闭于炸鱼、毒鱼、电鱼，禁用渔具目录由外部规定核定。"
     externalFacts := ["是否使用炸鱼、毒鱼、电鱼或者“等”所指其他破坏渔业资源和水域生态环境的方法进行捕捞；是否制造、销售或者使用禁用的渔具。"] },
   fun methodUsed gearMade gearSold gearUsed =>
     ((methodUsed.or gearMade).or gearSold).or gearUsed⟩

/-- 破坏性方法、制造、销售、使用禁用渔具四项独立触发。 -/
theorem destructivePractice_iff
    (methodUsed gearMade gearSold gearUsed : FactStatus) :
    destructivePractice.expected methodUsed gearMade gearSold gearUsed = .established ↔
      methodUsed = .established ∨ gearMade = .established ∨
        gearSold = .established ∨ gearUsed = .established := by
  cases methodUsed <;> cases gearMade <;> cases gearSold <;> cases gearUsed <;> decide

/-- 网具使用情况：无网、实测与适用下限、资料未定。 -/
@[legal_model, legal_non_action] inductive Net where
  | noNet
  | measured (actual minimum : Nat)
  | unknown

attribute [legal_auxiliary "本次捕捞未使用网具，最小网目尺寸禁令不适用"] Net.noNet
attribute [legal_auxiliary "实测网目尺寸与适用最小尺寸是外部定额输入，第801条未列具体数值"] Net.measured
attribute [legal_auxiliary "缺少可比较的网目尺寸资料，仅记录证据状态"] Net.unknown

/-- 使用小于最小网目尺寸的网具方触及禁令；等于或大于最小值不禁止。 -/
@[legal_model] def undersizedNet : Net → FactStatus
  | .noNet => .negated
  | .measured actual minimum => .ofBool (decide (actual < minimum))
  | .unknown => .undetermined

@[legal_model] def meshRule : LegalModel (Net → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "3"
        "禁止使用炸鱼、毒鱼、电鱼等破坏渔业资源和渔业水域生态环境的方法进行捕捞。禁止制造、销售、使用禁用的渔具。禁止使用小于最小网目尺寸的网具进行捕捞。捕捞的渔获物中幼鱼不得超过规定的比例。"
     methods := [.literal]
     conclusion := "使用小于最小网目尺寸的网具进行捕捞才受禁；等于下限允许，未用网不落入该项，资料不足保持未定。"
     scopeNote := "仅核第801条第3款第三句；最小网目尺寸标准及适用水域、作业由有权机关规定，外部核定。"
     assumptions := ["实测值和适用下限以同一长度单位精确整数比较，不作舍入。"]
     externalFacts := ["本次是否使用网具、实测网目尺寸与当时当地适用的最小网目尺寸。"] },
   undersizedNet⟩

/-- 网目尺寸临界：小于下限成立，等于或大于下限均不成立。 -/
theorem meshRule_iff (actual minimum : Nat) :
    (meshRule.expected (.measured actual minimum) = .established ↔ actual < minimum) ∧
    (meshRule.expected (.measured actual minimum) = .negated ↔ minimum ≤ actual) ∧
    meshRule.expected .noNet = .negated ∧
    meshRule.expected .unknown = .undetermined := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · by_cases h : actual < minimum
    · simp [meshRule, undersizedNet, FactStatus.ofBool, h]
    · simp [meshRule, undersizedNet, FactStatus.ofBool, h]
  · by_cases h : actual < minimum
    · have hr : ¬ minimum ≤ actual := Nat.not_le.mpr h
      simp [meshRule, undersizedNet, FactStatus.ofBool, h, hr]
    · have hr : minimum ≤ actual := Nat.le_of_not_lt h
      simp [meshRule, undersizedNet, FactStatus.ofBool, h, hr]

/-- 幼鱼比例与法定上限的精确有理数表示，分母为正且分子不超过分母。 -/
@[legal_model] structure Share where
  part : Nat
  total : Nat
  positive : 0 < total
  bounded : part ≤ total

/-- 缺测、无有效分母或未核定标准均以 none 表示未定。 -/
@[legal_model] def juvenileExcess : Option (Share × Share) → FactStatus
  | none => .undetermined
  | some (measured, cap) =>
      .ofBool (decide (cap.part * measured.total < measured.part * cap.total))

@[legal_model] def juvenileRule : LegalModel (Option (Share × Share) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 801 "3"
        "禁止使用炸鱼、毒鱼、电鱼等破坏渔业资源和渔业水域生态环境的方法进行捕捞。禁止制造、销售、使用禁用的渔具。禁止使用小于最小网目尺寸的网具进行捕捞。捕捞的渔获物中幼鱼不得超过规定的比例。"
     methods := [.literal]
     conclusion := "实测幼鱼占比超过规定比例才违反“不得超过”；等于上限允许，以正分母交叉乘积精确比较。"
     scopeNote := "仅比较同口径的实测占比与规定上限，不决定幼鱼认定、计量方法或法定比例本身。"
     externalFacts := ["经核定的幼鱼数量、渔获物总量以及适用的规定比例。"] },
   juvenileExcess⟩

/-- 幼鱼比例临界：超过上限才成立，等于上限不成立；缺测保持未定。 -/
theorem juvenileRule_iff (measured cap : Share) :
    (juvenileRule.expected (some (measured, cap)) = .established ↔
      cap.part * measured.total < measured.part * cap.total) ∧
    (juvenileRule.expected (some (measured, cap)) = .negated ↔
      measured.part * cap.total ≤ cap.part * measured.total) ∧
    juvenileRule.expected none = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · by_cases h : cap.part * measured.total < measured.part * cap.total
    · simp [juvenileRule, juvenileExcess, FactStatus.ofBool, h]
    · simp [juvenileRule, juvenileExcess, FactStatus.ofBool, h]
  · by_cases h : cap.part * measured.total < measured.part * cap.total
    · have hr : ¬ measured.part * cap.total ≤ cap.part * measured.total := Nat.not_le.mpr h
      simp [juvenileRule, juvenileExcess, FactStatus.ofBool, h, hr]
    · have hr : measured.part * cap.total ≤ cap.part * measured.total := Nat.le_of_not_lt h
      simp [juvenileRule, juvenileExcess, FactStatus.ofBool, h, hr]

end CnLaw.Semantics.Ecology.EcologicalCode.FisheriesResources
