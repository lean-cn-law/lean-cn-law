import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国生态环境法典》化学物质污染风险管控补充规则（第1205–1207条）

《中华人民共和国生态环境法典》（`cn_07_001`，2026-08-15 施行）的化学物质污染风险
管控实体规则（第644、647、649、650、651条）已由 `ecology-code-chemical-substances`
专题建模；该专题明确未判断处罚幅度、许可效力与其他法律责任。本模块补充同章对应
的罚则条款第1205、1206、1207条，法源逐字取自固定镜像
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的
`法律/生态环境法典/第1205条.md`、`第1206条.md`、`第1207条.md`：

- 第1205条：生产、进口重点管控新污染物清单中化学物质，或者使用清单中化学物质生产
  产品，未按照禁止或者限制环境风险管控措施要求的行政处罚、按拒不改正与情节严重
  分档的罚款及限制生产、停产整治、停业关闭；
- 第1206条：不按照新化学物质环境管理登记证的要求生产、进口新化学物质的行政处罚、
  按拒不改正与情节严重分档的罚款、限制生产、停产整治、吊销登记证书与停业关闭；
- 第1207条：无登记证生产、进口新化学物质，或者使用无登记证的企业事业单位生产、进口
  的新化学物质生产产品的行政处罚、按拒不改正与情节严重分档的罚款及限制生产、停产
  整治、停业关闭。

第1205条以第649条第2句的清单措施遵守义务为前提，第1206、1207条以第651条的两类
禁止为前提；本模块以 `supporting` 相邻实体条款交代体系衔接，不重复建模实体义务。
第644、647、649、650、651条及第102、106、107条不在本模块重复建模；第645、646、
648、652条为机构性、政策性规定与转致条款，未另设可判定罚则；《危险化学品安全法》
（`cn_06_030`）及其覆盖与本法典第1205–1207条相互独立。

模型口径：全部事实使用三值 `FactStatus`（`.established` 证实、`.negated` 否定、
`.undetermined` 未核定），强 Kleene 联结词保持未定；未核定事实不推定为违法，也不
推定为享有处罚权。机关是否属于条文所列类别、是否在职责分工范围内、清单内容、措施
类型、是否遵守措施、是否属于新化学物质、是否持有登记证、是否按证要求、是否已责令
改正、是否拒不改正、情节是否严重以及是否报经有权人民政府批准均由外部核定。罚款
金额以整数分（`Nat`）表示，1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含
本数。第1206条“不按照新化学物质环境管理登记证的要求”是否以行为人已持有登记证为
要件存在体系读法与字面读法两种候选，本模块并列呈现并以
`Interpretation.DisagreeOn` 证明分歧，未擅自将任一读法标为已获权威确认；主罚则
模型采用体系读法并在映射页与定理中保留字面读法对照。本模块不主张发现立法缺陷，
全部模型与结论待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.ChemicalSubstancesSupp

open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑引理（非法律判断） -/

@[legal_auxiliary "三值逻辑否定成立条件变换，仅供证明"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑析取成立条件变换，仅供证明"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[simp, legal_auxiliary "三值逻辑左项已否定时合取为否定，仅供证明"]
private theorem fs_and_negated_left (a : FactStatus) :
    FactStatus.negated.and a = .negated := by cases a <;> rfl

@[simp, legal_auxiliary "三值逻辑右项已否定时合取为否定，仅供证明"]
private theorem fs_and_negated_right (a : FactStatus) :
    a.and FactStatus.negated = .negated := by cases a <;> rfl

@[simp, legal_auxiliary "三值逻辑否定已证实为否定，仅供证明"]
private theorem fs_not_established : FactStatus.established.not = .negated := rfl

@[simp, legal_auxiliary "三值逻辑否定已否定为证实，仅供证明"]
private theorem fs_not_negated : FactStatus.negated.not = .established := rfl

@[legal_auxiliary "三值逻辑四项合取成立条件展开，仅供证明"]
private theorem fs_and4_eq_established_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  simp [FactStatus.and_eq_established_iff, and_assoc]

@[legal_auxiliary "三值逻辑三项析取成立条件展开，仅供证明"]
private theorem fs_or3_eq_established_iff (a b c : FactStatus) :
    ((a.or b).or c) = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  simp [fs_or_eq_established_iff, or_assoc]

/-! ## 第1205条：重点管控新污染物清单措施违反的行政处罚 -/

@[legal_source] def art1205 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1205, "1"⟩
  quotation := "违反本法规定，未按照重点管控新污染物禁止或者限制环境风险管控措施要求，生产或者进口重点管控新污染物清单中的化学物质，或者使用重点管控新污染物清单中化学物质生产产品的，由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工责令改正，处十万元以上五十万元以下的罚款；拒不改正的，处五十万元以上一百万元以下的罚款，责令限制生产、停产整治；情节严重的，报经有批准权的人民政府批准，责令停业、关闭。"

/-- 第1205条明列的行政处罚实施主管部门。条文未设“等”字，模型按两类闭合列举：
生态环境主管部门，以及其他负有化学物质生产、进口、使用监督管理职责的部门。 -/
@[legal_model, legal_non_action] inductive Authority1205 where
  | ecology
  | otherChemicalDepartment
  deriving DecidableEq, Repr

@[legal_model] def art1205Authorities :
    LegalModel (List Authority1205) :=
  ⟨{ source := art1205
     methods := [.literal]
     conclusion := "第1205条明列两类处罚实施主体：生态环境主管部门，以及其他负有化学物质生产、进口、使用监督管理职责的部门。"
     scopeNote := "仅登记第1205条明列的两类处罚实施主体；条文未设“等”字，未列部门不落入本条明文列举范围。具体机关层级、职责分工与管辖由外部核定，不排除其他法律另有授权。"
     externalFacts := ["具体机关是否属于第1205条明列两类之一，以及所核事项是否属于其职责分工范围。"] },
   [.ecology, .otherChemicalDepartment]⟩

@[legal_model] def art1205AuthorityTerms :
    LegalModel.EnumerationMapping art1205Authorities where
  entries := [("生态环境主管部门", [.ecology]),
    ("其他负有化学物质生产、进口、使用监督管理职责的部门", [.otherChemicalDepartment])]

/-- 第1205条明列两类处罚实施主体构成闭合集合。 -/
theorem art1205_authorities_cover (d : Authority1205) :
    d ∈ art1205Authorities.expected := by
  cases d <;> decide

/-- 第1205条处罚实施权限：属于两类明列主管部门之一且“按照职责分工”事实成立时
权限成立；不属两类之一时在本条下为否定。`none` 表示不属两类之一。 -/
@[legal_model] def art1205AgencyAuthority :
    LegalModel (Option Authority1205 → FactStatus → FactStatus) :=
  ⟨{ source := art1205
     methods := [.literal]
     conclusion := "第1205条处罚由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工实施；属于两类之一且职责分工事实成立时权限成立，不属两类之一时在本条下无处罚实施权限。"
     scopeNote := "仅核对第1205条明列处罚实施主体的权限；具体机关层级、职责分工内容、跨部门管辖由外部核定；“按照职责分工”不要求两类部门共同作出同一决定；不判断实际是否已作出处罚决定。"
     externalFacts := ["具体机关是否为第1205条明列两类之一；所核事项是否属于其职责分工范围。"] },
   fun dept withinDutyDivision =>
     match dept with
     | none => .negated
     | some _ => withinDutyDivision⟩

/-- 第1205条处罚实施权限的成立与否定条件。 -/
theorem art1205_agency_authority_iff (dept : Option Authority1205)
    (withinDutyDivision : FactStatus) :
    (art1205AgencyAuthority.expected dept withinDutyDivision = .established ↔
      ∃ d : Authority1205, dept = some d ∧
        withinDutyDivision = .established) ∧
    (art1205AgencyAuthority.expected dept withinDutyDivision = .negated ↔
      dept = none ∨ withinDutyDivision = .negated) := by
  cases dept with
  | none => simp [art1205AgencyAuthority]
  | some d => cases withinDutyDivision <;> simp [art1205AgencyAuthority]

/-- 第1205条违法与处罚分档事实。清单、措施类型、合规、生产/进口/使用角色、机关
类别与职责分工、责令改正、拒不改正、情节严重及政府批准分别核定。 -/
@[legal_model] structure Art1205Facts where
  /-- 化学物质列入行为时适用的重点管控新污染物清单。 -/
  chemicalInList : FactStatus
  /-- 生产清单中化学物质。 -/
  producesListedChemical : FactStatus
  /-- 进口清单中化学物质。 -/
  importsListedChemical : FactStatus
  /-- 使用清单中化学物质生产产品。 -/
  usesListedChemicalToProduceProduct : FactStatus
  /-- 所涉环境风险管控措施属于第1205条所称“禁止或者限制”措施要求。 -/
  measureIsProhibitionOrRestriction : FactStatus
  /-- 按照禁止或者限制环境风险管控措施要求执行。 -/
  compliesWithMeasureRequirements : FactStatus
  /-- 实施处罚的机关类别；`none` 表示不属第1205条明列两类之一。 -/
  agency : Option Authority1205
  /-- 所核事项属于该机关职责分工范围。 -/
  withinDutyDivision : FactStatus
  /-- 已依法作出责令改正。 -/
  orderToCorrectIssued : FactStatus
  /-- 经责令改正仍拒不改正。 -/
  refusesToCorrect : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 已报经有批准权的人民政府批准（仅停业、关闭所需）。 -/
  governmentApproval : FactStatus

@[legal_model] def art1205Role (f : Art1205Facts) : FactStatus :=
  (f.producesListedChemical.or f.importsListedChemical).or
    f.usesListedChemicalToProduceProduct

/-- 第1205条违法行为本体：清单中化学物质、属于禁止或者限制措施、从事生产/进口/
使用生产产品角色之一，且未按措施要求执行。尚未加入机关权限。 -/
@[legal_model] def art1205Violation (f : Art1205Facts) : FactStatus :=
  (((f.chemicalInList.and f.measureIsProhibitionOrRestriction).and
    (art1205Role f)).and f.compliesWithMeasureRequirements.not)

/-- 第1205条初始处罚触发：违法行为成立且实施机关在本条职权范围内。触发责令改正
与十万元以上五十万元以下罚款档。 -/
@[legal_model] def art1205InitialTrigger (f : Art1205Facts) : FactStatus :=
  (art1205Violation f).and
    (art1205AgencyAuthority.expected f.agency f.withinDutyDivision)

/-- 第1205条拒不改正加重触发：初始处罚触发、已作出责令改正且拒不改正。触发五十万
元以上一百万元以下罚款档及责令限制生产、停产整治。 -/
@[legal_model] def art1205EscalationTrigger (f : Art1205Facts) : FactStatus :=
  (art1205InitialTrigger f).and
    (f.orderToCorrectIssued.and f.refusesToCorrect)

/-- 第1205条情节严重停业关闭触发：初始处罚触发、情节严重且报经有批准权的人民政府
批准。 -/
@[legal_model] def art1205ClosureTrigger (f : Art1205Facts) : FactStatus :=
  (art1205InitialTrigger f).and
    (f.seriousCircumstances.and f.governmentApproval)

@[legal_model] structure Art1205Outcome where
  /-- 第1205条违法行为本体是否成立。 -/
  violationEstablished : FactStatus
  /-- 初始处罚（责令改正与十万元以上五十万元以下罚款档）触发状态。 -/
  initialPenaltyTriggered : FactStatus
  /-- 拒不改正加重处罚（五十万元以上一百万元以下罚款档）触发状态。 -/
  escalatedPenaltyTriggered : FactStatus
  /-- 责令限制生产、停产整治触发状态。 -/
  restrictionOrderTriggered : FactStatus
  /-- 责令停业、关闭触发状态。 -/
  closureOrderTriggered : FactStatus

/-- 第1205条：未按照重点管控新污染物禁止或者限制环境风险管控措施要求，生产或者
进口清单中化学物质，或者使用清单中化学物质生产产品的，由生态环境主管部门或者
其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工责令改正，处
十万元以上五十万元以下罚款；拒不改正的，处五十万元以上一百万元以下罚款，责令
限制生产、停产整治；情节严重的，报经有批准权的人民政府批准，责令停业、关闭。 -/
@[legal_model] def art1205Penalty :
    LegalModel (Art1205Facts → Art1205Outcome) :=
  ⟨{ source := art1205
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 649, "1"⟩,
         "国务院生态环境主管部门会同有关部门，组织开展化学物质污染风险评估，制定公布重点管控新污染物清单并适时调整，明确禁止、限制等环境风险管控措施。生产、进口重点管控新污染物清单中化学物质和使用重点管控新污染物清单中化学物质生产产品的，应当遵守上述环境风险管控措施。"⟩,
        .relatedProvision,
        "第649条第2句规定生产、进口清单中化学物质及使用清单中化学物质生产产品的，应当遵守清单明确的禁止、限制等环境风险管控措施；第1205条对未按照禁止或者限制措施要求实施上述行为设定行政处罚。第649条的“等”措施范围与第1205条“禁止或者限制”表述的衔接待法学复核。"⟩]
     conclusion := "第1205条违法行为以化学物质列入清单、措施属于禁止或者限制要求、从事生产或者进口清单中化学物质或者使用清单中化学物质生产产品的行为之一、且未按照该措施要求执行为要件。由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工，对违法行为触发责令改正与十万元以上五十万元以下罚款；已责令改正而拒不改正的，触发五十万元以上一百万元以下罚款并责令限制生产、停产整治；情节严重的，报经有批准权的人民政府批准后触发责令停业、关闭。"
     scopeNote := "仅核对第1205条的违法行为要件、处罚实施权限与法定分档触发及罚款幅度。清单内容、措施类型、是否遵守措施、角色事实、机关类别、职责分工、实际责令改正与拒不改正、情节严重及政府批准均由外部核定。不判断从轻、减轻、不予处罚、听证、复议、诉讼、按日连续处罚、罚款累计或折抵，也不判断“情节严重”的裁量基准。"
     assumptions := ["“违反本法规定”在本条中由清单范围、措施类型、行为角色与未按措施要求执行等要件具体化，不另设抽象独立事实；第1205条不新设私人禁令，而是对违反第649条义务的行为设定罚则。", "罚款金额以整数分（Nat）表示，1元 = 100分；“以上”“以下”包含本数。", "“拒不改正”以已依法作出责令改正当作前提，分别核定责令改正与拒不改正两项事实。"]
     externalFacts := ["化学物质是否列入行为时适用的重点管控新污染物清单；措施是否属于禁止或者限制环境风险管控措施要求；是否遵守该措施要求；是否生产、进口清单中化学物质或者使用清单中化学物质生产产品；实施机关是否属于两类明列主管部门及其职责分工；是否已作出责令改正；是否拒不改正；情节是否严重；是否报经有批准权的人民政府批准。"] },
   fun f =>
     let violation := art1205Violation f
     let initial := art1205InitialTrigger f
     let escalated := art1205EscalationTrigger f
     ⟨violation, initial, escalated, escalated, art1205ClosureTrigger f⟩⟩

/-- 第1205条罚款金额区间模型。`art1205BaseFineRange` 对应初始档十万元以上五十万元以下，
`art1205EscalatedFineRange` 对应对拒不改正的五十万元以上一百万元以下，均含两端。 -/
@[legal_model] def art1205BaseFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1205
     methods := [.literal]
     conclusion := "第1205条初始处罚档罚款为十万元以上五十万元以下；按整数分计，区间为 10000000 分以上 50000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1205条初始档法定区间；以违法行为成立且机关权限成立为适用前提，是否实际处罚、裁量金额及其他责任另核。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (10_000_000 ≤ amountFen ∧ amountFen ≤ 50_000_000)⟩

@[legal_model] def art1205EscalatedFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1205
     methods := [.literal]
     conclusion := "第1205条拒不改正加重档罚款为五十万元以上一百万元以下；按整数分计，区间为 50000000 分以上 100000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1205条拒不改正加重档法定区间；以拒不改正分档触发为适用前提，不判断是否与初始档并罚或折抵。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (50_000_000 ≤ amountFen ∧ amountFen ≤ 100_000_000)⟩

/-- 第1205条违法行为本体的充要刻画。 -/
theorem art1205_violation_iff (f : Art1205Facts) :
    (art1205Penalty.expected f).violationEstablished = .established ↔
      f.chemicalInList = .established ∧
      f.measureIsProhibitionOrRestriction = .established ∧
      (f.producesListedChemical = .established ∨
        f.importsListedChemical = .established ∨
        f.usesListedChemicalToProduceProduct = .established) ∧
      f.compliesWithMeasureRequirements = .negated := by
  change art1205Violation f = .established ↔ _
  unfold art1205Violation art1205Role
  rw [fs_and4_eq_established_iff, fs_or3_eq_established_iff,
      fs_not_eq_established_iff]

/-- 第1205条初始处罚触发的充要刻画：违法行为成立且实施机关具有本条处罚权限。 -/
theorem art1205_initial_penalty_iff (f : Art1205Facts) :
    (art1205Penalty.expected f).initialPenaltyTriggered = .established ↔
      (art1205Penalty.expected f).violationEstablished = .established ∧
      art1205AgencyAuthority.expected f.agency f.withinDutyDivision = .established := by
  change (art1205Violation f).and
      (art1205AgencyAuthority.expected f.agency f.withinDutyDivision) = .established ↔
    art1205Violation f = .established ∧
      art1205AgencyAuthority.expected f.agency f.withinDutyDivision = .established
  rw [FactStatus.and_eq_established_iff]

/-- 第1205条拒不改正加重处罚与限制生产、停产整治的触发须同时具备初始处罚触发、
已作出责令改正和拒不改正。 -/
theorem art1205_escalation_iff (f : Art1205Facts) :
    (art1205Penalty.expected f).escalatedPenaltyTriggered = .established ↔
      (art1205Penalty.expected f).initialPenaltyTriggered = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established := by
  change (art1205InitialTrigger f).and
      (f.orderToCorrectIssued.and f.refusesToCorrect) = .established ↔
    art1205InitialTrigger f = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1205条限制生产、停产整治与拒不改正加重罚款同一触发要件。 -/
theorem art1205_restriction_order_iff (f : Art1205Facts) :
    (art1205Penalty.expected f).restrictionOrderTriggered = .established ↔
      (art1205Penalty.expected f).escalatedPenaltyTriggered = .established := by
  rfl

/-- 第1205条情节严重停业、关闭的触发须同时具备初始处罚触发、情节严重和报经有批准
权的人民政府批准。 -/
theorem art1205_closure_iff (f : Art1205Facts) :
    (art1205Penalty.expected f).closureOrderTriggered = .established ↔
      (art1205Penalty.expected f).initialPenaltyTriggered = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established := by
  change (art1205InitialTrigger f).and
      (f.seriousCircumstances.and f.governmentApproval) = .established ↔
    art1205InitialTrigger f = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1205条初始档罚款金额区间的精确刻画。 -/
theorem art1205_base_fine_range_iff (n : Nat) :
    art1205BaseFineRange.expected n = true ↔
      10_000_000 ≤ n ∧ n ≤ 50_000_000 := by
  simp [art1205BaseFineRange]

/-- 第1205条初始档罚款区间临界端点：9,999,999分在下限外，10,000,000分与
50,000,000分为闭端点，50,000,001分在上限外。 -/
theorem art1205_base_fine_range_edges :
    art1205BaseFineRange.expected 9_999_999 = false ∧
    art1205BaseFineRange.expected 10_000_000 = true ∧
    art1205BaseFineRange.expected 50_000_000 = true ∧
    art1205BaseFineRange.expected 50_000_001 = false := by
  decide

/-- 第1205条拒不改正加重档罚款金额区间的精确刻画。 -/
theorem art1205_escalated_fine_range_iff (n : Nat) :
    art1205EscalatedFineRange.expected n = true ↔
      50_000_000 ≤ n ∧ n ≤ 100_000_000 := by
  simp [art1205EscalatedFineRange]

/-- 第1205条拒不改正加重档罚款区间临界端点：49,999,999分在下限外，50,000,000分与
100,000,000分为闭端点，100,000,001分在上限外。 -/
theorem art1205_escalated_fine_range_edges :
    art1205EscalatedFineRange.expected 49_999_999 = false ∧
    art1205EscalatedFineRange.expected 50_000_000 = true ∧
    art1205EscalatedFineRange.expected 100_000_000 = true ∧
    art1205EscalatedFineRange.expected 100_000_001 = false := by
  decide

/-- 第1205条两档罚款区间在50,000,000分（50万元）相接且仅在该点重叠，不存在档间
断崖或空档。 -/
theorem art1205_fine_ranges_touch :
    art1205BaseFineRange.expected 50_000_000 = true ∧
    art1205EscalatedFineRange.expected 50_000_000 = true ∧
    (∀ n : Nat,
      art1205BaseFineRange.expected n = true →
      art1205EscalatedFineRange.expected n = true →
      n = 50_000_000) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hb he
  simp [art1205BaseFineRange, art1205EscalatedFineRange] at hb he
  omega

/-- 所涉措施不属于“禁止或者限制”类别要求时，第1205条违法行为与全部处罚分档均不成立。 -/
theorem art1205_outside_measure_scope_no_penalty (f : Art1205Facts)
    (h : f.measureIsProhibitionOrRestriction = .negated) :
    (art1205Penalty.expected f).violationEstablished = .negated ∧
    (art1205Penalty.expected f).initialPenaltyTriggered = .negated ∧
    (art1205Penalty.expected f).escalatedPenaltyTriggered = .negated ∧
    (art1205Penalty.expected f).closureOrderTriggered = .negated := by
  have hv : art1205Violation f = .negated := by
    unfold art1205Violation
    rw [h]
    simp
  have hi : art1205InitialTrigger f = .negated := by
    unfold art1205InitialTrigger
    rw [hv]
    simp
  have he : art1205EscalationTrigger f = .negated := by
    unfold art1205EscalationTrigger
    rw [hi]
    simp
  have hc : art1205ClosureTrigger f = .negated := by
    unfold art1205ClosureTrigger
    rw [hi]
    simp
  exact ⟨hv, hi, he, hc⟩

/-- 已按照禁止或者限制环境风险管控措施要求执行时，第1205条违法行为不成立。 -/
theorem art1205_compliance_negates_violation (f : Art1205Facts)
    (h : f.compliesWithMeasureRequirements = .established) :
    (art1205Penalty.expected f).violationEstablished = .negated := by
  change art1205Violation f = .negated
  unfold art1205Violation
  rw [h]
  simp

/-- 实施机关权限未核定时，即使违法行为成立，第1205条初始处罚触发也保持未定，且不得
推定加重处罚或停业关闭。 -/
theorem art1205_unknown_authority_keeps_initial_undetermined (f : Art1205Facts)
    (hv : (art1205Penalty.expected f).violationEstablished = .established)
    (ha : art1205AgencyAuthority.expected f.agency f.withinDutyDivision = .undetermined) :
    (art1205Penalty.expected f).initialPenaltyTriggered = .undetermined ∧
    (art1205Penalty.expected f).escalatedPenaltyTriggered ≠ .established ∧
    (art1205Penalty.expected f).closureOrderTriggered ≠ .established := by
  have hinit : art1205InitialTrigger f = .undetermined := by
    change (art1205Violation f).and _ = .undetermined
    have hv' : art1205Violation f = .established := hv
    rw [hv', ha]
    rfl
  refine ⟨hinit, ?_, ?_⟩
  · intro h
    have h' : art1205EscalationTrigger f = .established := h
    unfold art1205EscalationTrigger at h'
    rw [hinit] at h'
    exact (FactStatus.and_undetermined_not_established
      (f.orderToCorrectIssued.and f.refusesToCorrect)).2 h'
  · intro h
    have h' : art1205ClosureTrigger f = .established := h
    unfold art1205ClosureTrigger at h'
    rw [hinit] at h'
    exact (FactStatus.and_undetermined_not_established
      (f.seriousCircumstances.and f.governmentApproval)).2 h'

/-- 未作出责令改正或者未拒不改正时，第1205条拒不改正加重处罚与限制生产、停产整治
触发均不成立。 -/
theorem art1205_escalation_requires_order_and_refusal (f : Art1205Facts)
    (h : f.orderToCorrectIssued = .negated ∨ f.refusesToCorrect = .negated) :
    (art1205Penalty.expected f).escalatedPenaltyTriggered = .negated ∧
    (art1205Penalty.expected f).restrictionOrderTriggered = .negated := by
  have hpair : f.orderToCorrectIssued.and f.refusesToCorrect = .negated := by
    rcases h with h | h <;> simp [h]
  have hes : art1205EscalationTrigger f = .negated := by
    unfold art1205EscalationTrigger
    rw [hpair]
    simp
  exact ⟨hes, hes⟩

/-- 情节严重或政府批准任一未成立时，第1205条停业、关闭触发不成立。 -/
theorem art1205_closure_requires_serious_and_approval (f : Art1205Facts)
    (h : f.seriousCircumstances = .negated ∨ f.governmentApproval = .negated) :
    (art1205Penalty.expected f).closureOrderTriggered = .negated := by
  have hpair : f.seriousCircumstances.and f.governmentApproval = .negated := by
    rcases h with h | h <;> simp [h]
  change art1205ClosureTrigger f = .negated
  unfold art1205ClosureTrigger
  rw [hpair]
  simp

/-! ## 第1206条：不按照新化学物质环境管理登记证要求生产、进口的行政处罚 -/

@[legal_source] def art1206 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1206, "1"⟩
  quotation := "违反本法规定，不按照新化学物质环境管理登记证的要求生产、进口新化学物质的，由生态环境主管部门或者其他负有化学物质生产、进口监督管理职责的部门按照职责分工责令改正，处二十万元以上一百万元以下的罚款；拒不改正的，处一百万元以上二百万元以下的罚款，责令限制生产、停产整治；情节严重的，吊销新化学物质环境管理登记证书，报经有批准权的人民政府批准，责令停业、关闭。"

/-- 第1206条明列的行政处罚实施主管部门。注意其第二类部门仅表述为“负有化学物质
生产、进口监督管理职责的部门”，不含第1205、1207条的“使用”监督管理职责。 -/
@[legal_model, legal_non_action] inductive Authority1206 where
  | ecology
  | otherChemicalDepartment
  deriving DecidableEq, Repr

@[legal_model] def art1206Authorities :
    LegalModel (List Authority1206) :=
  ⟨{ source := art1206
     methods := [.literal]
     conclusion := "第1206条明列两类处罚实施主体：生态环境主管部门，以及其他负有化学物质生产、进口监督管理职责的部门。"
     scopeNote := "仅登记第1206条明列的两类处罚实施主体；与第1205、1207条第二类部门相比，本条不含“使用监督管理职责”。条文未设“等”字，未列部门不落入本条明文列举范围；具体机关层级、职责分工与管辖由外部核定。"
     externalFacts := ["具体机关是否属于第1206条明列两类之一，以及所核事项是否属于其职责分工范围。"] },
   [.ecology, .otherChemicalDepartment]⟩

@[legal_model] def art1206AuthorityTerms :
    LegalModel.EnumerationMapping art1206Authorities where
  entries := [("生态环境主管部门", [.ecology]),
    ("其他负有化学物质生产、进口监督管理职责的部门", [.otherChemicalDepartment])]

/-- 第1206条明列两类处罚实施主体构成闭合集合。 -/
theorem art1206_authorities_cover (d : Authority1206) :
    d ∈ art1206Authorities.expected := by
  cases d <;> decide

/-- 第1206条处罚实施权限：属于两类明列主管部门之一且“按照职责分工”事实成立时
权限成立；不属两类之一时在本条下为否定。 -/
@[legal_model] def art1206AgencyAuthority :
    LegalModel (Option Authority1206 → FactStatus → FactStatus) :=
  ⟨{ source := art1206
     methods := [.literal]
     conclusion := "第1206条处罚由生态环境主管部门或者其他负有化学物质生产、进口监督管理职责的部门按照职责分工实施；属于两类之一且职责分工事实成立时权限成立，不属两类之一时在本条下无处罚实施权限。"
     scopeNote := "仅核对第1206条明列处罚实施主体的权限；具体机关层级、职责分工内容、跨部门管辖由外部核定；“按照职责分工”不要求两类部门共同作出同一决定；不判断实际是否已作出处罚决定。"
     externalFacts := ["具体机关是否为第1206条明列两类之一；所核事项是否属于其职责分工范围。"] },
   fun dept withinDutyDivision =>
     match dept with
     | none => .negated
     | some _ => withinDutyDivision⟩

/-- 第1206条处罚实施权限的成立与否定条件。 -/
theorem art1206_agency_authority_iff (dept : Option Authority1206)
    (withinDutyDivision : FactStatus) :
    (art1206AgencyAuthority.expected dept withinDutyDivision = .established ↔
      ∃ d : Authority1206, dept = some d ∧
        withinDutyDivision = .established) ∧
    (art1206AgencyAuthority.expected dept withinDutyDivision = .negated ↔
      dept = none ∨ withinDutyDivision = .negated) := by
  cases dept with
  | none => simp [art1206AgencyAuthority]
  | some d => cases withinDutyDivision <;> simp [art1206AgencyAuthority]

/-- 第1206、1207条共用的新化学物质事实结构。第1206条使用新化学物质、生产/进口、
持证、按证要求及处罚分档事实；第1207条另使用下游使用与上游企业事业单位持证事实。
两类机关权限类别不同，故机关作为模型参数分别按条传入，不合并机关类型。 -/
@[legal_model] structure NewChemicalPenaltyFacts where
  /-- 对象属于新化学物质。 -/
  isNewChemical : FactStatus
  /-- 生产或者进口该新化学物质。 -/
  producesOrImports : FactStatus
  /-- 持有新化学物质环境管理登记证。 -/
  hasCertificate : FactStatus
  /-- 按照新化学物质环境管理登记证的要求生产、进口。 -/
  compliesWithCertificateRequirements : FactStatus
  /-- 下游使用该新化学物质生产产品（第1207条第二句）。 -/
  usesNewChemicalToProduceProduct : FactStatus
  /-- 上游主体为企业事业单位（第1207条第二句）。 -/
  upstreamIsEnterpriseOrInstitution : FactStatus
  /-- 上游企业事业单位生产、进口该新化学物质（第1207条第二句）。 -/
  upstreamProducedOrImported : FactStatus
  /-- 上游企业事业单位持有新化学物质环境管理登记证（第1207条第二句）。 -/
  upstreamHasCertificate : FactStatus
  /-- 已依法作出责令改正。 -/
  orderToCorrectIssued : FactStatus
  /-- 经责令改正仍拒不改正。 -/
  refusesToCorrect : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 已报经有批准权的人民政府批准（仅停业、关闭所需）。 -/
  governmentApproval : FactStatus

/-- 新化学物质“持证但不按证要求”的体系读法违法行为：对象属于新化学物质且从事生产
或进口、持有登记证、未按照登记证要求。第1206条主模型采用此读法。 -/
@[legal_model] def newChemicalCertificateViolation
    (isNewChemical producesOrImports hasCertificate
      compliesWithCertificateRequirements : FactStatus) : FactStatus :=
  ((isNewChemical.and producesOrImports).and hasCertificate).and
    compliesWithCertificateRequirements.not

/-- 新化学物质“不按照登记证要求”的字面读法候选：仅以对象属于新化学物质、从事生产
或进口且未按证要求为要件，不将持有登记证列为独立要件。 -/
@[legal_model] def newChemicalLiteralCertificateViolation
    (isNewChemical producesOrImports compliesWithCertificateRequirements : FactStatus) :
    FactStatus :=
  (isNewChemical.and producesOrImports).and
    compliesWithCertificateRequirements.not

/-- 新化学物质“无证生产、进口”的违法行为（第1207条第一句）：对象属于新化学物质、
从事生产或进口且无登记证。 -/
@[legal_model] def newChemicalNoCertificateViolation
    (isNewChemical producesOrImports hasCertificate : FactStatus) : FactStatus :=
  (isNewChemical.and producesOrImports).and hasCertificate.not

/-- 新化学物质“使用无证企业事业单位生产、进口的新化学物质生产产品”的违法行为
（第1207条第二句）：对象属于新化学物质、下游使用其生产产品、上游为企业事业单位、
上游生产或进口且上游无登记证。下游使用者自身持证情况不是本句要件。 -/
@[legal_model] def newChemicalDownstreamViolation
    (isNewChemical usesNewChemicalToProduceProduct upstreamIsEnterpriseOrInstitution
      upstreamProducedOrImported upstreamHasCertificate : FactStatus) : FactStatus :=
  ((isNewChemical.and usesNewChemicalToProduceProduct).and
    (upstreamIsEnterpriseOrInstitution.and upstreamProducedOrImported)).and
    upstreamHasCertificate.not

/-- 第1206条体系读法违法行为。 -/
@[legal_model] def art1206Violation (f : NewChemicalPenaltyFacts) : FactStatus :=
  newChemicalCertificateViolation f.isNewChemical f.producesOrImports
    f.hasCertificate f.compliesWithCertificateRequirements

/-- 第1206条字面读法候选违法行为。 -/
@[legal_model] def art1206LiteralViolation (f : NewChemicalPenaltyFacts) : FactStatus :=
  newChemicalLiteralCertificateViolation f.isNewChemical f.producesOrImports
    f.compliesWithCertificateRequirements

/-- 第1206条体系读法模型：以第651条第1句“不按照新化学物质环境管理登记证的要求
生产、进口新化学物质”为前提，并将持有登记证作为“不按照登记证要求”的体系前提。 -/
@[legal_model] def art1206ViolationSystematic :
    LegalModel (NewChemicalPenaltyFacts → FactStatus) :=
  ⟨{ source := art1206
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 651, "1"⟩,
         "禁止无新化学物质环境管理登记证或者不按照新化学物质环境管理登记证的要求生产、进口新化学物质。禁止使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品。"⟩,
        .relatedProvision,
        "第651条第1句将“无登记证”与“不按照登记证要求”并列为两类禁止；第1206条仅对应后一类“不按照登记证的要求”，第1207条对应无登记证及下游使用。体系读法据此认为第1206条以已持有登记证为隐含前提。"⟩]
     conclusion := "体系读法：第1206条违法行为以对象属于新化学物质、生产或者进口该新化学物质、已持有新化学物质环境管理登记证且未按照登记证要求为要件。"
     scopeNote := "与字面读法并列，未标为已获权威确认；主罚则模型采用本读法并待法学复核。不细化登记证的具体证载事项，证载要求由外部核定。"
     assumptions := ["“不按照登记证的要求”按是否整体遵守证载要求核定，不虚构具体证载事项清单。"]
     externalFacts := ["是否属于新化学物质；是否生产或者进口；是否持有登记证；是否按照登记证要求生产、进口。"] },
   fun f => art1206Violation f⟩

/-- 第1206条字面读法候选模型：仅按字面，不把持有登记证列为第1206条独立要件。 -/
@[legal_model] def art1206ViolationLiteral :
    LegalModel (NewChemicalPenaltyFacts → FactStatus) :=
  ⟨{ source := art1206
     methods := [.literal]
     conclusion := "字面读法：第1206条仅以对象属于新化学物质、生产或者进口且不按照新化学物质环境管理登记证的要求为要件，不另外要求行为人已持有登记证。"
     scopeNote := "与体系读法并列，未标为已获权威确认；本模型仅用于呈现读法分歧，不主张无证行为应同时适用第1206条与第1207条。"
     assumptions := ["“不按照登记证的要求”作为独立事实核定，不细化具体证载事项。"]
     externalFacts := ["是否属于新化学物质；是否生产或者进口；是否不按照登记证要求生产、进口。"] },
   fun f => art1206LiteralViolation f⟩

/-- 第1206条初始处罚触发：违法行为成立且实施机关在本条职权范围内。 -/
@[legal_model] def art1206InitialTrigger
    (dept : Option Authority1206) (withinDutyDivision : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1206Violation f).and
    (art1206AgencyAuthority.expected dept withinDutyDivision)

/-- 第1206条拒不改正加重触发：初始处罚触发、已作出责令改正且拒不改正。 -/
@[legal_model] def art1206EscalationTrigger
    (dept : Option Authority1206) (withinDutyDivision : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1206InitialTrigger dept withinDutyDivision f).and
    (f.orderToCorrectIssued.and f.refusesToCorrect)

/-- 第1206条情节严重吊销登记证书触发：初始处罚触发且情节严重；不以报经人民政府批准
为要件。 -/
@[legal_model] def art1206RevocationTrigger
    (dept : Option Authority1206) (withinDutyDivision : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1206InitialTrigger dept withinDutyDivision f).and f.seriousCircumstances

/-- 第1206条情节严重停业、关闭触发：初始处罚触发、情节严重且报经有批准权的人民
政府批准。 -/
@[legal_model] def art1206ClosureTrigger
    (dept : Option Authority1206) (withinDutyDivision : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1206InitialTrigger dept withinDutyDivision f).and
    (f.seriousCircumstances.and f.governmentApproval)

@[legal_model] structure Art1206Outcome where
  /-- 第1206条违法行为本体是否成立（体系读法）。 -/
  violationEstablished : FactStatus
  /-- 初始处罚（责令改正与二十万元以上一百万元以下罚款档）触发状态。 -/
  initialPenaltyTriggered : FactStatus
  /-- 拒不改正加重处罚（一百万元以上二百万元以下罚款档）触发状态。 -/
  escalatedPenaltyTriggered : FactStatus
  /-- 责令限制生产、停产整治触发状态。 -/
  restrictionOrderTriggered : FactStatus
  /-- 情节严重吊销新化学物质环境管理登记证书触发状态。 -/
  certificateRevocationTriggered : FactStatus
  /-- 情节严重停业、关闭触发状态。 -/
  closureOrderTriggered : FactStatus

/-- 第1206条：不按照新化学物质环境管理登记证的要求生产、进口新化学物质的，由生态
环境主管部门或者其他负有化学物质生产、进口监督管理职责的部门按照职责分工责令
改正，处二十万元以上一百万元以下罚款；拒不改正的，处一百万元以上二百万元以下
罚款，责令限制生产、停产整治；情节严重的，吊销新化学物质环境管理登记证书，报经
有批准权的人民政府批准，责令停业、关闭。 -/
@[legal_model] def art1206Penalty :
    LegalModel (Option Authority1206 → FactStatus → NewChemicalPenaltyFacts →
      Art1206Outcome) :=
  ⟨{ source := art1206
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 651, "1"⟩,
         "禁止无新化学物质环境管理登记证或者不按照新化学物质环境管理登记证的要求生产、进口新化学物质。禁止使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品。"⟩,
        .relatedProvision,
        "第1206条对应第651条第1句“不按照新化学物质环境管理登记证的要求生产、进口新化学物质”的罚则；无登记证生产、进口及下游使用无证企业事业单位产品的罚则见第1207条。"⟩]
     conclusion := "第1206条对不按照新化学物质环境管理登记证的要求生产、进口新化学物质的，由生态环境主管部门或者其他负有化学物质生产、进口监督管理职责的部门按照职责分工责令改正，处二十万元以上一百万元以下罚款；拒不改正的，处一百万元以上二百万元以下罚款并责令限制生产、停产整治；情节严重的，吊销登记证书，报经有批准权的人民政府批准后责令停业、关闭。"
     scopeNote := "仅核对第1206条的违法行为要件（采用体系读法，以持有登记证为前提，字面读法另以候选模型并列）、处罚实施权限、法定分档触发及罚款幅度。登记证具体要求、实际持证与按证情况、机关类别与职责分工、责令改正与拒不改正、情节严重及政府批准均由外部核定。不判断从轻减轻、听证复议诉讼、罚款累计折抵或吊销后的后续登记程序。"
     assumptions := ["“违反本法规定”由第651条第1句及本条违法行为要件具体化，不另设抽象独立事实；第1206条不新设私人禁令，而是对违反第651条禁止的行为设定罚则。", "罚款金额以整数分（Nat）表示，1元 = 100分；“以上”“以下”包含本数。", "“拒不改正”以已依法作出责令改正当作前提，分别核定责令改正与拒不改正两项事实。"]
     externalFacts := ["对象是否属于新化学物质；是否生产、进口新化学物质；是否持有登记证；是否按照登记证要求生产、进口；实施机关是否属于第1206条两类明列主管部门及其职责分工；是否已作出责令改正；是否拒不改正；情节是否严重；是否报经有批准权的人民政府批准。"] },
   fun dept withinDutyDivision f =>
     let violation := art1206Violation f
     let initial := art1206InitialTrigger dept withinDutyDivision f
     let escalated := art1206EscalationTrigger dept withinDutyDivision f
     ⟨violation, initial, escalated, escalated,
       art1206RevocationTrigger dept withinDutyDivision f,
       art1206ClosureTrigger dept withinDutyDivision f⟩⟩

private theorem art1206Penalty_violation_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).violationEstablished = art1206Violation f := by
  simp [art1206Penalty]

private theorem art1206Penalty_initial_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).initialPenaltyTriggered =
      art1206InitialTrigger dept within f := by
  simp [art1206Penalty]

private theorem art1206Penalty_escalated_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).escalatedPenaltyTriggered =
      art1206EscalationTrigger dept within f := by
  simp [art1206Penalty]

private theorem art1206Penalty_restriction_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).restrictionOrderTriggered =
      art1206EscalationTrigger dept within f := by
  simp [art1206Penalty]

private theorem art1206Penalty_revocation_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).certificateRevocationTriggered =
      art1206RevocationTrigger dept within f := by
  simp [art1206Penalty]

private theorem art1206Penalty_closure_eq
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).closureOrderTriggered =
      art1206ClosureTrigger dept within f := by
  simp [art1206Penalty]

/-- 第1206条初始档与拒不改正加重档罚款区间模型，均含两端。 -/
@[legal_model] def art1206BaseFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1206
     methods := [.literal]
     conclusion := "第1206条初始处罚档罚款为二十万元以上一百万元以下；按整数分计，区间为 20000000 分以上 100000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1206条初始档法定区间；以违法行为成立且机关权限成立为适用前提，是否实际处罚、裁量金额及其他责任另核。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (20_000_000 ≤ amountFen ∧ amountFen ≤ 100_000_000)⟩

@[legal_model] def art1206EscalatedFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1206
     methods := [.literal]
     conclusion := "第1206条拒不改正加重档罚款为一百万元以上二百万元以下；按整数分计，区间为 100000000 分以上 200000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1206条拒不改正加重档法定区间；以拒不改正分档触发为适用前提，不判断是否与初始档并罚或折抵。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (100_000_000 ≤ amountFen ∧ amountFen ≤ 200_000_000)⟩

/-- 第1206条体系读法模型违法行为的充要刻画。 -/
theorem art1206_violation_iff (f : NewChemicalPenaltyFacts) :
    art1206ViolationSystematic.expected f = .established ↔
      f.isNewChemical = .established ∧
      f.producesOrImports = .established ∧
      f.hasCertificate = .established ∧
      f.compliesWithCertificateRequirements = .negated := by
  change art1206Violation f = .established ↔ _
  unfold art1206Violation newChemicalCertificateViolation
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    and_assoc]

/-- 第1206条字面读法候选违法行为的充要刻画。 -/
theorem art1206_literal_violation_iff (f : NewChemicalPenaltyFacts) :
    art1206ViolationLiteral.expected f = .established ↔
      f.isNewChemical = .established ∧
      f.producesOrImports = .established ∧
      f.compliesWithCertificateRequirements = .negated := by
  change art1206LiteralViolation f = .established ↔ _
  unfold art1206LiteralViolation newChemicalLiteralCertificateViolation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨hnew, hprod⟩, hcomp⟩
    exact ⟨hnew, hprod, hcomp⟩
  · rintro ⟨hnew, hprod, hcomp⟩
    exact ⟨⟨hnew, hprod⟩, hcomp⟩

/-- 第1206条体系读法与字面读法在持有登记证的子域上等价。 -/
theorem art1206_readings_agree_with_certificate (f : NewChemicalPenaltyFacts)
    (hcert : f.hasCertificate = .established) :
    (art1206ViolationSystematic.expected f = .established ↔
      art1206ViolationLiteral.expected f = .established) := by
  rw [art1206_violation_iff, art1206_literal_violation_iff]
  constructor
  · rintro ⟨hnew, hprod, _, hcomp⟩
    exact ⟨hnew, hprod, hcomp⟩
  · rintro ⟨hnew, hprod, hcomp⟩
    exact ⟨hnew, hprod, hcert, hcomp⟩

/-- 第1206条体系读法候选解释（要求已持有登记证），状态未核验。 -/
@[legal_auxiliary "第1206条体系读法候选解释，未进入现行规则集"]
def art1206SystematicCandidate : Interpretation.Candidate NewChemicalPenaltyFacts where
  id := "ecology-code-1206-systematic-certificate-required"
  provisionId := "cn_07_001:1206:1"
  methods := art1206ViolationSystematic.reading.methods
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国生态环境法典第1206条"
             effectiveDate := some 20260815
             scopeNote := art1206ViolationSystematic.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun f => art1206ViolationSystematic.expected f = .established

/-- 第1206条字面读法候选解释（不要求已持有登记证），状态未核验。 -/
@[legal_auxiliary "第1206条字面读法候选解释，未进入现行规则集"]
def art1206LiteralCandidate : Interpretation.Candidate NewChemicalPenaltyFacts where
  id := "ecology-code-1206-literal-no-certificate-required"
  provisionId := "cn_07_001:1206:1"
  methods := art1206ViolationLiteral.reading.methods
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国生态环境法典第1206条"
             effectiveDate := some 20260815
             scopeNote := art1206ViolationLiteral.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun f => art1206ViolationLiteral.expected f = .established

/-- 合成对照事实：无登记证且不按登记证要求，仅用于证明两种读法分歧。 -/
@[legal_auxiliary "合成对照事实，用于呈现第1206条体系读法与字面读法分歧"]
def art1206ReadingCase : NewChemicalPenaltyFacts where
  isNewChemical := .established
  producesOrImports := .established
  hasCertificate := .negated
  compliesWithCertificateRequirements := .negated
  usesNewChemicalToProduceProduct := .negated
  upstreamIsEnterpriseOrInstitution := .negated
  upstreamProducedOrImported := .negated
  upstreamHasCertificate := .negated
  orderToCorrectIssued := .established
  refusesToCorrect := .negated
  seriousCircumstances := .negated
  governmentApproval := .negated

/-- 两项第1206条读法候选均未核验，不进入现行规则集。 -/
theorem art1206_reading_candidates_unverified :
    art1206SystematicCandidate.isCurrent = false ∧
    art1206LiteralCandidate.isCurrent = false := by decide

/-- 第1206条体系读法与字面读法在无登记证且不按证要求的同一情形下分歧：体系读法
不成立，字面读法成立；本模块不擅自择一，待法学复核。 -/
theorem art1206_readings_disagree :
    Interpretation.DisagreeOn (fun _ : NewChemicalPenaltyFacts => True)
      art1206SystematicCandidate.holds art1206LiteralCandidate.holds := by
  refine ⟨art1206ReadingCase, trivial, Or.inr ⟨?_, ?_⟩⟩
  · change art1206ViolationLiteral.expected art1206ReadingCase = .established
    decide
  · intro h
    change art1206ViolationSystematic.expected art1206ReadingCase = .established at h
    have hneg : art1206ViolationSystematic.expected art1206ReadingCase = .negated := by
      decide
    rw [hneg] at h
    cases h

/-- 无登记证时，体系读法下第1206条违法行为不成立。 -/
theorem art1206_no_certificate_no_violation (f : NewChemicalPenaltyFacts)
    (hcert : f.hasCertificate = .negated) :
    art1206Violation f = .negated := by
  unfold art1206Violation newChemicalCertificateViolation
  rw [hcert]
  simp

/-- 第1206条初始处罚触发的充要刻画。 -/
theorem art1206_initial_penalty_iff
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).initialPenaltyTriggered = .established ↔
      (art1206Penalty.expected dept within f).violationEstablished = .established ∧
      art1206AgencyAuthority.expected dept within = .established := by
  rw [art1206Penalty_initial_eq, art1206Penalty_violation_eq]
  change (art1206Violation f).and
      (art1206AgencyAuthority.expected dept within) = .established ↔
    art1206Violation f = .established ∧
      art1206AgencyAuthority.expected dept within = .established
  rw [FactStatus.and_eq_established_iff]

/-- 第1206条拒不改正加重处罚与限制生产、停产整治的触发须同时具备初始处罚触发、
已作出责令改正和拒不改正。 -/
theorem art1206_escalation_iff
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).escalatedPenaltyTriggered = .established ↔
      (art1206Penalty.expected dept within f).initialPenaltyTriggered = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established := by
  rw [art1206Penalty_escalated_eq, art1206Penalty_initial_eq]
  change (art1206InitialTrigger dept within f).and
      (f.orderToCorrectIssued.and f.refusesToCorrect) = .established ↔
    art1206InitialTrigger dept within f = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1206条限制生产、停产整治与拒不改正加重罚款同一触发要件。 -/
theorem art1206_restriction_order_iff
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).restrictionOrderTriggered = .established ↔
      (art1206Penalty.expected dept within f).escalatedPenaltyTriggered = .established := by
  rw [art1206Penalty_restriction_eq, art1206Penalty_escalated_eq]

/-- 第1206条情节严重吊销登记证书的触发须同时具备初始处罚触发和情节严重；不以政府
批准为要件。 -/
theorem art1206_certificate_revocation_iff
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).certificateRevocationTriggered = .established ↔
      (art1206Penalty.expected dept within f).initialPenaltyTriggered = .established ∧
      f.seriousCircumstances = .established := by
  rw [art1206Penalty_revocation_eq, art1206Penalty_initial_eq]
  change (art1206InitialTrigger dept within f).and f.seriousCircumstances = .established ↔
    art1206InitialTrigger dept within f = .established ∧
      f.seriousCircumstances = .established
  rw [FactStatus.and_eq_established_iff]

/-- 第1206条情节严重停业、关闭的触发须同时具备初始处罚触发、情节严重和报经有批准
权的人民政府批准。 -/
theorem art1206_closure_iff
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1206Penalty.expected dept within f).closureOrderTriggered = .established ↔
      (art1206Penalty.expected dept within f).initialPenaltyTriggered = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established := by
  rw [art1206Penalty_closure_eq, art1206Penalty_initial_eq]
  change (art1206InitialTrigger dept within f).and
      (f.seriousCircumstances.and f.governmentApproval) = .established ↔
    art1206InitialTrigger dept within f = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1206条初始档罚款金额区间的精确刻画。 -/
theorem art1206_base_fine_range_iff (n : Nat) :
    art1206BaseFineRange.expected n = true ↔
      20_000_000 ≤ n ∧ n ≤ 100_000_000 := by
  simp [art1206BaseFineRange]

/-- 第1206条初始档罚款区间临界端点：19,999,999分在下限外，20,000,000分与
100,000,000分为闭端点，100,000,001分在上限外。 -/
theorem art1206_base_fine_range_edges :
    art1206BaseFineRange.expected 19_999_999 = false ∧
    art1206BaseFineRange.expected 20_000_000 = true ∧
    art1206BaseFineRange.expected 100_000_000 = true ∧
    art1206BaseFineRange.expected 100_000_001 = false := by
  decide

/-- 第1206条拒不改正加重档罚款金额区间的精确刻画。 -/
theorem art1206_escalated_fine_range_iff (n : Nat) :
    art1206EscalatedFineRange.expected n = true ↔
      100_000_000 ≤ n ∧ n ≤ 200_000_000 := by
  simp [art1206EscalatedFineRange]

/-- 第1206条拒不改正加重档罚款区间临界端点：99,999,999分在下限外，100,000,000分与
200,000,000分为闭端点，200,000,001分在上限外。 -/
theorem art1206_escalated_fine_range_edges :
    art1206EscalatedFineRange.expected 99_999_999 = false ∧
    art1206EscalatedFineRange.expected 100_000_000 = true ∧
    art1206EscalatedFineRange.expected 200_000_000 = true ∧
    art1206EscalatedFineRange.expected 200_000_001 = false := by
  decide

/-- 第1206条两档罚款区间在100,000,000分（100万元）相接且仅在该点重叠，不存在档间
断崖或空档。 -/
theorem art1206_fine_ranges_touch :
    art1206BaseFineRange.expected 100_000_000 = true ∧
    art1206EscalatedFineRange.expected 100_000_000 = true ∧
    (∀ n : Nat,
      art1206BaseFineRange.expected n = true →
      art1206EscalatedFineRange.expected n = true →
      n = 100_000_000) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hb he
  simp [art1206BaseFineRange, art1206EscalatedFineRange] at hb he
  omega

/-- 第1206条情节严重时吊销登记证书不以政府批准为要件；政府批准未成立时停业、关闭
不成立，但吊销登记证书仍可成立。 -/
theorem art1206_revocation_independent_of_government_approval
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (hinit : (art1206Penalty.expected dept within f).initialPenaltyTriggered = .established)
    (hserious : f.seriousCircumstances = .established)
    (happroval : f.governmentApproval = .negated) :
    (art1206Penalty.expected dept within f).certificateRevocationTriggered = .established ∧
    (art1206Penalty.expected dept within f).closureOrderTriggered = .negated := by
  have hinit' : art1206InitialTrigger dept within f = .established := by
    rw [art1206Penalty_initial_eq] at hinit
    exact hinit
  have hrev : art1206RevocationTrigger dept within f = .established := by
    unfold art1206RevocationTrigger
    rw [hinit', hserious]
    rfl
  have hclose : art1206ClosureTrigger dept within f = .negated := by
    unfold art1206ClosureTrigger
    have hpair : f.seriousCircumstances.and f.governmentApproval = .negated := by
      rw [hserious, happroval]
      rfl
    rw [hpair]
    simp
  rw [art1206Penalty_revocation_eq, art1206Penalty_closure_eq]
  exact ⟨hrev, hclose⟩

/-- 未作出责令改正或者未拒不改正时，第1206条拒不改正加重处罚与限制生产、停产整治
触发均不成立。 -/
theorem art1206_escalation_requires_order_and_refusal
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (h : f.orderToCorrectIssued = .negated ∨ f.refusesToCorrect = .negated) :
    (art1206Penalty.expected dept within f).escalatedPenaltyTriggered = .negated ∧
    (art1206Penalty.expected dept within f).restrictionOrderTriggered = .negated := by
  have hpair : f.orderToCorrectIssued.and f.refusesToCorrect = .negated := by
    rcases h with h | h <;> simp [h]
  have hes : art1206EscalationTrigger dept within f = .negated := by
    unfold art1206EscalationTrigger
    rw [hpair]
    simp
  rw [art1206Penalty_escalated_eq, art1206Penalty_restriction_eq]
  exact ⟨hes, hes⟩

/-- 政府批准未成立时，第1206条停业、关闭触发不成立。 -/
theorem art1206_closure_requires_approval
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (h : f.governmentApproval = .negated) :
    (art1206Penalty.expected dept within f).closureOrderTriggered = .negated := by
  have hpair : f.seriousCircumstances.and f.governmentApproval = .negated := by
    rw [h]
    simp
  rw [art1206Penalty_closure_eq]
  unfold art1206ClosureTrigger
  rw [hpair]
  simp

/-- 第1206条实施机关权限未核定时，即使体系读法违法行为成立，初始处罚触发也保持
未定，且不得推定加重处罚、吊销登记证书或停业关闭。 -/
theorem art1206_unknown_authority_keeps_initial_undetermined
    (dept : Option Authority1206) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (hv : (art1206Penalty.expected dept within f).violationEstablished = .established)
    (ha : art1206AgencyAuthority.expected dept within = .undetermined) :
    (art1206Penalty.expected dept within f).initialPenaltyTriggered = .undetermined ∧
    (art1206Penalty.expected dept within f).escalatedPenaltyTriggered ≠ .established ∧
    (art1206Penalty.expected dept within f).certificateRevocationTriggered ≠ .established ∧
    (art1206Penalty.expected dept within f).closureOrderTriggered ≠ .established := by
  have hv' : art1206Violation f = .established := by
    rw [art1206Penalty_violation_eq] at hv
    exact hv
  have hinit : art1206InitialTrigger dept within f = .undetermined := by
    unfold art1206InitialTrigger
    rw [hv', ha]
    rfl
  rw [art1206Penalty_initial_eq, art1206Penalty_escalated_eq,
      art1206Penalty_revocation_eq, art1206Penalty_closure_eq]
  refine ⟨hinit, ?_, ?_, ?_⟩
  · intro h
    unfold art1206EscalationTrigger at h
    rw [hinit] at h
    exact (FactStatus.and_undetermined_not_established
      (f.orderToCorrectIssued.and f.refusesToCorrect)).2 h
  · intro h
    unfold art1206RevocationTrigger at h
    rw [hinit] at h
    exact (FactStatus.and_undetermined_not_established f.seriousCircumstances).2 h
  · intro h
    unfold art1206ClosureTrigger at h
    rw [hinit] at h
    exact (FactStatus.and_undetermined_not_established
      (f.seriousCircumstances.and f.governmentApproval)).2 h

/-! ## 第1207条：无登记证生产、进口及下游使用无证产品的行政处罚 -/

@[legal_source] def art1207 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1207, "1"⟩
  quotation := "违反本法规定，无新化学物质环境管理登记证，生产、进口新化学物质，或者使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品的，由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工责令改正，处二十万元以上一百万元以下的罚款；拒不改正的，处一百万元以上二百万元以下的罚款，责令限制生产、停产整治；情节严重的，报经有批准权的人民政府批准，责令停业、关闭。"

/-- 第1207条明列的行政处罚实施主管部门。与第1205条相同，第二类部门包含“使用”
监督管理职责；与第1206条仅列生产、进口监督管理职责不同。 -/
@[legal_model, legal_non_action] inductive Authority1207 where
  | ecology
  | otherChemicalDepartment
  deriving DecidableEq, Repr

@[legal_model] def art1207Authorities :
    LegalModel (List Authority1207) :=
  ⟨{ source := art1207
     methods := [.literal]
     conclusion := "第1207条明列两类处罚实施主体：生态环境主管部门，以及其他负有化学物质生产、进口、使用监督管理职责的部门。"
     scopeNote := "仅登记第1207条明列的两类处罚实施主体；条文未设“等”字，未列部门不落入本条明文列举范围。具体机关层级、职责分工与管辖由外部核定。"
     externalFacts := ["具体机关是否属于第1207条明列两类之一，以及所核事项是否属于其职责分工范围。"] },
   [.ecology, .otherChemicalDepartment]⟩

@[legal_model] def art1207AuthorityTerms :
    LegalModel.EnumerationMapping art1207Authorities where
  entries := [("生态环境主管部门", [.ecology]),
    ("其他负有化学物质生产、进口、使用监督管理职责的部门", [.otherChemicalDepartment])]

/-- 第1207条明列两类处罚实施主体构成闭合集合。 -/
theorem art1207_authorities_cover (d : Authority1207) :
    d ∈ art1207Authorities.expected := by
  cases d <;> decide

/-- 第1207条处罚实施权限：属于两类明列主管部门之一且“按照职责分工”事实成立时
权限成立；不属两类之一时在本条下为否定。 -/
@[legal_model] def art1207AgencyAuthority :
    LegalModel (Option Authority1207 → FactStatus → FactStatus) :=
  ⟨{ source := art1207
     methods := [.literal]
     conclusion := "第1207条处罚由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工实施；属于两类之一且职责分工事实成立时权限成立，不属两类之一时在本条下无处罚实施权限。"
     scopeNote := "仅核对第1207条明列处罚实施主体的权限；具体机关层级、职责分工内容、跨部门管辖由外部核定；“按照职责分工”不要求两类部门共同作出同一决定；不判断实际是否已作出处罚决定。"
     externalFacts := ["具体机关是否为第1207条明列两类之一；所核事项是否属于其职责分工范围。"] },
   fun dept withinDutyDivision =>
     match dept with
     | none => .negated
     | some _ => withinDutyDivision⟩

/-- 第1207条处罚实施权限的成立与否定条件。 -/
theorem art1207_agency_authority_iff (dept : Option Authority1207)
    (withinDutyDivision : FactStatus) :
    (art1207AgencyAuthority.expected dept withinDutyDivision = .established ↔
      ∃ d : Authority1207, dept = some d ∧
        withinDutyDivision = .established) ∧
    (art1207AgencyAuthority.expected dept withinDutyDivision = .negated ↔
      dept = none ∨ withinDutyDivision = .negated) := by
  cases dept with
  | none => simp [art1207AgencyAuthority]
  | some d => cases withinDutyDivision <;> simp [art1207AgencyAuthority]

/-- 第1207条第一句无证生产、进口分支。 -/
@[legal_model] def art1207OwnSupplyViolation (f : NewChemicalPenaltyFacts) : FactStatus :=
  newChemicalNoCertificateViolation f.isNewChemical f.producesOrImports f.hasCertificate

/-- 第1207条第二句下游使用无证企业事业单位产品分支。 -/
@[legal_model] def art1207DownstreamViolation (f : NewChemicalPenaltyFacts) : FactStatus :=
  newChemicalDownstreamViolation f.isNewChemical f.usesNewChemicalToProduceProduct
    f.upstreamIsEnterpriseOrInstitution f.upstreamProducedOrImported
    f.upstreamHasCertificate

/-- 第1207条违法行为为第一句分支与第二句分支的析取。 -/
@[legal_model] def art1207Violation (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1207OwnSupplyViolation f).or (art1207DownstreamViolation f)

/-- 第1207条初始处罚触发：违法行为成立且实施机关在本条职权范围内。 -/
@[legal_model] def art1207InitialTrigger
    (dept : Option Authority1207) (within : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1207Violation f).and
    (art1207AgencyAuthority.expected dept within)

/-- 第1207条拒不改正加重触发：初始处罚触发、已作出责令改正在先且拒不改正。 -/
@[legal_model] def art1207EscalationTrigger
    (dept : Option Authority1207) (within : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1207InitialTrigger dept within f).and
    (f.orderToCorrectIssued.and f.refusesToCorrect)

/-- 第1207条情节严重停业、关闭触发：初始处罚触发、情节严重且报经有批准权的人民
政府批准。本条无吊销登记证书规定。 -/
@[legal_model] def art1207ClosureTrigger
    (dept : Option Authority1207) (within : FactStatus)
    (f : NewChemicalPenaltyFacts) : FactStatus :=
  (art1207InitialTrigger dept within f).and
    (f.seriousCircumstances.and f.governmentApproval)

@[legal_model] structure Art1207Outcome where
  /-- 第1207条第一句无证生产、进口分支是否成立。 -/
  ownSupplyViolation : FactStatus
  /-- 第1207条第二句下游使用无证产品分支是否成立。 -/
  downstreamUseViolation : FactStatus
  /-- 第1207条违法行为本体（两分支析取）是否成立。 -/
  violationEstablished : FactStatus
  /-- 初始处罚（责令改正与二十万元以上一百万元以下罚款档）触发状态。 -/
  initialPenaltyTriggered : FactStatus
  /-- 拒不改正加重处罚（一百万元以上二百万元以下罚款档）触发状态。 -/
  escalatedPenaltyTriggered : FactStatus
  /-- 责令限制生产、停产整治触发状态。 -/
  restrictionOrderTriggered : FactStatus
  /-- 情节严重停业、关闭触发状态。 -/
  closureOrderTriggered : FactStatus

/-- 第1207条：无新化学物质环境管理登记证，生产、进口新化学物质，或者使用无登记证
的企业事业单位生产、进口的新化学物质生产产品的，由生态环境主管部门或者其他负有
化学物质生产、进口、使用监督管理职责的部门按照职责分工责令改正，处二十万元以上
一百万元以下罚款；拒不改正的，处一百万元以上二百万元以下罚款，责令限制生产、停产
整治；情节严重的，报经有批准权的人民政府批准，责令停业、关闭。 -/
@[legal_model] def art1207Penalty :
    LegalModel (Option Authority1207 → FactStatus → NewChemicalPenaltyFacts →
      Art1207Outcome) :=
  ⟨{ source := art1207
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 651, "1"⟩,
         "禁止无新化学物质环境管理登记证或者不按照新化学物质环境管理登记证的要求生产、进口新化学物质。禁止使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品。"⟩,
        .relatedProvision,
        "第1207条对应第651条第1句“无新化学物质环境管理登记证，生产、进口新化学物质”及第2句“使用无新化学物质环境管理登记证的企业事业单位生产、进口的新化学物质生产产品”的罚则；第1206条对应不按登记证要求生产的罚则。第2句不以下游使用者自身持有登记证或具有企业事业单位身份为要件。"⟩]
     conclusion := "第1207条对无登记证生产、进口新化学物质，或者使用无登记证的企业事业单位生产、进口的新化学物质生产产品的，由生态环境主管部门或者其他负有化学物质生产、进口、使用监督管理职责的部门按照职责分工责令改正，处二十万元以上一百万元以下罚款；拒不改正的，处一百万元以上二百万元以下罚款并责令限制生产、停产整治；情节严重的，报经有批准权的人民政府批准后责令停业、关闭。"
     scopeNote := "仅核对第1207条的违法行为两分支、处罚实施权限、法定分档触发及罚款幅度。对象是否属于新化学物质、是否持证、上游是否符合企业事业单位及生产进口与持证事实、机关类别与职责分工、责令改正与拒不改正、情节严重及政府批准均由外部核定。本条未规定吊销登记证书；不判断从轻减轻、听证复议诉讼、罚款累计折抵或其他法律责任。"
     assumptions := ["“违反本法规定”由第651条两类禁止及本条两分支要件具体化，不另设抽象独立事实；第1207条不新设私人禁令，而是对违反第651条禁止的行为设定罚则。", "罚款金额以整数分（Nat）表示，1元 = 100分；“以上”“以下”包含本数。", "“拒不改正”以已依法作出责令改正在先为前提，分别核定责令改正与拒不改正两项事实。"]
     externalFacts := ["对象是否属于新化学物质；是否生产、进口新化学物质；是否持有登记证；是否使用新化学物质生产产品；上游是否为企业事业单位、是否生产或进口该物质以及是否持有登记证；实施机关是否属于第1207条两类明列主管部门及其职责分工；是否已作出责令改正；是否拒不改正；情节是否严重；是否报经有批准权的人民政府批准。"] },
   fun dept within f =>
     let own := art1207OwnSupplyViolation f
     let downstream := art1207DownstreamViolation f
     let violation := art1207Violation f
     let initial := art1207InitialTrigger dept within f
     let escalated := art1207EscalationTrigger dept within f
     ⟨own, downstream, violation, initial, escalated, escalated,
       art1207ClosureTrigger dept within f⟩⟩

private theorem art1207Penalty_own_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).ownSupplyViolation =
      art1207OwnSupplyViolation f := by
  simp [art1207Penalty]

private theorem art1207Penalty_violation_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).violationEstablished =
      art1207Violation f := by
  simp [art1207Penalty]

private theorem art1207Penalty_initial_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).initialPenaltyTriggered =
      art1207InitialTrigger dept within f := by
  simp [art1207Penalty]

private theorem art1207Penalty_escalated_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).escalatedPenaltyTriggered =
      art1207EscalationTrigger dept within f := by
  simp [art1207Penalty]

private theorem art1207Penalty_restriction_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).restrictionOrderTriggered =
      art1207EscalationTrigger dept within f := by
  simp [art1207Penalty]

private theorem art1207Penalty_closure_eq
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).closureOrderTriggered =
      art1207ClosureTrigger dept within f := by
  simp [art1207Penalty]

/-- 第1207条初始档与拒不改正加重档罚款区间模型，均含两端。 -/
@[legal_model] def art1207BaseFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1207
     methods := [.literal]
     conclusion := "第1207条初始处罚档罚款为二十万元以上一百万元以下；按整数分计，区间为 20000000 分以上 100000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1207条初始档法定区间；以违法行为成立且机关权限成立为适用前提，是否实际处罚、裁量金额及其他责任另核。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (20_000_000 ≤ amountFen ∧ amountFen ≤ 100_000_000)⟩

@[legal_model] def art1207EscalatedFineRange : LegalModel (Nat → Bool) :=
  ⟨{ source := art1207
     methods := [.literal]
     conclusion := "第1207条拒不改正加重档罚款为一百万元以上二百万元以下；按整数分计，区间为 100000000 分以上 200000000 分以下，含两端。"
     scopeNote := "仅检验拟处罚款金额是否落入第1207条拒不改正加重档法定区间；以拒不改正分档触发为适用前提，不判断是否与初始档并罚或折抵。"
     assumptions := ["1元 = 100分，1万元 = 1,000,000分；“以上”“以下”包含本数。"]
     externalFacts := ["拟处罚款金额（整数分）。"] },
   fun amountFen => decide (100_000_000 ≤ amountFen ∧ amountFen ≤ 200_000_000)⟩

/-- 第1207条第一句无证生产、进口分支的充要刻画。 -/
theorem art1207_own_supply_violation_iff (f : NewChemicalPenaltyFacts) :
    art1207OwnSupplyViolation f = .established ↔
      f.isNewChemical = .established ∧
      f.producesOrImports = .established ∧
      f.hasCertificate = .negated := by
  change newChemicalNoCertificateViolation
      f.isNewChemical f.producesOrImports f.hasCertificate = .established ↔ _
  unfold newChemicalNoCertificateViolation
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]
  constructor
  · rintro ⟨⟨hnew, hprod⟩, hcert⟩
    exact ⟨hnew, hprod, hcert⟩
  · rintro ⟨hnew, hprod, hcert⟩
    exact ⟨⟨hnew, hprod⟩, hcert⟩

/-- 第1207条第二句下游使用无证产品分支的充要刻画。 -/
theorem art1207_downstream_use_violation_iff (f : NewChemicalPenaltyFacts) :
    art1207DownstreamViolation f = .established ↔
      f.isNewChemical = .established ∧
      f.usesNewChemicalToProduceProduct = .established ∧
      f.upstreamIsEnterpriseOrInstitution = .established ∧
      f.upstreamProducedOrImported = .established ∧
      f.upstreamHasCertificate = .negated := by
  change newChemicalDownstreamViolation f.isNewChemical
      f.usesNewChemicalToProduceProduct f.upstreamIsEnterpriseOrInstitution
      f.upstreamProducedOrImported f.upstreamHasCertificate = .established ↔ _
  unfold newChemicalDownstreamViolation
  simp only [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    and_assoc]

/-- 第1207条违法行为本体（两分支析取）的充要刻画。 -/
theorem art1207_violation_iff (f : NewChemicalPenaltyFacts) :
    art1207Violation f = .established ↔
      (f.isNewChemical = .established ∧
        f.producesOrImports = .established ∧
        f.hasCertificate = .negated) ∨
      (f.isNewChemical = .established ∧
        f.usesNewChemicalToProduceProduct = .established ∧
        f.upstreamIsEnterpriseOrInstitution = .established ∧
        f.upstreamProducedOrImported = .established ∧
        f.upstreamHasCertificate = .negated) := by
  change (art1207OwnSupplyViolation f).or
      (art1207DownstreamViolation f) = .established ↔ _
  rw [fs_or_eq_established_iff, art1207_own_supply_violation_iff,
      art1207_downstream_use_violation_iff]

/-- 第1207条初始处罚触发的充要刻画。 -/
theorem art1207_initial_penalty_iff
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).initialPenaltyTriggered = .established ↔
      (art1207Penalty.expected dept within f).violationEstablished = .established ∧
      art1207AgencyAuthority.expected dept within = .established := by
  rw [art1207Penalty_initial_eq, art1207Penalty_violation_eq]
  change (art1207Violation f).and
      (art1207AgencyAuthority.expected dept within) = .established ↔
    art1207Violation f = .established ∧
      art1207AgencyAuthority.expected dept within = .established
  rw [FactStatus.and_eq_established_iff]

/-- 第1207条拒不改正加重处罚与限制生产、停产整治的触发须同时具备初始处罚触发、
已作出责令改正和拒不改正。 -/
theorem art1207_escalation_iff
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).escalatedPenaltyTriggered = .established ↔
      (art1207Penalty.expected dept within f).initialPenaltyTriggered = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established := by
  rw [art1207Penalty_escalated_eq, art1207Penalty_initial_eq]
  change (art1207InitialTrigger dept within f).and
      (f.orderToCorrectIssued.and f.refusesToCorrect) = .established ↔
    art1207InitialTrigger dept within f = .established ∧
      f.orderToCorrectIssued = .established ∧
      f.refusesToCorrect = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1207条限制生产、停产整治与拒不改正加重罚款同一触发要件。 -/
theorem art1207_restriction_order_iff
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).restrictionOrderTriggered = .established ↔
      (art1207Penalty.expected dept within f).escalatedPenaltyTriggered = .established := by
  rw [art1207Penalty_restriction_eq, art1207Penalty_escalated_eq]

/-- 第1207条情节严重停业、关闭的触发须同时具备初始处罚触发、情节严重和报经有批准
权的人民政府批准。 -/
theorem art1207_closure_iff
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts) :
    (art1207Penalty.expected dept within f).closureOrderTriggered = .established ↔
      (art1207Penalty.expected dept within f).initialPenaltyTriggered = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established := by
  rw [art1207Penalty_closure_eq, art1207Penalty_initial_eq]
  change (art1207InitialTrigger dept within f).and
      (f.seriousCircumstances.and f.governmentApproval) = .established ↔
    art1207InitialTrigger dept within f = .established ∧
      f.seriousCircumstances = .established ∧
      f.governmentApproval = .established
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]

/-- 第1207条初始档罚款金额区间的精确刻画。 -/
theorem art1207_base_fine_range_iff (n : Nat) :
    art1207BaseFineRange.expected n = true ↔
      20_000_000 ≤ n ∧ n ≤ 100_000_000 := by
  simp [art1207BaseFineRange]

/-- 第1207条初始档罚款区间临界端点：19,999,999分在下限外，20,000,000分与
100,000,000分为闭端点，100,000,001分在上限外。 -/
theorem art1207_base_fine_range_edges :
    art1207BaseFineRange.expected 19_999_999 = false ∧
    art1207BaseFineRange.expected 20_000_000 = true ∧
    art1207BaseFineRange.expected 100_000_000 = true ∧
    art1207BaseFineRange.expected 100_000_001 = false := by
  decide

/-- 第1207条拒不改正加重档罚款金额区间的精确刻画。 -/
theorem art1207_escalated_fine_range_iff (n : Nat) :
    art1207EscalatedFineRange.expected n = true ↔
      100_000_000 ≤ n ∧ n ≤ 200_000_000 := by
  simp [art1207EscalatedFineRange]

/-- 第1207条拒不改正加重档罚款区间临界端点：99,999,999分在下限外，100,000,000分与
200,000,000分为闭端点，200,000,001分在上限外。 -/
theorem art1207_escalated_fine_range_edges :
    art1207EscalatedFineRange.expected 99_999_999 = false ∧
    art1207EscalatedFineRange.expected 100_000_000 = true ∧
    art1207EscalatedFineRange.expected 200_000_000 = true ∧
    art1207EscalatedFineRange.expected 200_000_001 = false := by
  decide

/-- 第1207条两档罚款区间在100,000,000分（100万元）相接且仅在该点重叠，不存在档间
断崖或空档。 -/
theorem art1207_fine_ranges_touch :
    art1207BaseFineRange.expected 100_000_000 = true ∧
    art1207EscalatedFineRange.expected 100_000_000 = true ∧
    (∀ n : Nat,
      art1207BaseFineRange.expected n = true →
      art1207EscalatedFineRange.expected n = true →
      n = 100_000_000) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hb he
  simp [art1207BaseFineRange, art1207EscalatedFineRange] at hb he
  omega

/-- 行为人已持有登记证时，第1207条第一句无证生产、进口分支不成立。 -/
theorem art1207_certified_actor_no_own_supply_violation
    (f : NewChemicalPenaltyFacts) (hcert : f.hasCertificate = .established) :
    art1207OwnSupplyViolation f = .negated := by
  unfold art1207OwnSupplyViolation newChemicalNoCertificateViolation
  rw [hcert]
  simp

/-- 上游企业事业单位持有登记证时，第1207条第二句下游使用无证产品分支不成立。 -/
theorem art1207_upstream_licensed_no_downstream_violation
    (f : NewChemicalPenaltyFacts) (hcert : f.upstreamHasCertificate = .established) :
    art1207DownstreamViolation f = .negated := by
  unfold art1207DownstreamViolation newChemicalDownstreamViolation
  rw [hcert]
  simp

/-- 未作出责令改正或者未拒不改正时，第1207条拒不改正加重处罚与限制生产、停产整治
触发均不成立。 -/
theorem art1207_escalation_requires_order_and_refusal
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (h : f.orderToCorrectIssued = .negated ∨ f.refusesToCorrect = .negated) :
    (art1207Penalty.expected dept within f).escalatedPenaltyTriggered = .negated ∧
    (art1207Penalty.expected dept within f).restrictionOrderTriggered = .negated := by
  have hpair : f.orderToCorrectIssued.and f.refusesToCorrect = .negated := by
    rcases h with h | h <;> simp [h]
  have hes : art1207EscalationTrigger dept within f = .negated := by
    unfold art1207EscalationTrigger
    rw [hpair]
    simp
  rw [art1207Penalty_escalated_eq, art1207Penalty_restriction_eq]
  exact ⟨hes, hes⟩

/-- 政府批准未成立时，第1207条停业、关闭触发不成立。 -/
theorem art1207_closure_requires_approval
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (h : f.governmentApproval = .negated) :
    (art1207Penalty.expected dept within f).closureOrderTriggered = .negated := by
  have hpair : f.seriousCircumstances.and f.governmentApproval = .negated := by
    rw [h]
    simp
  rw [art1207Penalty_closure_eq]
  unfold art1207ClosureTrigger
  rw [hpair]
  simp

/-- 第1207条实施机关权限未核定时，即使违法行为成立，初始处罚触发也保持未定，且不得
推定加重处罚或停业关闭。 -/
theorem art1207_unknown_authority_keeps_initial_undetermined
    (dept : Option Authority1207) (within : FactStatus) (f : NewChemicalPenaltyFacts)
    (hv : (art1207Penalty.expected dept within f).violationEstablished = .established)
    (ha : art1207AgencyAuthority.expected dept within = .undetermined) :
    (art1207Penalty.expected dept within f).initialPenaltyTriggered = .undetermined ∧
    (art1207Penalty.expected dept within f).escalatedPenaltyTriggered ≠ .established ∧
    (art1207Penalty.expected dept within f).closureOrderTriggered ≠ .established := by
  have hv' : art1207Violation f = .established := by
    rw [art1207Penalty_violation_eq] at hv
    exact hv
  have hinit : art1207InitialTrigger dept within f = .undetermined := by
    unfold art1207InitialTrigger
    rw [hv', ha]
    rfl
  rw [art1207Penalty_initial_eq, art1207Penalty_escalated_eq,
      art1207Penalty_closure_eq]
  refine ⟨hinit, ?_, ?_⟩
  · intro h
    unfold art1207EscalationTrigger at h
    rw [hinit] at h
    exact (FactStatus.and_undetermined_not_established
      (f.orderToCorrectIssued.and f.refusesToCorrect)).2 h
  · intro h
    unfold art1207ClosureTrigger at h
    rw [hinit] at h
    exact (FactStatus.and_undetermined_not_established
      (f.seriousCircumstances.and f.governmentApproval)).2 h

/-! ## 第1206条与第1207条持证边界对照 -/

/-- 同一新化学物质事实下，第1206条体系读法与第1207条第一句按持证状态分流：已持证
且不按证要求时，第1206条违法行为成立、第1207条第一句分支不成立；无登记证时，
第1206条体系读法违法行为不成立、第1207条第一句分支成立。该对照以第1206条体系
读法为前提，字面读法下的分歧已由 `art1206_readings_disagree` 单独呈现。 -/
theorem art1206_1207_certificate_boundary
    (f : NewChemicalPenaltyFacts)
    (dept6 : Option Authority1206) (within6 : FactStatus)
    (dept7 : Option Authority1207) (within7 : FactStatus)
    (hnew : f.isNewChemical = .established)
    (hprod : f.producesOrImports = .established)
    (hcomp : f.compliesWithCertificateRequirements = .negated)
    (hauth6 : art1206AgencyAuthority.expected dept6 within6 = .established)
    (hauth7 : art1207AgencyAuthority.expected dept7 within7 = .established) :
    ((f.hasCertificate = .established →
        (art1206Penalty.expected dept6 within6 f).violationEstablished = .established ∧
        (art1206Penalty.expected dept6 within6 f).initialPenaltyTriggered = .established ∧
        (art1207Penalty.expected dept7 within7 f).ownSupplyViolation = .negated) ∧
      (f.hasCertificate = .negated →
        (art1206Penalty.expected dept6 within6 f).violationEstablished = .negated ∧
        (art1206Penalty.expected dept6 within6 f).initialPenaltyTriggered = .negated ∧
        (art1207Penalty.expected dept7 within7 f).ownSupplyViolation = .established ∧
        (art1207Penalty.expected dept7 within7 f).initialPenaltyTriggered = .established)) := by
  rw [art1206Penalty_violation_eq, art1206Penalty_initial_eq,
      art1207Penalty_own_eq, art1207Penalty_initial_eq]
  constructor
  · intro hcert
    have h1206 : art1206Violation f = .established := by
      unfold art1206Violation newChemicalCertificateViolation
      rw [hnew, hprod, hcert, hcomp]
      decide
    have h1207 : art1207OwnSupplyViolation f = .negated := by
      unfold art1207OwnSupplyViolation newChemicalNoCertificateViolation
      rw [hcert]
      simp
    have hinit6 : art1206InitialTrigger dept6 within6 f = .established := by
      unfold art1206InitialTrigger
      rw [h1206, hauth6]
      rfl
    exact ⟨h1206, hinit6, h1207⟩
  · intro hcert
    have h1206 : art1206Violation f = .negated :=
      art1206_no_certificate_no_violation f hcert
    have h1207 : art1207OwnSupplyViolation f = .established := by
      unfold art1207OwnSupplyViolation newChemicalNoCertificateViolation
      rw [hnew, hprod, hcert]
      decide
    have hinit6 : art1206InitialTrigger dept6 within6 f = .negated := by
      unfold art1206InitialTrigger
      rw [h1206]
      simp
    have hinit7 : art1207InitialTrigger dept7 within7 f = .established := by
      unfold art1207InitialTrigger
      have hviol : art1207Violation f = .established := by
        unfold art1207Violation
        rw [h1207]
        rfl
      rw [hviol, hauth7]
      rfl
    exact ⟨h1206, hinit6, h1207, hinit7⟩

/-! ## 法源锚点与候选生效日期静态核验（非独立法律规则） -/

-- 三条主法源与相邻支持法源的条号锚点固定，防止条号漂移而不改变引文。
example : art1205.provision.article = ArticleId.ordinary 1205 := rfl
example : art1206.provision.article = ArticleId.ordinary 1206 := rfl
example : art1207.provision.article = ArticleId.ordinary 1207 := rfl
example :
    (art1205Penalty.reading.supporting.map (fun s => s.source.provision.article)) =
      [ArticleId.ordinary 649] := rfl
example :
    (art1206ViolationSystematic.reading.supporting.map
      (fun s => s.source.provision.article)) = [ArticleId.ordinary 651] := rfl
example :
    (art1206Penalty.reading.supporting.map (fun s => s.source.provision.article)) =
      [ArticleId.ordinary 651] := rfl
example :
    (art1207Penalty.reading.supporting.map (fun s => s.source.provision.article)) =
      [ArticleId.ordinary 651] := rfl
example : art1206SystematicCandidate.basis.effectiveDate = some 20260815 := rfl
example : art1206LiteralCandidate.basis.effectiveDate = some 20260815 := rfl

end CnLaw.Semantics.Ecology.EcologicalCode.ChemicalSubstancesSupp
