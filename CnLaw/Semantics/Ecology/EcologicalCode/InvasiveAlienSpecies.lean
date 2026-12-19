import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》· 外来入侵物种防控核心规则（第843–852条）

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 施行。逐条原文锚定
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的
`法律/生态环境法典/第0843条.md` 至 `第0852条.md`，并与仓内骨架
`CnLawNational/S/Ecology/S001/Part007.lean` 的条、款编号核对。

阅读导航：
- 第843条：外来入侵物种定义（境外传入、定殖、威胁或者危害、影响生态环境、
  损害农林牧渔业可持续发展和生物多样性）；
- 第844条第2款：违反生物安全法、野生动物保护法等法律法规的规定，擅自引进、
  释放或者丢弃外来物种的禁止；
- 第848条第1款：因品种培育等特殊需要从境外引进所列外来物种的进口审批与
  检疫审批义务；
- 第848条第2款：首次引进的风险分析、风险评估报告提交义务及审批部门审查评估；
- 第851条第2款：输入动物、动物产品、植物种子苗木及其他繁殖材料的事先申请与
  检疫审批；
- 第851条第3款：进境口岸检疫、未经海关同意不得卸离运输工具、动植物隔离检疫；
- 第851条第4款：输入动物与输入植物、动植物产品和其他检疫物的进境许可条件；
- 第852条第2款：县级以上地方人民政府有关部门制定并组织实施防控治理方案。

建模口径：事实未核定一律使用 `FactStatus.undetermined`，不推定为已成立也不
推定为已否定；转致《中华人民共和国生物安全法》《中华人民共和国野生动物保护法》
《中华人民共和国进出境动植物检疫法》等法律法规的实体判断，以及名录、职责范围、
“特殊需要”“首次引进”“擅自”“及时”“潜在影响”等开放概念，均作为外部核定事实
输入，不自行替被转致法律作实体判断，不增设数值阈值。第843条定义不附加入侵
物种名录条件；第844条第2款不是对一切引进、释放、丢弃外来物种的绝对禁止。
第845–847条、第849–850条、第851条第1款及第852条第1款的组织、监测、名录、
应急与策略制定等条款，本批未展开。公开定理分别对应同题 coverage 分片记录。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.InvasiveAlienSpecies
open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 共用三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑取反成立为否定的等价式，与具体法条及事实内容无关"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定的等价式，与具体法条及事实内容无关"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取为成立的等价式，与具体法条及事实内容无关"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第843条：外来入侵物种定义 -/

@[legal_source] def art843 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 843, "1"⟩
  quotation := "本法所称外来入侵物种，是指境外传入定殖并对生态系统、物种及其栖息生长环境带来威胁或者危害，影响我国生态环境，损害农林牧渔业可持续发展和生物多样性的外来物种。"

/-- 第843条定义的六项外在特征分别核定：境外传入、定殖、对生态系统、物种及其
栖息生长环境带来威胁或者危害（威胁与危害二选一）、影响我国生态环境、损害农林
牧渔业可持续发展和生物多样性。各分句按合取建模，不以名录列入为构成要件。 -/
@[legal_model] structure InvasiveSpeciesFacts where
  /-- 物种系从境外传入。 -/
  introducedFromAbroad : FactStatus
  /-- 已在传入地定殖。 -/
  established : FactStatus
  /-- 对生态系统、物种及其栖息生长环境带来威胁。 -/
  threatens : FactStatus
  /-- 对生态系统、物种及其栖息生长环境带来危害。 -/
  harms : FactStatus
  /-- 影响我国生态环境。 -/
  affectsEcologicalEnvironment : FactStatus
  /-- 损害农林牧渔业可持续发展和生物多样性。 -/
  harmsSustainabilityAndBiodiversity : FactStatus

/-- 第843条定义的合取结构：“威胁或者危害”为择一要件，其余特征并列。 -/
@[legal_auxiliary "第843条定义的合取计算，供法源绑定模型实际求值使用"]
private def invasiveSpeciesStatus (f : InvasiveSpeciesFacts) : FactStatus :=
  f.introducedFromAbroad.and (f.established.and ((f.threatens.or f.harms).and
    (f.affectsEcologicalEnvironment.and f.harmsSustainabilityAndBiodiversity)))

@[legal_model] def invasiveSpecies : LegalModel (InvasiveSpeciesFacts → FactStatus) :=
  ⟨{ source := art843
     methods := [.literal]
     conclusion := "第843条以外来物种具备境外传入、定殖、对生态系统、物种及其栖息生长环境带来威胁或者危害、影响我国生态环境并损害农林牧渔业可持续发展和生物多样性为外来入侵物种的构成要件。"
     scopeNote := "仅判断某一外来物种是否落入第843条定义；不要求列入第846条外来入侵物种名录，也不把实际已发生损害作为唯一前提（存在威胁亦可）。各分句是否均为累积要件以及“影响”“损害”的证明程度，已作为解释点留待法学复核。"
     externalFacts := ["物种是否从境外传入、是否已定殖、是否对所列对象带来威胁或者危害、是否影响我国生态环境、是否损害农林牧渔业可持续发展和生物多样性；具体物种鉴定与举证标准由外部核定。"] },
   invasiveSpeciesStatus⟩

theorem invasive_iff (f : InvasiveSpeciesFacts) :
    invasiveSpecies.expected f = .established ↔
      f.introducedFromAbroad = .established ∧ f.established = .established ∧
      (f.threatens = .established ∨ f.harms = .established) ∧
      f.affectsEcologicalEnvironment = .established ∧
      f.harmsSustainabilityAndBiodiversity = .established := by
  change invasiveSpeciesStatus f = .established ↔ _
  simp only [invasiveSpeciesStatus, FactStatus.and_eq_established_iff, or_eq_established_iff]

theorem invasive_negated_iff (f : InvasiveSpeciesFacts) :
    invasiveSpecies.expected f = .negated ↔
      f.introducedFromAbroad = .negated ∨ f.established = .negated ∨
      ((f.threatens = .negated ∧ f.harms = .negated) ∨
        (f.affectsEcologicalEnvironment = .negated ∨
          f.harmsSustainabilityAndBiodiversity = .negated)) := by
  change invasiveSpeciesStatus f = .negated ↔ _
  simp only [invasiveSpeciesStatus, and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 定义要件未查明时不成立，也不因其他要件成立而否定。 -/
theorem invasive_pending :
    invasiveSpecies.expected
      ⟨.established, .established, .negated, .undetermined, .established, .established⟩ =
        .undetermined := by
  decide

/-! ## 第844条第2款：违反法律法规规定擅自引进、释放或者丢弃外来物种的禁止 -/

@[legal_source] def art844p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 844, "2"⟩
  quotation := "国家严厉打击非法引入外来物种行为。任何单位和个人不得违反《中华人民共和国生物安全法》、《中华人民共和国野生动物保护法》等法律法规的规定，擅自引进、释放或者丢弃外来物种。"

/-- 第844条第2款分列的三种行为。 -/
@[legal_model, legal_action] inductive Conduct where
  | introduce
  | release
  | discard
  deriving DecidableEq

@[legal_model] def conducts : LegalModel (List Conduct) :=
  ⟨{ source := art844p2
     methods := [.literal]
     conclusion := "第844条第2款分列引进、释放、丢弃三种行为，任一行为均可进入本款禁止审查。"
     scopeNote := "仅列本款的三种行为，不把“违反法律法规的规定”或批准手续纳入行为清单。"
     externalFacts := ["具体行为属于引进、释放或者丢弃。"] },
   [.introduce, .release, .discard]⟩

@[legal_model] def conductTerms : LegalModel.EnumerationMapping conducts :=
  { entries := [("引进", [.introduce]), ("释放", [.release]), ("丢弃", [.discard])] }

/-- 三种行为共享主体实施行为的上位概念；共享概念不表示三者同义，也不决定批准范围。 -/
@[legal_model] def conductConcepts : LegalModel (Conduct → List Action) :=
  ⟨{ source := art844p2
     methods := [.literal]
     conclusion := "引进、释放、丢弃均为主体实施的行为，映射为共享 conduct 概念。"
     scopeNote := "共享动作概念不改变本款对行为、客体、擅自及违反法律法规要件的分别核定。" },
   fun _ => [.conduct]⟩

/-- 第844条第2款的禁止：须同时满足违反所引及同类法律法规的规定、擅自、对象为
外来物种、行为实际发生。违反法律法规要件与擅自要件分别核定，前者被否定时本款
不成立，不能按对一切引进、释放、丢弃外来物种的绝对禁止处理。 -/
@[legal_auxiliary "第844条第2款禁止要件的合取计算，供法源绑定模型实际求值使用"]
private def prohibitionStatus (_act : Conduct)
    (alien done unauthorized violatesRegulations : FactStatus) : FactStatus :=
  violatesRegulations.and (unauthorized.and (alien.and done))

@[legal_model] def prohibition :
    LegalModel (Conduct → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art844p2
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人不得违反生物安全法、野生动物保护法等法律法规的规定，擅自引进、释放或者丢弃外来物种；本款禁止以违反相关法律法规的规定为前提，并及于外来物种而不限于第843条外来入侵物种。"
     scopeNote := "仅核第844条第2款的禁止是否成立；不自行判断被转致的生物安全法、野生动物保护法等法律的实体规定，不把本款扩张为对一切引进、释放、丢弃外来物种的绝对禁止，也不推断具体处罚或管辖。"
     assumptions := ["“擅自”按未经相应批准或者授权自行实施理解，其具体认定标准及与“违反法律法规的规定”的重合关系留待法学复核。"]
     externalFacts := ["行为属于引进、释放或者丢弃；对象为外来物种；行为是否实际发生；是否未经相应批准或者授权而擅自实施；是否违反生物安全法、野生动物保护法及其他相关法律、法规的规定。"] },
   prohibitionStatus⟩

theorem prohibition_iff (act : Conduct) (alien done unauthorized violatesRegulations : FactStatus) :
    prohibition.expected act alien done unauthorized violatesRegulations = .established ↔
      violatesRegulations = .established ∧ unauthorized = .established ∧
        alien = .established ∧ done = .established := by
  change prohibitionStatus act alien done unauthorized violatesRegulations = .established ↔ _
  simp only [prohibitionStatus, FactStatus.and_eq_established_iff]

/-- 未违反相关法律法规的规定时，本款禁止不成立，不因行为或客体事实成立而变为
绝对禁止。 -/
theorem prohibition_not_absolute (act : Conduct) (alien done unauthorized : FactStatus) :
    prohibition.expected act alien done unauthorized .negated = .negated := by
  change prohibitionStatus act alien done unauthorized .negated = .negated
  unfold prohibitionStatus
  cases alien <;> cases done <;> cases unauthorized <;> decide

/-- 违反法律法规已成立而擅自要件未核定时，禁止状态保持未定；擅自未核定时即使
其他要件成立也不能直接认定禁止成立。 -/
theorem prohibition_pending (act : Conduct) :
    prohibition.expected act .established .established .undetermined .established = .undetermined ∧
    prohibition.expected act .established .established .undetermined .negated = .negated := by
  cases act <;> decide

/-! ## 第848条第1款：特殊需要引进的进口审批与检疫审批 -/

@[legal_source] def art848p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 848, "1"⟩
  quotation := "国家加强外来物种引入审批管理。因品种培育等特殊需要从境外引进农作物和林草种子苗木、水产苗种等外来物种的，应当依法办理进口审批与检疫审批。"

@[legal_model] structure IntroductionApprovalFacts where
  /-- 因品种培育等特殊需要而引进。 -/
  specialNeed : FactStatus
  /-- 从境外引进。 -/
  fromAbroad : FactStatus
  /-- 引进对象属于农作物和林草种子苗木、水产苗种等外来物种。 -/
  coveredSpecies : FactStatus
  /-- 已依法办理进口审批。 -/
  importApproval : FactStatus
  /-- 已依法办理检疫审批。 -/
  quarantineApproval : FactStatus

/-- 第848条第1款：两项审批并列，适用以特殊需要、境外引进及所列外来物种为条件。
进口审批与检疫审批各为独立要件，已办其一不能替代另一项。 -/
@[legal_auxiliary "第848条第1款两项审批义务的适用与未满足计算，供法源绑定模型求值使用"]
private def introductionApprovalStatus (f : IntroductionApprovalFacts) :
    FactStatus × FactStatus :=
  let applies := f.specialNeed.and (f.fromAbroad.and f.coveredSpecies)
  let approved := f.importApproval.and f.quarantineApproval
  (applies, applies.and approved.not)

@[legal_model] def introductionApproval :
    LegalModel (IntroductionApprovalFacts → FactStatus × FactStatus) :=
  ⟨{ source := art848p1
     methods := [.literal, .systematic]
     conclusion := "因品种培育等特殊需要从境外引进农作物和林草种子苗木、水产苗种等外来物种的，应当依法办理进口审批与检疫审批两项批准。"
     scopeNote := "仅核第848条第1款两项审批义务的适用条件与未满足状态；不判断进口审批、检疫审批的具体机关、申请材料与效力，也不把本款扩张至不符合特殊需要等条件的其他引进。"
     externalFacts := ["是否因品种培育等特殊需要引进、是否从境外引进、对象是否属于所列外来物种；进口审批与检疫审批是否依法办理。具体审批依据由外部核定。"] },
   introductionApprovalStatus⟩

theorem introduction_approval_iff (f : IntroductionApprovalFacts) :
    ((introductionApproval.expected f).1 = .established ↔
      f.specialNeed = .established ∧
        (f.fromAbroad = .established ∧ f.coveredSpecies = .established)) ∧
    ((introductionApproval.expected f).2 = .established ↔
      (f.specialNeed = .established ∧
        (f.fromAbroad = .established ∧ f.coveredSpecies = .established)) ∧
      (f.importApproval = .negated ∨ f.quarantineApproval = .negated)) := by
  constructor
  · change (f.specialNeed.and (f.fromAbroad.and f.coveredSpecies)) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff]
  · change ((f.specialNeed.and (f.fromAbroad.and f.coveredSpecies)).and
      (f.importApproval.and f.quarantineApproval).not) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]

/-- 两项审批中任一已否定且其余适用条件成立时，本款义务未满足即成立。 -/
theorem introduction_approval_either_missing (f : IntroductionApprovalFacts)
    (h1 : f.specialNeed = .established) (h2 : f.fromAbroad = .established)
    (h3 : f.coveredSpecies = .established)
    (h4 : f.importApproval = .negated ∨ f.quarantineApproval = .negated) :
    (introductionApproval.expected f).2 = .established := by
  rw [(introduction_approval_iff f).2]
  exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- 特殊需要条件已否定时，本款既不触发审批义务，也不成立义务未满足。 -/
theorem introduction_approval_special_need_boundary (f : IntroductionApprovalFacts)
    (h : f.specialNeed = .negated) :
    (introductionApproval.expected f).1 = .negated ∧
    (introductionApproval.expected f).2 = .negated := by
  change (introductionApprovalStatus f).1 = .negated ∧
    (introductionApprovalStatus f).2 = .negated
  dsimp [introductionApprovalStatus]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 一项审批已办而另一项仍待核时，义务未满足状态保持未定，不直接认定违反。 -/
theorem introduction_approval_pending (f : IntroductionApprovalFacts)
    (h1 : f.specialNeed = .established) (h2 : f.fromAbroad = .established)
    (h3 : f.coveredSpecies = .established) (h4 : f.importApproval = .established)
    (h5 : f.quarantineApproval = .undetermined) :
    (introductionApproval.expected f).2 = .undetermined := by
  change (introductionApprovalStatus f).2 = .undetermined
  dsimp [introductionApprovalStatus]
  rw [h1, h2, h3, h4, h5]
  decide

/-! ## 第848条第2款：首次引进的风险分析、报告提交与审查评估 -/

@[legal_source] def art848p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 848, "2"⟩
  quotation := "属于首次引进的，引进单位应当就引进物种对生态环境的潜在影响进行风险分析，并向审批部门提交风险评估报告。审批部门应当及时组织开展审查评估。"

@[legal_model] structure FirstIntroductionFacts where
  /-- 行为主体为引进单位。 -/
  importingUnit : FactStatus
  /-- 属于首次引进。 -/
  firstIntroduction : FactStatus
  /-- 已就引进物种对生态环境的潜在影响进行风险分析。 -/
  riskAnalysis : FactStatus
  /-- 已向审批部门提交风险评估报告。 -/
  reportSubmitted : FactStatus

/-- 第848条第2款前两句：风险分析与提交报告为两项并列义务，已作分析而未提交报告
不满足本款义务。 -/
@[legal_auxiliary "第848条第2款首次引进风险分析与报告提交义务的计算，供法源绑定模型求值使用"]
private def firstIntroductionDutyStatus (f : FirstIntroductionFacts) :
    FactStatus × FactStatus :=
  let applies := f.importingUnit.and f.firstIntroduction
  let met := f.riskAnalysis.and f.reportSubmitted
  (applies, applies.and met.not)

@[legal_model] def firstIntroductionDuty :
    LegalModel (FirstIntroductionFacts → FactStatus × FactStatus) :=
  ⟨{ source := art848p2
     methods := [.literal, .systematic]
     conclusion := "属于首次引进的，引进单位应当就引进物种对生态环境的潜在影响进行风险分析，并向审批部门提交风险评估报告；风险分析与提交报告均须完成。"
     scopeNote := "仅核第848条第2款前两句的引进单位义务；不判断风险分析的方法学充分性、报告格式与受理结果，也不把该义务扩张至非首次引进。"
     externalFacts := ["主体是否为引进单位、是否属于首次引进、是否就潜在生态环境影响进行风险分析、是否向审批部门提交风险评估报告。"] },
   firstIntroductionDutyStatus⟩

theorem first_introduction_duty_iff (f : FirstIntroductionFacts) :
    ((firstIntroductionDuty.expected f).1 = .established ↔
      f.importingUnit = .established ∧ f.firstIntroduction = .established) ∧
    ((firstIntroductionDuty.expected f).2 = .established ↔
      (f.importingUnit = .established ∧ f.firstIntroduction = .established) ∧
        (f.riskAnalysis = .negated ∨ f.reportSubmitted = .negated)) := by
  constructor
  · change (f.importingUnit.and f.firstIntroduction) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff]
  · change ((f.importingUnit.and f.firstIntroduction).and
      (f.riskAnalysis.and f.reportSubmitted).not) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]

/-- 未提交风险评估报告的，本款义务未满足成立，已作风险分析不能替代报告提交。 -/
theorem first_introduction_report_required (f : FirstIntroductionFacts)
    (h1 : f.importingUnit = .established) (h2 : f.firstIntroduction = .established)
    (h3 : f.reportSubmitted = .negated) :
    (firstIntroductionDuty.expected f).2 = .established := by
  rw [(first_introduction_duty_iff f).2]
  exact ⟨⟨h1, h2⟩, Or.inr h3⟩

/-- 非首次引进时不触发本款风险分析与报告提交义务。 -/
theorem first_introduction_boundary (f : FirstIntroductionFacts)
    (h : f.firstIntroduction = .negated) :
    (firstIntroductionDuty.expected f).1 = .negated ∧
    (firstIntroductionDuty.expected f).2 = .negated := by
  change (firstIntroductionDutyStatus f).1 = .negated ∧
    (firstIntroductionDutyStatus f).2 = .negated
  dsimp [firstIntroductionDutyStatus]
  rw [h]
  cases f.importingUnit <;> exact ⟨rfl, rfl⟩

/-- 审批部门的审查评估义务。是否以收到报告为前置未在条文明文限定，模型仅以
审批部门身份与首次引进情形为适用前提，避免擅自增设条件。 -/
@[legal_model] structure ReviewFacts where
  /-- 主体为审批部门。 -/
  approvalDepartment : FactStatus
  /-- 属于首次引进情形。 -/
  firstIntroduction : FactStatus
  /-- 已及时组织开展审查评估。 -/
  timelyReviewOrganized : FactStatus

@[legal_auxiliary "第848条第2款审批部门审查评估义务的计算，供法源绑定模型求值使用"]
private def reviewDutyStatus (f : ReviewFacts) : FactStatus × FactStatus :=
  let applies := f.approvalDepartment.and f.firstIntroduction
  (applies, applies.and f.timelyReviewOrganized.not)

@[legal_model] def reviewDuty :
    LegalModel (ReviewFacts → FactStatus × FactStatus) :=
  ⟨{ source := art848p2
     methods := [.literal, .systematic]
     conclusion := "属于首次引进的，审批部门应当及时组织开展审查评估。"
     scopeNote := "仅核第848条第2款审批部门组织审查评估的义务是否未满足；不判断审查评估的内容、结论与期限，也不把“及时”量化为固定日数。是否以收到风险评估报告为义务触发前提留待法学复核。"
     externalFacts := ["主体是否为审批部门、是否处于首次引进情形、是否及时组织开展审查评估；“及时”按开放标准外部核定。"] },
   reviewDutyStatus⟩

theorem review_duty_iff (f : ReviewFacts) :
    ((reviewDuty.expected f).1 = .established ↔
      f.approvalDepartment = .established ∧ f.firstIntroduction = .established) ∧
    ((reviewDuty.expected f).2 = .established ↔
      (f.approvalDepartment = .established ∧ f.firstIntroduction = .established) ∧
        f.timelyReviewOrganized = .negated) := by
  constructor
  · change (f.approvalDepartment.and f.firstIntroduction) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff]
  · change ((f.approvalDepartment.and f.firstIntroduction).and
      f.timelyReviewOrganized.not) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 审查评估是否及时未查明时，义务未满足状态保持未定。 -/
theorem review_duty_pending (f : ReviewFacts)
    (h1 : f.approvalDepartment = .established) (h2 : f.firstIntroduction = .established)
    (h3 : f.timelyReviewOrganized = .undetermined) :
    (reviewDuty.expected f).2 = .undetermined := by
  change (reviewDutyStatus f).2 = .undetermined
  dsimp [reviewDutyStatus]
  rw [h1, h2, h3]
  decide

/-! ## 第851条第2款：输入繁殖材料的事先申请与检疫审批 -/

@[legal_source] def art851p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 851, "2"⟩
  quotation := "输入动物、动物产品、植物种子苗木及其他繁殖材料的，应当依照《中华人民共和国进出境动植物检疫法》的规定，事先提出申请，办理检疫审批手续。"

/-- 第851条第2款列举的输入对象类别；“其他繁殖材料”为原文兜底项，仍须外部核定
是否属于该类；outside 仅用于已查明不在本款列举范围的情形。 -/
@[legal_model, legal_non_action] inductive InputMaterial where
  | animal
  | animalProduct
  | plantSeedling
  | otherPropagationMaterial
  | outside
  deriving DecidableEq

attribute [legal_auxiliary "已查明不属于第851条第2款所列动物、动物产品、植物种子苗木及其他繁殖材料的输入对象"]
  InputMaterial.outside

@[legal_model] def inputMaterials : LegalModel (List InputMaterial) :=
  ⟨{ source := art851p2
     methods := [.literal]
     conclusion := "第851条第2款明列动物、动物产品、植物种子苗木及其他繁殖材料；其适用范围包括兜底的“其他繁殖材料”。"
     scopeNote := "仅列本款输入的客体类别；具体输入物是否属于其中某类及“其他繁殖材料”的开放范围由外部核定。"
     externalFacts := ["具体输入物是否属于动物、动物产品、植物种子苗木或其他繁殖材料。"] },
   [.animal, .animalProduct, .plantSeedling, .otherPropagationMaterial]⟩

@[legal_model] def inputMaterialTerms : LegalModel.EnumerationMapping inputMaterials :=
  { entries := [("动物", [.animal]), ("动物产品", [.animalProduct]),
      ("植物种子苗木", [.plantSeedling]), ("其他繁殖材料", [.otherPropagationMaterial])] }

@[legal_auxiliary "将未核定或本款范围外的输入材料类别映射为三值适用范围状态"]
private def inputMaterialStatus : Option InputMaterial → FactStatus
  | none => .undetermined
  | some .outside => .negated
  | some _ => .established

@[legal_model] structure InputApplicationFacts where
  /-- 输入材料类别；none 表示尚未核定类别。 -/
  material : Option InputMaterial
  /-- 输入行为实际发生。 -/
  inputOccurs : FactStatus
  /-- 依照进出境动植物检疫法的规定，已在输入前提出申请。 -/
  priorApplication : FactStatus
  /-- 已办理检疫审批手续。 -/
  quarantineApproval : FactStatus

/-- 第851条第2款：事先申请与办理检疫审批手续并列；具体程序依《中华人民共和国
进出境动植物检疫法》核定，本模型不替该法作实体判断。 -/
@[legal_auxiliary "第851条第2款事先申请与检疫审批义务的计算，供法源绑定模型求值使用"]
private def inputApplicationStatus (f : InputApplicationFacts) :
    FactStatus × FactStatus :=
  let applies := (inputMaterialStatus f.material).and f.inputOccurs
  let satisfied := f.priorApplication.and f.quarantineApproval
  (applies, applies.and satisfied.not)

@[legal_model] def inputApplication :
    LegalModel (InputApplicationFacts → FactStatus × FactStatus) :=
  ⟨{ source := art851p2
     methods := [.literal, .systematic]
     conclusion := "输入动物、动物产品、植物种子苗木及其他繁殖材料的，应当依照进出境动植物检疫法的规定事先提出申请并办理检疫审批手续；事先申请与检疫审批两项义务并列。"
     scopeNote := "仅核第851条第2款的适用对象与两项义务是否未满足；被转致的进出境动植物检疫法中的申请条件、受理期限、审批机关与法律后果由外部依法核定，本模型不自行判定。"
     assumptions := ["事先申请按在输入前提出申请理解；事后补办不满足“事先”要求，具体时点由外部核定。"]
     externalFacts := ["输入材料是否属于所列类别、输入是否发生、是否在输入前提出申请、是否办理检疫审批手续。"] },
   inputApplicationStatus⟩

theorem input_application_iff (f : InputApplicationFacts) :
    ((inputApplication.expected f).1 = .established ↔
      (match f.material with
        | none => False
        | some .outside => False
        | some _ => True) ∧ f.inputOccurs = .established) ∧
    ((inputApplication.expected f).2 = .established ↔
      ((match f.material with
        | none => False
        | some .outside => False
        | some _ => True)) ∧ f.inputOccurs = .established ∧
      (f.priorApplication = .negated ∨ f.quarantineApproval = .negated)) := by
  constructor
  · cases hm : f.material with
    | none =>
      simp [inputApplication, inputApplicationStatus, inputMaterialStatus, hm,
        FactStatus.and_eq_established_iff]
    | some m =>
      cases m <;> simp [inputApplication, inputApplicationStatus, inputMaterialStatus, hm,
        FactStatus.and_eq_established_iff]
  · cases hm : f.material with
    | none =>
      simp [inputApplication, inputApplicationStatus, inputMaterialStatus, hm,
        FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]
    | some m =>
      cases m <;> simp [inputApplication, inputApplicationStatus, inputMaterialStatus, hm,
        FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]

/-- 已查明输入物不在本款列举范围内的，不触发本款两项义务。 -/
theorem input_application_outside_scope (f : InputApplicationFacts)
    (h : f.material = some .outside) :
    (inputApplication.expected f).1 = .negated ∧
    (inputApplication.expected f).2 = .negated := by
  change (inputApplicationStatus f).1 = .negated ∧
    (inputApplicationStatus f).2 = .negated
  dsimp [inputApplicationStatus, inputMaterialStatus]
  rw [h]
  cases f.inputOccurs <;> exact ⟨rfl, rfl⟩

/-- 事先申请已提出而检疫审批未查明时，义务未满足状态保持未定。 -/
theorem input_application_pending (f : InputApplicationFacts)
    (h1 : f.material = some .animal) (h2 : f.inputOccurs = .established)
    (h3 : f.priorApplication = .established) (h4 : f.quarantineApproval = .undetermined) :
    (inputApplication.expected f).2 = .undetermined := by
  change (inputApplicationStatus f).2 = .undetermined
  dsimp [inputApplicationStatus, inputMaterialStatus]
  rw [h1, h2, h3, h4]
  decide

/-- 输入材料类别尚未核定时，适用与义务未满足状态均保持未定。 -/
theorem input_material_unknown_pending (f : InputApplicationFacts)
    (h1 : f.material = none) (h2 : f.inputOccurs = .established)
    (h3 : f.priorApplication = .established) (h4 : f.quarantineApproval = .undetermined) :
    (inputApplication.expected f).1 = .undetermined ∧
    (inputApplication.expected f).2 = .undetermined := by
  change (inputApplicationStatus f).1 = .undetermined ∧
    (inputApplicationStatus f).2 = .undetermined
  dsimp [inputApplicationStatus, inputMaterialStatus]
  rw [h1, h2, h3, h4]
  decide

/-! ## 第851条第3款：口岸检疫、未经海关同意不得卸离运输工具及隔离检疫 -/

@[legal_source] def art851p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 851, "3"⟩
  quotation := "输入动植物、动植物产品和其他检疫物，应当在进境口岸实施检疫。未经海关同意，不得卸离运输工具。输入动植物，需隔离检疫的，在海关指定的隔离场所检疫。"

/-- 第851条第3款第一句列举的对象类别。与第851条第2款、第4款的对象列举分别
限定作用域，不合并为同一类型。 -/
@[legal_model, legal_non_action] inductive QuarantineObject where
  | animal
  | plant
  | animalPlantProduct
  | otherQuarantineObject
  | outside
  deriving DecidableEq

attribute [legal_auxiliary "已查明不属于第851条第3款所列动植物、动植物产品或其他检疫物的输入对象"]
  QuarantineObject.outside

@[legal_model] def quarantineObjects : LegalModel (List QuarantineObject) :=
  ⟨{ source := art851p3
     methods := [.literal]
     conclusion := "第851条第3款对象为输入动植物、动植物产品和其他检疫物；其中“动植物”分别对应动物与植物两类。"
     scopeNote := "仅列本款第一句的对象范围，不把第851条第2款繁殖材料或第4款进境许可对象直接等同。"
     externalFacts := ["具体输入物是否属于动植物、动植物产品或其他检疫物。"] },
   [.animal, .plant, .animalPlantProduct, .otherQuarantineObject]⟩

@[legal_model] def quarantineObjectTerms : LegalModel.EnumerationMapping quarantineObjects :=
  { entries := [("动植物", [.animal, .plant]),
      ("动植物产品", [.animalPlantProduct]),
      ("其他检疫物", [.otherQuarantineObject])] }

@[legal_auxiliary "将未核定或本款范围外的检疫对象映射为三值适用范围状态"]
private def quarantineObjectStatus : Option QuarantineObject → FactStatus
  | none => .undetermined
  | some .outside => .negated
  | some _ => .established

/-- “输入动植物”的隔离检疫范围仅及于动物和植物，不及于动植物产品和其他检疫物。 -/
@[legal_auxiliary "将输入对象限定为第851条第3款第三句的动物或植物"]
private def animalOrPlantStatus : Option QuarantineObject → FactStatus
  | none => .undetermined
  | some .animal => .established
  | some .plant => .established
  | some _ => .negated

@[legal_model] structure PortQuarantineFacts where
  /-- 输入对象类别；none 表示尚未核定类别。 -/
  goods : Option QuarantineObject
  /-- 输入行为发生。 -/
  inputOccurs : FactStatus
  /-- 已在进境口岸实施检疫。 -/
  inspectedAtEntryPort : FactStatus

/-- 第851条第3款第一句：进境口岸检疫要求。 -/
@[legal_auxiliary "第851条第3款进境口岸检疫义务的计算，供法源绑定模型求值使用"]
private def portQuarantineDutyStatus (f : PortQuarantineFacts) :
    FactStatus × FactStatus :=
  let applies := (quarantineObjectStatus f.goods).and f.inputOccurs
  (applies, applies.and f.inspectedAtEntryPort.not)

@[legal_model] def portQuarantineDuty :
    LegalModel (PortQuarantineFacts → FactStatus × FactStatus) :=
  ⟨{ source := art851p3
     methods := [.literal]
     conclusion := "输入动植物、动植物产品和其他检疫物的，应当在进境口岸实施检疫。"
     scopeNote := "仅核第851条第3款第一句的进境口岸检疫要求；条文未明定实施主体，口岸范围与检疫方式由外部依法核定，不在此分配行政机关或相对人职责。"
     externalFacts := ["输入对象类别、输入是否发生、是否已在进境口岸实施检疫。"] },
   portQuarantineDutyStatus⟩

theorem port_quarantine_iff (f : PortQuarantineFacts) :
    ((portQuarantineDuty.expected f).1 = .established ↔
      (match f.goods with
        | none => False
        | some .outside => False
        | some _ => True) ∧ f.inputOccurs = .established) ∧
    ((portQuarantineDuty.expected f).2 = .established ↔
      ((match f.goods with
        | none => False
        | some .outside => False
        | some _ => True)) ∧ f.inputOccurs = .established ∧
      f.inspectedAtEntryPort = .negated) := by
  constructor
  · cases hg : f.goods with
    | none => simp [portQuarantineDuty, portQuarantineDutyStatus, quarantineObjectStatus, hg,
        FactStatus.and_eq_established_iff]
    | some g => cases g <;> simp [portQuarantineDuty, portQuarantineDutyStatus,
        quarantineObjectStatus, hg,
        FactStatus.and_eq_established_iff]
  · cases hg : f.goods with
    | none => simp [portQuarantineDuty, portQuarantineDutyStatus, quarantineObjectStatus, hg,
        FactStatus.and_eq_established_iff, not_eq_established_iff]
    | some g => cases g <;> simp [portQuarantineDuty, portQuarantineDutyStatus,
        quarantineObjectStatus, hg,
        FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 输入对象类别尚未核定时，口岸检疫义务的适用与未满足状态均保持未定。 -/
theorem port_quarantine_unknown_pending (f : PortQuarantineFacts)
    (h1 : f.goods = none) (h2 : f.inputOccurs = .established)
    (h3 : f.inspectedAtEntryPort = .negated) :
    (portQuarantineDuty.expected f).1 = .undetermined ∧
    (portQuarantineDuty.expected f).2 = .undetermined := by
  change (portQuarantineDutyStatus f).1 = .undetermined ∧
    (portQuarantineDutyStatus f).2 = .undetermined
  dsimp [portQuarantineDutyStatus, quarantineObjectStatus]
  rw [h1, h2, h3]
  decide

/-- 未经海关同意的卸离禁止。同意事实未核实时既不推定同意，也不推定禁止违反已成立。 -/
@[legal_model] structure UnloadingFacts where
  /-- 输入对象类别；none 表示尚未核定类别。 -/
  goods : Option QuarantineObject
  /-- 实际发生卸离运输工具的行为。 -/
  unloadedFromTransport : FactStatus
  /-- 已经海关同意。 -/
  customsConsent : FactStatus

@[legal_auxiliary "第851条第3款未经海关同意不得卸离运输工具的禁止计算，供法源绑定模型求值使用"]
private def unloadingProhibitionStatus (f : UnloadingFacts) : FactStatus :=
  (quarantineObjectStatus f.goods).and
    (f.unloadedFromTransport.and f.customsConsent.not)

@[legal_model] def unloadingProhibition :
    LegalModel (UnloadingFacts → FactStatus) :=
  ⟨{ source := art851p3
     methods := [.literal, .systematic]
     conclusion := "输入动植物、动植物产品和其他检疫物，未经海关同意，不得卸离运输工具；经海关同意则不落入本禁止。"
     scopeNote := "仅核第851条第3款第二句禁止；海关同意的形式、范围及作出时点由外部核定，本模型不把同意未查明当作未经同意。"
     externalFacts := ["输入对象类别、是否发生卸离运输工具的行为、是否已经海关同意。"] },
   unloadingProhibitionStatus⟩

theorem unloading_prohibition_iff (f : UnloadingFacts) :
    unloadingProhibition.expected f = .established ↔
      (match f.goods with
        | none => False
        | some .outside => False
        | some _ => True) ∧
      f.unloadedFromTransport = .established ∧ f.customsConsent = .negated := by
  cases hg : f.goods with
  | none => simp [unloadingProhibition, unloadingProhibitionStatus, quarantineObjectStatus, hg,
      FactStatus.and_eq_established_iff, not_eq_established_iff]
  | some g => cases g <;> simp [unloadingProhibition, unloadingProhibitionStatus,
      quarantineObjectStatus, hg,
      FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 海关同意已成立时不成立禁止；同意未查明而卸离已发生时保持未定。 -/
theorem unloading_consent_boundary :
    unloadingProhibition.expected ⟨some .animal, .established, .established⟩ = .negated ∧
    unloadingProhibition.expected ⟨some .animal, .established, .undetermined⟩ = .undetermined ∧
    unloadingProhibition.expected ⟨some .animal, .negated, .negated⟩ = .negated := by
  decide

/-- 需隔离检疫的输入动植物，须在海关指定的隔离场所检疫。 -/
@[legal_model] structure IsolationFacts where
  /-- 输入对象类别；none 表示尚未核定类别。 -/
  goods : Option QuarantineObject
  /-- 需隔离检疫。 -/
  isolationRequired : FactStatus
  /-- 已在海关指定的隔离场所检疫。 -/
  quarantinedAtDesignatedSite : FactStatus

@[legal_auxiliary "第851条第3款隔离检疫义务的计算，供法源绑定模型求值使用"]
private def isolationDutyStatus (f : IsolationFacts) : FactStatus × FactStatus :=
  let applies := (animalOrPlantStatus f.goods).and f.isolationRequired
  (applies, applies.and f.quarantinedAtDesignatedSite.not)

@[legal_model] def isolationDuty :
    LegalModel (IsolationFacts → FactStatus × FactStatus) :=
  ⟨{ source := art851p3
     methods := [.literal, .systematic]
     conclusion := "输入动物、植物，需隔离检疫的，在海关指定的隔离场所检疫；动植物产品和其他检疫物不在第三句隔离检疫范围内。"
     scopeNote := "仅核第851条第3款第三句的隔离检疫义务；是否需隔离检疫、隔离场所有效性及检疫程序由外部依法核定。"
     externalFacts := ["输入对象属于动物、植物、动植物产品还是其他检疫物、是否需隔离检疫、是否在海关指定的隔离场所检疫。"] },
   isolationDutyStatus⟩

theorem isolation_duty_iff (f : IsolationFacts) :
    ((isolationDuty.expected f).1 = .established ↔
      (match f.goods with
        | some .animal => True
        | some .plant => True
        | _ => False) ∧ f.isolationRequired = .established) ∧
    ((isolationDuty.expected f).2 = .established ↔
      ((match f.goods with
        | some .animal => True
        | some .plant => True
        | _ => False) ∧ f.isolationRequired = .established) ∧
      f.quarantinedAtDesignatedSite = .negated) := by
  constructor
  · cases hg : f.goods with
    | none => simp [isolationDuty, isolationDutyStatus, animalOrPlantStatus, hg,
        FactStatus.and_eq_established_iff]
    | some g => cases g <;> simp [isolationDuty, isolationDutyStatus, animalOrPlantStatus, hg,
        FactStatus.and_eq_established_iff]
  · cases hg : f.goods with
    | none => simp [isolationDuty, isolationDutyStatus, animalOrPlantStatus, hg,
        FactStatus.and_eq_established_iff, not_eq_established_iff]
    | some g => cases g <;> simp [isolationDuty, isolationDutyStatus, animalOrPlantStatus, hg,
        FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 动植物产品、其他检疫物及范围外对象不触发第三句隔离检疫义务。 -/
theorem isolation_scope_boundary (isolationRequired quarantinedAtDesignatedSite : FactStatus) :
    (isolationDuty.expected
      ⟨some .animalPlantProduct, isolationRequired, quarantinedAtDesignatedSite⟩).1 = .negated ∧
    (isolationDuty.expected
      ⟨some .otherQuarantineObject, isolationRequired, quarantinedAtDesignatedSite⟩).1 = .negated ∧
    (isolationDuty.expected
      ⟨some .outside, isolationRequired, quarantinedAtDesignatedSite⟩).1 = .negated := by
  cases isolationRequired <;> cases quarantinedAtDesignatedSite <;> decide

/-- 需隔离检疫已成立而未在指定场所检疫未查明时，义务未满足状态保持未定。 -/
theorem isolation_pending :
    (isolationDuty.expected ⟨some .animal, .established, .undetermined⟩).2 = .undetermined ∧
    (isolationDuty.expected ⟨some .plant, .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-- 输入对象类别尚未核定时，隔离检疫义务的适用与未满足状态均保持未定。 -/
theorem isolation_object_unknown_pending (f : IsolationFacts)
    (h1 : f.goods = none) (h2 : f.isolationRequired = .established)
    (h3 : f.quarantinedAtDesignatedSite = .negated) :
    (isolationDuty.expected f).1 = .undetermined ∧
    (isolationDuty.expected f).2 = .undetermined := by
  change (isolationDutyStatus f).1 = .undetermined ∧
    (isolationDutyStatus f).2 = .undetermined
  dsimp [isolationDutyStatus, animalOrPlantStatus]
  rw [h1, h2, h3]
  decide

/-! ## 第851条第4款：输入动物与输入其他对象的进境许可条件 -/

@[legal_source] def art851p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 851, "4"⟩
  quotation := "输入动物，经检疫合格的，准予进境。输入植物、动植物产品和其他检疫物，经检疫合格或者经除害处理合格的，准予进境。"

/-- 第851条第4款区分动物与其他三类对象；本款为进境许可条件，不自行设定未合格
输入的独立罚则，也不把“未准予进境”直接等同于本款规定的禁止或处罚。 -/
@[legal_model, legal_non_action] inductive EntryCategory where
  | animal
  | plant
  | animalPlantProduct
  | otherQuarantineObject
  deriving DecidableEq

@[legal_model] def entryCategories : LegalModel (List EntryCategory) :=
  ⟨{ source := art851p4
     methods := [.literal]
     conclusion := "第851条第4款区分输入动物与输入植物、动植物产品和其他检疫物；前者仅以检疫合格为准予条件，后者以检疫合格或者除害处理合格为准予条件。"
     scopeNote := "仅列本款两类进境许可对象；动植物产品与动物产品在本文按“动植物产品”整体表示，具体归类由外部核定。"
     externalFacts := ["输入对象是否属于动物，或植物、动植物产品、其他检疫物。"] },
   [.animal, .plant, .animalPlantProduct, .otherQuarantineObject]⟩

@[legal_model] def entryCategoryTerms : LegalModel.EnumerationMapping entryCategories :=
  { entries := [("动物", [.animal]), ("植物", [.plant]),
      ("动植物产品", [.animalPlantProduct]), ("其他检疫物", [.otherQuarantineObject])] }

@[legal_model] structure EntryPermissionFacts where
  /-- 输入对象类别。 -/
  category : EntryCategory
  /-- 经检疫合格。 -/
  quarantinePassed : FactStatus
  /-- 经除害处理合格。 -/
  pestTreatmentPassed : FactStatus

/-- 输入动物的许可条件为检疫合格；输入植物、动植物产品和其他检疫物的许可条件为
检疫合格或者除害处理合格。 -/
@[legal_auxiliary "第851条第4款进境许可条件的计算，供法源绑定模型求值使用"]
private def entryPermissionStatus (f : EntryPermissionFacts) : FactStatus :=
  match f.category with
  | .animal => f.quarantinePassed
  | .plant | .animalPlantProduct | .otherQuarantineObject =>
    f.quarantinePassed.or f.pestTreatmentPassed

@[legal_model] def entryPermission : LegalModel (EntryPermissionFacts → FactStatus) :=
  ⟨{ source := art851p4
     methods := [.literal, .systematic]
     conclusion := "输入动物经检疫合格的准予进境；输入植物、动植物产品和其他检疫物经检疫合格或者经除害处理合格的准予进境。除害处理合格不能替代动物的检疫合格。"
     scopeNote := "仅核第851条第4款准予进境的许可条件；许可条件未成立时本模型仅记为未准予，不推断本款之外的处罚或其他禁止，也不判断检疫合格与除害处理合格的具体技术标准。"
     externalFacts := ["输入对象类别、是否经检疫合格、是否经除害处理合格。"] },
   entryPermissionStatus⟩

theorem entry_permission_iff (f : EntryPermissionFacts) :
    entryPermission.expected f = .established ↔
      (f.category = .animal ∧ f.quarantinePassed = .established) ∨
      (f.category ≠ .animal ∧
        (f.quarantinePassed = .established ∨ f.pestTreatmentPassed = .established)) := by
  cases h : f.category <;> simp [entryPermission, entryPermissionStatus, h, or_eq_established_iff]

/-- 输入动物仅以检疫合格为许可条件，除害处理合格不能替代；未查明检疫结论时保持未定。 -/
theorem animal_entry_treatment_not_substitute :
    entryPermission.expected ⟨.animal, .negated, .established⟩ = .negated ∧
    entryPermission.expected ⟨.animal, .undetermined, .established⟩ = .undetermined ∧
    entryPermission.expected ⟨.animal, .established, .negated⟩ = .established := by
  decide

/-- 输入植物、动植物产品和其他检疫物，检疫合格与除害处理合格任一成立即满足许可条件；
一项否定而另一项未查明时保持未定。 -/
theorem entry_permission_either_path :
    entryPermission.expected ⟨.plant, .negated, .established⟩ = .established ∧
    entryPermission.expected ⟨.animalPlantProduct, .established, .negated⟩ = .established ∧
    entryPermission.expected ⟨.otherQuarantineObject, .undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 第852条第2款：地方外来入侵物种防控治理方案的制定与实施 -/

@[legal_source] def art852p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", 852, "2"⟩
  quotation := "县级以上地方人民政府农业农村、自然资源、林业草原等有关部门应当在各自职责范围内综合考虑外来入侵物种种类、危害对象、危害程度、扩散趋势等因素，制定本行政区域外来入侵物种防控治理方案，并组织实施，及时控制或者消除危害。"

@[legal_model] structure LocalControlFacts where
  /-- 主体属于县级以上地方人民政府所列有关部门，且处于各自职责范围内。 -/
  responsibleDepartment : FactStatus
  /-- 已综合考虑外来入侵物种种类、危害对象、危害程度、扩散趋势等因素。 -/
  consideredFactors : FactStatus
  /-- 已制定本行政区域外来入侵物种防控治理方案。 -/
  planFormulated : FactStatus
  /-- 已组织实施该方案。 -/
  planImplemented : FactStatus
  /-- 已及时控制或者消除危害。 -/
  timelyControlOrElimination : FactStatus

/-- 第852条第2款：综合考虑因素、制定方案、组织实施、及时控制或者消除危害并列；
仅制定方案而未组织实施不满足本款义务。 -/
@[legal_auxiliary "第852条第2款地方防控治理义务的计算，供法源绑定模型求值使用"]
private def localControlDutyStatus (f : LocalControlFacts) : FactStatus × FactStatus :=
  let met := f.consideredFactors.and (f.planFormulated.and
    (f.planImplemented.and f.timelyControlOrElimination))
  (f.responsibleDepartment, f.responsibleDepartment.and met.not)

@[legal_model] def localControlDuty :
    LegalModel (LocalControlFacts → FactStatus × FactStatus) :=
  ⟨{ source := art852p2
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府农业农村、自然资源、林业草原等有关部门应当在各自职责范围内综合考虑外来入侵物种种类、危害对象、危害程度、扩散趋势等因素，制定防控治理方案，组织实施并及时控制或者消除危害。"
     scopeNote := "仅核第852条第2款地方有关部门的义务结构；职责范围、危害对象与程度、扩散趋势、因素是否已综合考虑以及“及时”均为开放标准，由外部核定，不设定数值阈值，也不把部门分工具体化。"
     externalFacts := ["主体是否属于县级以上地方人民政府所列有关部门及是否在各自职责范围内；是否综合考虑规定因素；是否制定方案、组织实施并及时控制或者消除危害。"] },
   localControlDutyStatus⟩

theorem local_control_duty_iff (f : LocalControlFacts) :
    ((localControlDuty.expected f).1 = .established ↔
      f.responsibleDepartment = .established) ∧
    ((localControlDuty.expected f).2 = .established ↔
      f.responsibleDepartment = .established ∧
        (f.consideredFactors = .negated ∨ f.planFormulated = .negated ∨
          f.planImplemented = .negated ∨ f.timelyControlOrElimination = .negated)) := by
  constructor
  · change f.responsibleDepartment = .established ↔ _
    rfl
  · change (f.responsibleDepartment.and
      (f.consideredFactors.and (f.planFormulated.and
        (f.planImplemented.and f.timelyControlOrElimination))).not) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]

/-- 方案虽已制定并考虑相关因素，但未组织实施时，本款义务未满足成立。 -/
theorem local_plan_implementation_required (f : LocalControlFacts)
    (h1 : f.responsibleDepartment = .established)
    (_h2 : f.consideredFactors = .established) (_h3 : f.planFormulated = .established)
    (h4 : f.planImplemented = .negated)
    (_h5 : f.timelyControlOrElimination = .established) :
    (localControlDuty.expected f).2 = .established := by
  rw [(local_control_duty_iff f).2]
  exact ⟨h1, Or.inr (Or.inr (Or.inl h4))⟩

/-- 综合考虑的因素是否已纳入未查明时，义务未满足状态保持未定。 -/
theorem local_control_duty_pending (f : LocalControlFacts)
    (h1 : f.responsibleDepartment = .established)
    (h2 : f.consideredFactors = .undetermined)
    (h3 : f.planFormulated = .established)
    (h4 : f.planImplemented = .established)
    (h5 : f.timelyControlOrElimination = .established) :
    (localControlDuty.expected f).2 = .undetermined := by
  change (localControlDutyStatus f).2 = .undetermined
  dsimp [localControlDutyStatus]
  rw [h1, h2, h3, h4, h5]
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.InvasiveAlienSpecies
