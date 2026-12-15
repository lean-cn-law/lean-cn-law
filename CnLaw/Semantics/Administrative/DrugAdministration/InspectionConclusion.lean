import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国药品管理法》第98、100、121条：假劣药认定与检验结论载明

2019年8月26日修订，2019年12月1日起施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第98条：禁止生产（包括配制）、销售、使用假药、劣药；并禁止未取得药品
  批准证明文件生产、进口药品及使用未按照规定审评、审批的原料药、包装材料
  和容器生产药品；
- 第100条第1、2款：药品监督管理部门可以根据监督管理需要抽查检验，应按
  规定抽样、不得收取任何费用且抽样应当购买样品；
- 第121条：对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验
  结论。

建模边界：
- 任务提供的第98条骨架文本未展开第2、3款假药、劣药的具体各项，因此模型
  将“是否属于第98条假药或劣药”保留为外部核定事实，不逐项补造条文；
- 第121条是否适用于无需质量检验即可认定的假劣药案件存在多种候选解释：
  全称适用于所有假劣药处罚决定，或限缩为依法需要并已作出质量检验的情形。
  两项候选均标 `unverified`，不进入现行规则集，不擅自认定立法瑕疵、解释
  空白或有意留白；
- “假药、劣药”“应当依法载明”“质量检验结论”的具体认定及程序合法性
  保留外部核定，不自行设定检验项目或证明标准。
-/

namespace CnLaw.Semantics.DrugAdministrationInspection
open CnLaw CnLaw.Organization

@[legal_source] def art98p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 98, "1"⟩
  quotation := "禁止生产（包括配制，下同）、销售、使用假药、劣药。"

@[legal_source] def art98p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 98, "2"⟩
  quotation := "有下列情形之一的，为假药："

@[legal_source] def art98p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 98, "3"⟩
  quotation := "有下列情形之一的，为劣药："

@[legal_source] def art98p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 98, "4"⟩
  quotation := "禁止未取得药品批准证明文件生产、进口药品；"

@[legal_source] def art98p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 98, "5"⟩
  quotation := "禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品。"

@[legal_source] def art100p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 100, "1"⟩
  quotation := "药品监督管理部门根据监督管理的需要，可以对药品质量进行抽查检验。"

@[legal_source] def art100p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 100, "2"⟩
  quotation := "抽查检验应当按照规定抽样，并不得收取任何费用；抽样应当购买样品。"

@[legal_source] def art121 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_007", "2019-12-01", 121, "1"⟩
  quotation := "对假药、劣药的处罚决定，应当依法载明药品检验机构的质量检验结论。"

/-- 第98条涉及的行为与药品定性事实。假药、劣药的具体项目在本任务文本中未展开，
故分别保留为外部核定事实。 -/
@[legal_model] structure Drug98Facts where
  production : FactStatus
  sale : FactStatus
  use : FactStatus
  counterfeit : FactStatus
  substandard : FactStatus
  producesOrImports : FactStatus
  noApproval : FactStatus
  usesUnapprovedMaterials : FactStatus

@[legal_model] structure Violations98 where
  fakeSubstandardProduction : FactStatus
  fakeSubstandardSale : FactStatus
  fakeSubstandardUse : FactStatus
  unapprovedProductionOrImport : FactStatus
  unapprovedMaterialsUse : FactStatus

@[legal_model] def fakeOrSubstandard (f : Drug98Facts) : FactStatus :=
  f.counterfeit.or f.substandard

@[legal_model] def violations98 (f : Drug98Facts) : Violations98 :=
  let bad := fakeOrSubstandard f
  { fakeSubstandardProduction := f.production.and bad
    fakeSubstandardSale := f.sale.and bad
    fakeSubstandardUse := f.use.and bad
    unapprovedProductionOrImport := f.producesOrImports.and f.noApproval
    unapprovedMaterialsUse := f.usesUnapprovedMaterials }

@[legal_model] def art98Model : LegalModel (Drug98Facts → Violations98) :=
  LegalModel.mk
    { source := art98p1
      methods := [.literal, .systematic]
      supporting := [⟨art98p2, .relatedProvision, "第2款规定假药认定情形；本任务骨架未展开各项。"⟩,
        ⟨art98p3, .relatedProvision, "第3款规定劣药认定情形；本任务骨架未展开各项。"⟩,
        ⟨art98p4, .relatedProvision, "第4款禁止未取得药品批准证明文件生产、进口药品。"⟩,
        ⟨art98p5, .relatedProvision, "第5款禁止使用未按照规定审评、审批的原料药、包装材料和容器生产药品。"⟩]
      conclusion := "生产、销售、使用假药或劣药的禁止分别按行为与药品定性合取；未取得批准证明文件生产进口与使用未审评审批原料药等另列禁止。"
      scopeNote := "仅核对第98条禁止行为的触发结构，不判断具体药品是否属于假药、劣药，不建模刑事责任或罚款。"
      externalFacts := ["行为是否属于生产（含配制）、销售或使用，以及药品是否属于第98条假药或劣药。"] }
    violations98

/-- 防误报；不作为缺陷入库；待法学复核。
假药或劣药任一成立即满足药品定性，与生产、销售、使用行为分别合取。 -/
theorem violations98_production_iff (f : Drug98Facts) :
    (violations98 f).fakeSubstandardProduction = .established ↔
      f.production = .established ∧
        (f.counterfeit = .established ∨ f.substandard = .established) := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b
    cases a <;> cases b <;> decide
  simp [violations98, fakeOrSubstandard, hOr, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
未取得批准证明文件的禁止须同时具备生产或进口行为与未取得批准事实。 -/
theorem violations98_unapproved_iff (f : Drug98Facts) :
    (violations98 f).unapprovedProductionOrImport = .established ↔
      f.producesOrImports = .established ∧ f.noApproval = .established := by
  simp [violations98, FactStatus.and_eq_established_iff]

/-- 第100条抽查检验的程序义务：不得收费且应当购买样品。 -/
@[legal_model] structure SamplingDuty where
  noFee : FactStatus
  boughtSample : FactStatus

@[legal_model] def samplingDuty (s : SamplingDuty) : FactStatus :=
  s.noFee.and s.boughtSample

@[legal_model] def art100Model : LegalModel (SamplingDuty → FactStatus) :=
  LegalModel.mk
    { source := art100p2
      methods := [.literal, .systematic]
      supporting := [⟨art100p1, .relatedProvision, "第1款规定药品监督管理部门根据监督管理需要可以对药品质量抽查检验。"⟩]
      conclusion := "抽查检验不得收取任何费用，且抽样应当购买样品；两项同时满足才算符合第100条第2款程序。"
      scopeNote := "仅核对抽查检验收费与购样义务，不判断抽查检验启动条件或检验结果实体结论。"
      externalFacts := ["抽查检验是否按规定抽样、是否收费以及是否实际购买样品。"] }
    samplingDuty

/-- 防误报；不作为缺陷入库；待法学复核。
抽查检验程序合规须同时满足不收费与购买样品。 -/
theorem samplingDuty_iff (s : SamplingDuty) :
    samplingDuty s = .established ↔
      s.noFee = .established ∧ s.boughtSample = .established := by
  simp [samplingDuty, FactStatus.and_eq_established_iff]

/-- 第121条处罚决定的事实。inspectionRequired 表示依法需要质量检验；
inspectionConclusionAvailable 表示已有药品检验机构的质量检验结论。 -/
@[legal_model] structure Decision121 where
  fakeOrSubstandard : FactStatus
  penaltyDecision : FactStatus
  inspectionRequired : FactStatus
  inspectionConclusionAvailable : FactStatus
  statedConclusion : FactStatus

@[legal_model] def duty121 (d : Decision121) : FactStatus :=
  d.fakeOrSubstandard.and d.penaltyDecision

@[legal_model] def stated121 (d : Decision121) : FactStatus :=
  (duty121 d).and d.statedConclusion

/-- 全称义务下，处罚决定应载明结论但质量检验结论不可得的状态。 -/
@[legal_model] def blocked121 (d : Decision121) : FactStatus :=
  (duty121 d).and (d.inspectionConclusionAvailable.not)

@[legal_model] def art121Model :
    LegalModel (Decision121 → FactStatus × FactStatus × FactStatus) :=
  LegalModel.mk
    { source := art121
      methods := [.literal, .systematic]
      supporting := [⟨art98p1, .relatedProvision, "第98条禁止生产、销售、使用假药、劣药，构成假劣药处罚决定的上位禁止规范。"⟩,
        ⟨art100p1, .relatedProvision, "第100条第1款规定药品质量抽查检验，作为质量检验结论的程序背景。"⟩]
      conclusion := "第121条就假药、劣药的处罚决定设定载明药品检验机构质量检验结论的义务；条文未明定仅适用于依法需要检验的案件。"
      scopeNote := "仅核对第121条义务触发、载明事实与结论不可得状态的组合；不判断应否作出处罚、检验结论实体正确性或程序合法性。"
      assumptions := ["本任务提供的第98条骨架未展开假劣药各项，故假药、劣药定性作为外部核定事实。"]
      externalFacts := ["是否属于假药、劣药，是否作出处罚决定，是否依法需要检验，是否已有质量检验结论以及决定书是否载明。"] }
    (fun d => (duty121 d, stated121 d, blocked121 d))

/-- 防误报；不作为缺陷入库；待法学复核。
第121条全称义务在假劣药处罚决定成立时触发，与是否需要检验分列。 -/
theorem duty121_iff (d : Decision121) :
    duty121 d = .established ↔
      d.fakeOrSubstandard = .established ∧ d.penaltyDecision = .established := by
  simp [duty121, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
处罚决定应载明结论但检验结论不可得时，全称义务下出现无法满足的载明状态。 -/
theorem duty_without_conclusion (d : Decision121)
    (h1 : d.fakeOrSubstandard = .established)
    (h2 : d.penaltyDecision = .established)
    (h3 : d.inspectionConclusionAvailable = .negated) :
    duty121 d = .established ∧ blocked121 d = .established := by
  constructor
  · simp [duty121, FactStatus.and, h1, h2]
  · simp [blocked121, duty121, FactStatus.not, FactStatus.and, h1, h2, h3]

/-- 限缩候选解释：仅在依法需要质量检验时触发载明义务。作为候选比较计算，
不单独作为现行规则。 -/
@[legal_auxiliary "候选限缩解释的比较计算，不进入现行规则集"]
def narrowDuty121 (d : Decision121) : FactStatus :=
  (duty121 d).and d.inspectionRequired

@[legal_auxiliary "合成比较用例：无需检验即可认定假劣药且无质量检验结论"]
def noInspectionCase : Decision121 :=
  ⟨.established, .established, .negated, .negated, .negated⟩

@[legal_auxiliary "候选解释合成作用域，不进入现行规则集"]
def noInspectionDomain (d : Decision121) : Prop :=
  d.fakeOrSubstandard = .established ∧ d.penaltyDecision = .established ∧
    d.inspectionRequired = .negated ∧ d.inspectionConclusionAvailable = .negated ∧
    d.statedConclusion = .negated

@[legal_model] def universalCandidate : Interpretation.Candidate Decision121 where
  id := "drug-inspection-art121-universal"
  provisionId := "cn_04_007:2019-12-01:121.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国药品管理法》第121条"
             scopeNote := "按“对假药、劣药的处罚决定”全称理解，不区分是否经过质量检验；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun d => duty121 d = .established

@[legal_model] def narrowCandidate : Interpretation.Candidate Decision121 where
  id := "drug-inspection-art121-inspection-required-only"
  provisionId := "cn_04_007:2019-12-01:121.1"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第121条限缩为依法需要检验情形的假设"
             scopeNote := "假设无需质量检验即可认定的假劣药案件不触发载明义务；条文未设该例外，仅作候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun d => narrowDuty121 d = .established

@[legal_model] def art121Interpretations (_ : Decision121) :
    List (Interpretation.Candidate Decision121) :=
  [universalCandidate, narrowCandidate]

@[legal_model] def art121InterpretationModel :
    LegalModel (Decision121 → List (Interpretation.Candidate Decision121)) :=
  LegalModel.mk
    { source := art121
      methods := [.literal, .systematic]
      supporting := [⟨art98p2, .relatedProvision, "假药认定情形可由标签、说明书等直接核查，本任务文本未展开各项；作为无需质量检验即可认定的背景。"⟩]
      conclusion := "第121条对无需检验即可认定假劣药的案件是否仍触发结论载明义务，存在全称适用与限缩适用两项并列候选解释，均待法学复核。"
      scopeNote := "两项候选均为未核验解释，均不进入现行规则集；本模型不选择任一作为现行结论，不认定规范空白或缺陷。"
      externalFacts := ["具体案件是否属于假药、劣药，是否依法需要质量检验以及是否已有检验结论。"] }
    art121Interpretations

/-- 防误报；不作为缺陷入库；待法学复核。
在无需检验且无质量检验结论的合成情形上，全称与限缩候选解释结论相反；
两项候选均未核验，不进入现行规则集。 -/
theorem art121Candidates_disagree_and_pending :
    art121InterpretationModel.expected noInspectionCase =
      [universalCandidate, narrowCandidate] ∧
    Interpretation.DisagreeOn noInspectionDomain
      universalCandidate.holds narrowCandidate.holds ∧
    universalCandidate.isCurrent = false ∧ narrowCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨noInspectionCase, by simp [noInspectionDomain, noInspectionCase], Or.inl ⟨?_, ?_⟩⟩
  · change duty121 noInspectionCase = .established
    decide
  · intro h
    change narrowDuty121 noInspectionCase = .established at h
    exact absurd h (by decide)

end CnLaw.Semantics.DrugAdministrationInspection
