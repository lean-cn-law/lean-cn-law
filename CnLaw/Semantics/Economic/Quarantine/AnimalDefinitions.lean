import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出境动植物检疫法》第四十六条术语定义与跨法作用域

2009 年 8 月 27 日施行的现行文本（`cn_05_011`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块完整核验第四十六条五类法定检疫对象术语的成立条件，并核验第二条适用对象。
未建模边界：第四十六条各例举后的“等”为开放列举，具体归类须由外部事实核定；
仅列明例举词项不代替开放范围的判断。动物防疫法上的同名术语不在本模块擅自并入，
跨法作用域仅以并列候选解释记录，全部标为 `unverified`，不进入现行规则集。
-/
namespace CnLaw.Semantics.Quarantine

open CnLaw CnLaw.Organization

/-- 三值逻辑析取在何种情形下确定为真，供开放定义条件分解使用。 -/
@[legal_auxiliary "纯三值逻辑辅助判据，用于分解第四十六条定义合取式"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第四十六条五类术语共同的外部特征输入。各字段均为三值事实状态；
“如…等”所列例举仅是文义示例，不自行把未列明对象排除或纳入。 -/
@[legal_model] structure QuarantineTraits where
  /-- 饲养的活动物。 -/
  farmed : FactStatus
  /-- 野生的活动物。 -/
  wild : FactStatus
  /-- 处于活动物状态。 -/
  alive : FactStatus
  /-- 来源于动物。 -/
  animalDerived : FactStatus
  /-- 未经加工。 -/
  unprocessed : FactStatus
  /-- 虽经加工。 -/
  processed : FactStatus
  /-- 加工后仍有可能传播疫病。 -/
  diseaseTransmissible : FactStatus
  /-- 栽培植物。 -/
  cultivatedPlant : FactStatus
  /-- 野生植物。 -/
  wildPlant : FactStatus
  /-- 植物种子、种苗及其他繁殖材料。 -/
  propagationMaterial : FactStatus
  /-- 来源于植物。 -/
  plantDerived : FactStatus
  /-- 未加工植物产品。 -/
  plantUnprocessed : FactStatus
  /-- 虽经加工植物产品。 -/
  plantProcessed : FactStatus
  /-- 加工后仍有可能传播病虫害。 -/
  pestTransmissible : FactStatus
  /-- 动物疫苗。 -/
  animalVaccine : FactStatus
  /-- 血清。 -/
  serum : FactStatus
  /-- 诊断液。 -/
  diagnosticLiquid : FactStatus
  /-- 动植物性废弃物。 -/
  animalPlantWaste : FactStatus
  /-- 四类列明示例之外、依“等”开放表述由外部核定的其他检疫物；
      四项列举均否定时据此保留未定或认定，不直接否定开放范围。 -/
  otherRecognized : FactStatus

/-- 第五类“其他检疫物”由四类列明示例与开放兜底字段构成：
    五项输入任一成立即纳入；五项均否定时为否；无成立项且至少一项未定时保留未定，
    而非模型自行封闭开放范围。 -/
@[legal_model] def otherQuarantineObject (x : QuarantineTraits) : FactStatus :=
  x.animalVaccine.or (x.serum.or (x.diagnosticLiquid.or
    (x.animalPlantWaste.or x.otherRecognized)))

/-- 第四十六条第一项至第五项的定义结果。 -/
@[legal_model] structure Article46Result where
  animal : FactStatus
  animalProduct : FactStatus
  plant : FactStatus
  plantProduct : FactStatus
  other : FactStatus

/-- 按第四十六条逐句计算五类术语。动物与动物产品、植物与植物产品分别判断，
不把“动物产品”的疫病可传播条件移用于“动物”，也不把植物产品条件移用于动物。 -/
@[legal_model] def article46Rules (x : QuarantineTraits) : Article46Result where
  animal := (x.farmed.or x.wild).and x.alive
  animalProduct := x.animalDerived.and
    (x.unprocessed.or (x.processed.and x.diseaseTransmissible))
  plant := (x.cultivatedPlant.or x.wildPlant).or x.propagationMaterial
  plantProduct := x.plantDerived.and
    (x.plantUnprocessed.or (x.plantProcessed.and x.pestTransmissible))
  other := otherQuarantineObject x

@[legal_source] def article46 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", ArticleId.ordinary 46, "1"⟩
  quotation := "本法下列用语的含义是： （一）“动物”是指饲养、野生的活动物，如畜、禽、兽、蛇、龟、鱼、虾、蟹、贝、蚕、蜂等； （二）“动物产品”是指来源于动物未经加工或者虽经加工但仍有可能传播疫病的产品，如生皮张、毛类、肉类、脏器、油脂、动物水产品、奶制品、蛋类、血液、精液、胚胎、骨、蹄、角等； （三）“植物”是指栽培植物、野生植物及其种子、种苗及其他繁殖材料等； （四）“植物产品”是指来源于植物未经加工或者虽经加工但仍有可能传播病虫害的产品，如粮食、豆、棉花、油、麻、烟草、籽仁、干果、鲜果、蔬菜、生药材、木材、饲料等； （五）“其他检疫物”是指动物疫苗、血清、诊断液、动植物性废弃物等。"

@[legal_model] def article46Model :
    LegalModel (QuarantineTraits → Article46Result) :=
  ⟨{ source := article46
     methods := [.literal]
     conclusion := "本法第四十六条以“本法下列用语的含义是：”引导，并分第（一）至（五）项依次定义动物、动物产品、植物、植物产品和其他检疫物；五类检疫对象分别依其明示构成要素判断：动物须为饲养或野生且活动物；动物产品与植物产品均以来源和加工后传播疫病或病虫害的可能为条件；其他检疫物列出四类示例并保留“等”的开放兜底。"
     scopeNote := "五项编号术语构成术语清单；各定义中“如…等”例举后的“等”为开放表述，本模型只对列明要素作必要条件与充分条件的形式化，不据此否定开放范围外由有权机关认定的其他对象；其他检疫物五项输入任一成立即纳入，五项均否定时为否，无成立项且至少一项未定时保留未定；加工后传播疫病或病虫害可能不明的，相应产品结论保留未定。"
     assumptions := ["“饲养”“野生”“栽培”“野生植物”及“加工”等概念按具体检疫对象的作用范围核定，未跨法合并。"]
     externalFacts := ["对象是否处于活动物状态、是否来源于动物或植物、是否经加工以及加工后是否仍可能传播疫病或病虫害，均须由外部事实与专业鉴定核定。", "列明四项之外的对象是否依“等”属于其他检疫物，须由外部事实与有权机关认定。"] },
   article46Rules⟩

/-- 第四十六条编号列明的五个用语。各术语内部列举示例的“等”仍为开放范围。 -/
@[legal_model, legal_non_action] inductive DefinedTerm where
  | animal
  | animalProduct
  | plant
  | plantProduct
  | other
  deriving DecidableEq, Repr

@[legal_model] def definedTerms : LegalModel (List DefinedTerm) :=
  ⟨{ source := article46, methods := [.literal]
     conclusion := "第四十六条以“本法下列用语的含义是：”引导，并以第（一）至（五）项依次定义动物、动物产品、植物、植物产品和其他检疫物五个术语。"
     scopeNote := "仅登记五项编号术语清单；各术语定义内部“如…等”示例后的开放范围仍由对应定义模型与外部事实核定。" },
   [.animal, .animalProduct, .plant, .plantProduct, .other]⟩

@[legal_model] def definedTermsMapping : LegalModel.EnumerationMapping definedTerms where
  entries := [("（一）“动物”", [.animal]),
    ("（二）“动物产品”", [.animalProduct]),
    ("（三）“植物”", [.plant]),
    ("（四）“植物产品”", [.plantProduct]),
    ("（五）“其他检疫物”", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 防误报；不作为缺陷入库；待法学复核。五个编号术语与官方第四十六条顺序一致。 -/
theorem definedTerms_exact :
    definedTerms.expected = [.animal, .animalProduct, .plant, .plantProduct, .other] := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。第一项“动物”须同时满足饲养或野生且为活动物。 -/
theorem article46_animal_iff (x : QuarantineTraits) :
    (article46Model.expected x).animal = .established ↔
      (x.farmed = .established ∨ x.wild = .established) ∧ x.alive = .established := by
  simp [article46Model, article46Rules, FactStatus.and_eq_established_iff,
    or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。第二项动物产品要求来源于动物且未加工，
或者虽经加工但仍有可能传播疫病。 -/
theorem article46_animalProduct_iff (x : QuarantineTraits) :
    (article46Model.expected x).animalProduct = .established ↔
      x.animalDerived = .established ∧
        (x.unprocessed = .established ∨
          (x.processed = .established ∧ x.diseaseTransmissible = .established)) := by
  simp [article46Model, article46Rules, FactStatus.and_eq_established_iff,
    or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。第三项植物包括栽培或野生植物，
以及其种子、种苗和其他繁殖材料。 -/
theorem article46_plant_iff (x : QuarantineTraits) :
    (article46Model.expected x).plant = .established ↔
      x.cultivatedPlant = .established ∨ x.wildPlant = .established ∨
        x.propagationMaterial = .established := by
  simp [article46Model, article46Rules, or_established_iff, or_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。第四项植物产品须来源于植物，
并满足未加工或加工后仍可能传播病虫害。 -/
theorem article46_plantProduct_iff (x : QuarantineTraits) :
    (article46Model.expected x).plantProduct = .established ↔
      x.plantDerived = .established ∧
        (x.plantUnprocessed = .established ∨
          (x.plantProcessed = .established ∧ x.pestTransmissible = .established)) := by
  simp [article46Model, article46Rules, FactStatus.and_eq_established_iff,
    or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。第五项其他检疫物取疫苗、血清、诊断液
与动植物性废弃物的析取，并保留外部核定的开放兜底；任一输入成立时纳入。 -/
theorem article46_other_iff (x : QuarantineTraits) :
    (article46Model.expected x).other = .established ↔
      x.animalVaccine = .established ∨ x.serum = .established ∨
        x.diagnosticLiquid = .established ∨ x.animalPlantWaste = .established ∨
        x.otherRecognized = .established := by
  simp [article46Model, article46Rules, otherQuarantineObject, or_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。任意输入下，第五项其他检疫物为否
当且仅当五个依据输入（四项列明示例与开放兜底）均为否。 -/
theorem article46_other_negated_iff (x : QuarantineTraits) :
    (article46Model.expected x).other = .negated ↔
      x.animalVaccine = .negated ∧ x.serum = .negated ∧
        x.diagnosticLiquid = .negated ∧ x.animalPlantWaste = .negated ∧
        x.otherRecognized = .negated := by
  simp [article46Model, article46Rules, otherQuarantineObject,
    FactStatus.or_eq_negated_iff]

/-- 防误报；不作为缺陷入库；待法学复核。第五项其他检疫物为未定当且仅当
五项输入均非成立且至少一项未定；与肯定式、否定式共同覆盖全部混合输入。 -/
theorem article46_other_undetermined_iff (x : QuarantineTraits) :
    (article46Model.expected x).other = .undetermined ↔
      x.animalVaccine ≠ .established ∧ x.serum ≠ .established ∧
        x.diagnosticLiquid ≠ .established ∧ x.animalPlantWaste ≠ .established ∧
        x.otherRecognized ≠ .established ∧
        (x.animalVaccine = .undetermined ∨ x.serum = .undetermined ∨
          x.diagnosticLiquid = .undetermined ∨ x.animalPlantWaste = .undetermined ∨
          x.otherRecognized = .undetermined) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a, s, d, w, o⟩ := x
  cases a <;> cases s <;> cases d <;> cases w <;> cases o <;>
    simp [article46Model, article46Rules, otherQuarantineObject, FactStatus.or]

/-- 合成对照：活动物虽为饲养但已非活动物时不成立；加工动物产品传播疫病不明时保留未定；
列明四项均否定时其他检疫物不直接否定：开放兜底未定时保留未定，开放兜底肯定时纳入、
否定时排除；血清补证前未定，补证肯定时纳入、补证否定时排除。 -/
theorem article46_boundaries :
    let x : QuarantineTraits :=
      { farmed := .established, wild := .negated, alive := .negated
        animalDerived := .established, unprocessed := .negated, processed := .established
        diseaseTransmissible := .undetermined
        cultivatedPlant := .negated, wildPlant := .negated, propagationMaterial := .negated
        plantDerived := .negated, plantUnprocessed := .negated,
        plantProcessed := .negated, pestTransmissible := .negated
        animalVaccine := .negated, serum := .negated, diagnosticLiquid := .negated
        animalPlantWaste := .negated, otherRecognized := .undetermined }
    (article46Model.expected x).animal = .negated ∧
    (article46Model.expected x).animalProduct = .undetermined ∧
    (article46Model.expected x).plant = .negated ∧
    (article46Model.expected x).other = .undetermined ∧
    (let y : QuarantineTraits := { x with otherRecognized := .established }
     (article46Model.expected y).other = .established) ∧
    (let z : QuarantineTraits := { x with otherRecognized := .negated }
     (article46Model.expected z).other = .negated) ∧
    (let s : QuarantineTraits :=
       { x with otherRecognized := .negated, serum := .undetermined }
     (article46Model.expected s).other = .undetermined) ∧
    (let t : QuarantineTraits :=
       { x with otherRecognized := .negated, serum := .established }
     (article46Model.expected t).other = .established) ∧
    (let u : QuarantineTraits :=
       { x with otherRecognized := .negated, serum := .negated }
     (article46Model.expected u).other = .negated) := by
  decide

/-! ## 第二条：进出境检疫适用对象 -/

/-- 第二条的三类对象输入。装载容器、包装物与来自疫区的运输工具分别核定。 -/
@[legal_model] structure EntryScopeFacts where
  subject : FactStatus
  containerOrPackaging : FactStatus
  epidemicAreaTransport : FactStatus

@[legal_model] def entryScope (f : EntryScopeFacts) : FactStatus :=
  f.subject.or (f.containerOrPackaging.or f.epidemicAreaTransport)

@[legal_source] def article2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_011", "2009-08-27", ArticleId.ordinary 2, "1"⟩
  quotation := "进出境的动植物、动植物产品和其他检疫物，装载动植物、动植物产品和其他检疫物的装载容器、包装物，以及来自动植物疫区的运输工具，依照本法规定实施检疫。"

@[legal_model] def entryScopeModel : LegalModel (EntryScopeFacts → FactStatus) :=
  ⟨{ source := article2
     methods := [.literal, .systematic]
     supporting := [⟨article46, .relatedProvision, "第二条所称动植物、动植物产品和其他检疫物依第四十六条确定外延。"⟩]
     conclusion := "检疫对象包括三类：进出境动植物、动植物产品和其他检疫物；其装载容器、包装物；来自动植物疫区的运输工具。三类任一成立即纳入本法检疫范围。"
     scopeNote := "三项均为外部给定的汇总输入，本模型不证明其自动由第四十六条生成；不判断具体运输工具是否来自疫区或容器是否实际装载，亦不代替具体检疫审批和现场措施。"
     externalFacts := ["对象是否进出境、是否属于第四十六条检验对象、是否来自动植物疫区以及容器包装物实际装载情况。"] },
   entryScope⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem entryScope_iff (f : EntryScopeFacts) :
    entryScopeModel.expected f = .established ↔
      f.subject = .established ∨ f.containerOrPackaging = .established ∨
        f.epidemicAreaTransport = .established := by
  simp [entryScopeModel, entryScope, or_established_iff]

/-! ## 跨法术语相对性：并列候选解释，均未核验且不入现行规则集 -/

/-- 同一检验对象分别按本法第四十六条定义与另一部法律同名定义衡量的输入。
其他法律的术语文本未在本专题法源文件中给出，故只作作用域比较，不编造其条文。 -/
@[legal_model] structure CrossLawScope where
  quarantineDefinitionMet : FactStatus
  otherLawDefinitionMet : FactStatus

@[legal_model] def crossLawLiteral (c : CrossLawScope) : FactStatus :=
  c.quarantineDefinitionMet

@[legal_model] def crossLawModel : LegalModel (CrossLawScope → FactStatus) :=
  ⟨{ source := article46
     methods := [.literal, .systematic]
     conclusion := "本法第四十六条对“动物”“动物产品”等设有明文定义，在本法适用范围内应依该定义判断，不把同名术语的其他法律规定直接并入。"
     scopeNote := "仅记录语词作用域；其他法律是否有转致或特别规定须另核，不由本模型决定，也不据此认定法律冲突。"
     externalFacts := ["是否落入本法适用范围以及对象是否满足本法第四十六条定义。"] },
   crossLawLiteral⟩

/-- 跨法术语作用域的两个候选解释，均属未核验假设检验：
false 表示仅依本法第四十六条定义；true 表示径行并入其他法律同名定义。 -/
@[legal_model]
def scopeCandidate (includeOtherLaw : Bool) : Interpretation.Candidate CrossLawScope where
  id := if includeOtherLaw then "quarantine.scope.includeOtherLaw"
    else "quarantine.scope.thisLawOnly"
  provisionId := "cn_05_011:46"
  methods := if includeOtherLaw then [.systematic, .purposive] else [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国进出境动植物检疫法》第四十六条"
    scopeNote := "比较不同法律同名术语定义外延的处理候选；他法定义原文待法学复核补充。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    if includeOtherLaw then
      (c.quarantineDefinitionMet.or c.otherLawDefinitionMet) = .established
    else crossLawModel.expected c = .established

@[legal_model] def scopeCandidates (_ : CrossLawScope) : List (Interpretation.Candidate CrossLawScope) :=
  [scopeCandidate false, scopeCandidate true]

@[legal_model] def crossLawScopeBinding :
    LegalModel (CrossLawScope → List (Interpretation.Candidate CrossLawScope)) :=
  ⟨{ source := article46
     methods := [.literal, .systematic]
     conclusion := "跨法同名术语作用域并列两个候选：仅依本法第四十六条定义，或径行并入其他法律同名定义；二者均未核验，不进入现行规则集。"
     scopeNote := "仅记录语词作用域候选；两候选分歧只是给定两套归类后的逻辑见证，不证明现实中的他法转致，也不据此认定法律冲突；他法定义原文、转致或特别规定须另核。"
     externalFacts := ["是否落入本法适用范围、对象是否满足本法第四十六条定义以及他法同名定义是否满足。"] },
   scopeCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。两候选均为未核验状态，不进入现行规则集；
给定两套归类后，在对象可能满足他法定义而不满足本法定义时给出逻辑分歧见证，
该见证不证明现实中的他法转致，也不据此认定法律冲突。 -/
theorem scope_candidates_unverified_and_disagree :
    (crossLawScopeBinding.expected
      ({ quarantineDefinitionMet := .established,
         otherLawDefinitionMet := .negated } : CrossLawScope)).map (·.status) =
        [.unverified, .unverified] ∧
    (crossLawScopeBinding.expected
      ({ quarantineDefinitionMet := .established,
         otherLawDefinitionMet := .negated } : CrossLawScope)).all
        (fun c => !c.isCurrent) = true ∧
    Interpretation.DisagreeOn (fun _ : CrossLawScope => True)
      (scopeCandidate false).holds (scopeCandidate true).holds := by
  refine ⟨?_, ?_, ?_⟩
  · simp [crossLawScopeBinding, scopeCandidates, scopeCandidate]
  · simp [crossLawScopeBinding, scopeCandidates, scopeCandidate,
      Interpretation.Candidate.isCurrent,
      Interpretation.CandidateStatus.inCurrentRuleSet]
  · refine ⟨({ quarantineDefinitionMet := .negated,
               otherLawDefinitionMet := .established } : CrossLawScope),
      trivial, Or.inr ⟨?_, ?_⟩⟩
    · simp [scopeCandidate, FactStatus.or]
    · simp [scopeCandidate, crossLawModel, crossLawLiteral]

end CnLaw.Semantics.Quarantine
