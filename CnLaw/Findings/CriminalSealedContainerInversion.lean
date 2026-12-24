import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《刑法》第264条 × 第270条：封缄物整体侵吞与启封取走内容物的多解释建模与法定刑倒挂证明

对应议题：`lean-cn-law/lean-cn-law#2803`。

涉及现行官方规范（均已逐字核对仓库语料 / 权威公报文本）：
- 《中华人民共和国刑法》（`cn_08_001`，2023-12-29《刑法修正案（十二）》修正，2024-03-01 施行）
  第 264 条（盗窃罪）、第 270 条第 1 款与第 3 款（侵占罪）、第 45 条（有期徒刑一般期限参考）。
- 《最高人民法院、最高人民检察院关于办理盗窃刑事案件适用法律若干问题的解释》
  （`法释〔2013〕8号`，2013-03-08 通过，2013-04-02 公布，2013-04-04 施行）第 1 条第 1 款。

说明：
1. 普通侵占罪（第 270 条）截至本模块核对时尚无全国统一的最高人民法院数额司法解释，
   故本模块以参数化结构 `EmbezzlementThresholds`（仅约束 `0 < largeFen < hugeFen`）表达，
   不捏造法定数字；涉企职务侵占罪（第 271 条，`法释〔2026〕6号`）系独立罪名，不在本模块范围。
2. 刑法学界与实务就“封缄物”占有归属存在多种学说。本模块依托 `CnLaw.Kernel.Interpretation`
   将“区分说（整体按侵占罪评价变体）”“整体归委托人占有说”“整体归受托人占有说”三项开放候选解释
   并列建模（均标注 `AuthorityKind.doctrinalOpinion`、`CandidateStatus.admissibleOpen`，不预设单一权威定性）。
   （若采区分说但主张整体拿走亦破坏委托人对内容物的占有而构成盗窃罪，其在二种行为上的定罪量刑
   与“整体归委托人占有说”一致，不再重复单列。）
3. 全部金额采用精确整数“分”（1 元 = 100 分），有期徒刑采用精确整数“月”，零浮点。
4. 全部公开定理零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零全局 `maxRecDepth` 放宽。
-/

namespace CnLaw.Findings.CriminalSealedContainerInversion

open CnLaw.Interpretation CnLaw.LawSource CnLaw.Organization

/-! ## 一、官方条文锚点 -/

def art264Source : SourceText :=
  .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 264 "1"
    "盗窃公私财物，数额较大的，或者多次盗窃、入户盗窃、携带凶器盗窃、扒窃的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"

def art270Para1Source : SourceText :=
  .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 270 "1"
    "将代为保管的他人财物非法占为己有，数额较大，拒不退还的，处二年以下有期徒刑、拘役或者罚金；数额巨大或者有其他严重情节的，处二年以上五年以下有期徒刑，并处罚金。"

def art270Para3Source : SourceText :=
  .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 270 "3"
    "本条罪，告诉的才处理。"

def art45Source : SourceText :=
  .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
    "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。"

def theftJI2013Art1Source : SourceText :=
  ⟨⟨.pending "spp_spc_theft_interp_2013"
      "最高人民法院、最高人民检察院关于办理盗窃刑事案件适用法律若干问题的解释",
    "2013-04-04", 1, "1"⟩,
   "盗窃公私财物价值一千元至三千元以上、三万元至十万元以上、三十万元至五十万元以上的，应当分别认定为刑法第二百六十四条规定的“数额较大”、“数额巨大”、“数额特别巨大”。"⟩

/-! ## 二、基础类型、数额门槛与法定刑档位 -/

/-- 保管人对封缄物的两种非法占有行为方式。 -/
inductive TakingMode where
  | takeWholeContainer   -- 将整只封缄容器连同内容物据为己有、拒不退还
  | openAndTakeContents  -- 擅自启封取走内容物、归还空容器
  deriving DecidableEq, Repr

/-- 封缄物占有归属的三类开放候选学说。 -/
inductive PossessionDoctrine where
  | distinctionWholeEmbezzlement  -- 区分说（整体按侵占罪评价变体）：整体→第270条，启封取走内容物→第264条
  | wholeBailorPossession         -- 整体归委托人占有说：两种方式均按第264条盗窃罪评价
  | wholeBaileePossession         -- 整体归受托人占有说：两种方式均按第270条侵占罪评价
  deriving DecidableEq, Repr

/-- `法释〔2013〕8号` 第 1 条授权各省确定的盗窃罪数额标准（单位：分）。 -/
structure TheftProvincialThresholds where
  largeFen : Int
  hugeFen : Int
  extraHugeFen : Int
  deriving DecidableEq, Repr

/-- 各省盗窃罪数额标准的法定幅度约束（1,000–3,000 元 / 3 万–10 万元 / 30 万–50 万元）。 -/
def TheftProvincialThresholds.valid (tt : TheftProvincialThresholds) : Prop :=
  100_000 ≤ tt.largeFen ∧ tt.largeFen ≤ 300_000 ∧
  3_000_000 ≤ tt.hugeFen ∧ tt.hugeFen ≤ 10_000_000 ∧
  30_000_000 ≤ tt.extraHugeFen ∧ tt.extraHugeFen ≤ 50_000_000

/-- 任何符合 `法释〔2013〕8号` 第 1 条的省级盗窃标准均严格递增分离。 -/
theorem theftThresholds_strictly_ordered (tt : TheftProvincialThresholds) (h : tt.valid) :
    0 < tt.largeFen ∧ tt.largeFen < tt.hugeFen ∧ tt.hugeFen < tt.extraHugeFen := by
  unfold TheftProvincialThresholds.valid at h
  omega

/-- 普通侵占罪（第 270 条）数额标准参数（单位：分）。因缺乏全国统一司法解释，仅约束严格递增。 -/
structure EmbezzlementThresholds where
  largeFen : Int
  hugeFen : Int
  deriving DecidableEq, Repr

def EmbezzlementThresholds.valid (et : EmbezzlementThresholds) : Prop :=
  0 < et.largeFen ∧ et.largeFen < et.hugeFen

/-- 罪名类别。 -/
inductive Offence where
  | none
  | embezzlementArt270
  | theftArt264
  deriving DecidableEq, Repr

/-- 数额档位。 -/
inductive AmountTier where
  | belowThreshold
  | large
  | huge
  | extraHuge
  deriving DecidableEq, Repr

/-- 法定刑与追诉程序画像。
`fixedTermMaxMonths = none` 忠实反映第 264 条“十年以上有期徒刑或者无期徒刑”自身未列有期徒刑数字上限
（一般上限另受第 45 条“十五年以下”等总则条款约束）。 -/
structure SentencingProfile where
  offence : Offence
  tier : AmountTier
  fixedTermMinMonths : Nat
  fixedTermMaxMonths : Option Nat
  allowsLife : Bool
  complaintRequired : Bool
  mandatoryPropertyPenalty : Bool
  allowsNonCustodialOrFineOnly : Bool
  deriving DecidableEq, Repr

/-- 第 270 条第 1、3 款普通侵占罪法定刑与程序画像（仅数额通道）。 -/
def embezzlementProfile (et : EmbezzlementThresholds) (valFen : Int) : SentencingProfile :=
  if valFen < et.largeFen then
    { offence := .none
      tier := .belowThreshold
      fixedTermMinMonths := 0
      fixedTermMaxMonths := some 0
      allowsLife := false
      complaintRequired := false
      mandatoryPropertyPenalty := false
      allowsNonCustodialOrFineOnly := false }
  else if valFen < et.hugeFen then
    { offence := .embezzlementArt270
      tier := .large
      fixedTermMinMonths := 0
      fixedTermMaxMonths := some 24
      allowsLife := false
      complaintRequired := true
      mandatoryPropertyPenalty := false
      allowsNonCustodialOrFineOnly := true }
  else
    { offence := .embezzlementArt270
      tier := .huge
      fixedTermMinMonths := 24
      fixedTermMaxMonths := some 60
      allowsLife := false
      complaintRequired := true
      mandatoryPropertyPenalty := true
      allowsNonCustodialOrFineOnly := false }

/-- 第 264 条盗窃罪法定刑与程序画像（仅数额通道，不含多次/入户/携凶器/扒窃等特殊入罪情形）。 -/
def theftProfile (tt : TheftProvincialThresholds) (valFen : Int) : SentencingProfile :=
  if valFen < tt.largeFen then
    { offence := .none
      tier := .belowThreshold
      fixedTermMinMonths := 0
      fixedTermMaxMonths := some 0
      allowsLife := false
      complaintRequired := false
      mandatoryPropertyPenalty := false
      allowsNonCustodialOrFineOnly := false }
  else if valFen < tt.hugeFen then
    { offence := .theftArt264
      tier := .large
      fixedTermMinMonths := 0
      fixedTermMaxMonths := some 36
      allowsLife := false
      complaintRequired := false
      mandatoryPropertyPenalty := false
      allowsNonCustodialOrFineOnly := true }
  else if valFen < tt.extraHugeFen then
    { offence := .theftArt264
      tier := .huge
      fixedTermMinMonths := 36
      fixedTermMaxMonths := some 120
      allowsLife := false
      complaintRequired := false
      mandatoryPropertyPenalty := true
      allowsNonCustodialOrFineOnly := false }
  else
    { offence := .theftArt264
      tier := .extraHuge
      fixedTermMinMonths := 120
      fixedTermMaxMonths := none
      allowsLife := true
      complaintRequired := false
      mandatoryPropertyPenalty := true
      allowsNonCustodialOrFineOnly := false }

/-- 按所采占有学说计算封缄物行为的法定刑与追诉程序画像。 -/
def evaluateCase (d : PossessionDoctrine) (tt : TheftProvincialThresholds)
    (et : EmbezzlementThresholds) (containerFen contentsFen : Int)
    (mode : TakingMode) : SentencingProfile :=
  match d, mode with
  | .distinctionWholeEmbezzlement, .takeWholeContainer =>
      embezzlementProfile et (containerFen + contentsFen)
  | .distinctionWholeEmbezzlement, .openAndTakeContents =>
      theftProfile tt contentsFen
  | .wholeBailorPossession, .takeWholeContainer =>
      theftProfile tt (containerFen + contentsFen)
  | .wholeBailorPossession, .openAndTakeContents =>
      theftProfile tt contentsFen
  | .wholeBaileePossession, .takeWholeContainer =>
      embezzlementProfile et (containerFen + contentsFen)
  | .wholeBaileePossession, .openAndTakeContents =>
      embezzlementProfile et contentsFen

/-! ## 三、强克莱尼三值事实要件与程序门槛 -/

/-- 封缄物案件的事实认定三值输入。 -/
structure SealedContainerFacts where
  entrustedCustody : FactStatus
  sealedContainer : FactStatus
  illegalAppropriation : FactStatus
  refusalToReturn : FactStatus
  brokeSealToExtract : FactStatus
  complaintFiled : FactStatus
  deriving DecidableEq, Repr

/-- 第 270 条第 1 款代为保管封缄物侵占的事实要件合取。 -/
def art270WholeQualification (f : SealedContainerFacts) : FactStatus :=
  FactStatus.all [f.entrustedCustody, f.sealedContainer, f.illegalAppropriation, f.refusalToReturn]

/-- 区分说下启封取走内容物构成第 264 条盗窃的事实要件合取。 -/
def art264ContentsQualification (f : SealedContainerFacts) : FactStatus :=
  FactStatus.all [f.entrustedCustody, f.sealedContainer, f.illegalAppropriation, f.brokeSealToExtract]

/-- 追诉程序启动状态：第 270 条须被害人告诉（第 3 款），第 264 条为公诉犯罪。 -/
def prosecutionProceeds (offence : Offence) (f : SealedContainerFacts) : FactStatus :=
  match offence with
  | .embezzlementArt270 => f.complaintFiled
  | .theftArt264 => .established
  | .none => .negated

theorem art270WholeQualification_established_iff (f : SealedContainerFacts) :
    art270WholeQualification f = .established ↔
      f.entrustedCustody = .established ∧
      f.sealedContainer = .established ∧
      f.illegalAppropriation = .established ∧
      f.refusalToReturn = .established := by
  simp [art270WholeQualification, FactStatus.all_eq_established_iff]

theorem art270WholeQualification_negated_iff (f : SealedContainerFacts) :
    art270WholeQualification f = .negated ↔
      f.entrustedCustody = .negated ∨
      f.sealedContainer = .negated ∨
      f.illegalAppropriation = .negated ∨
      f.refusalToReturn = .negated := by
  unfold art270WholeQualification
  rw [FactStatus.all_eq_negated_iff]
  constructor
  · rintro ⟨x, hx, hneg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hneg]
  · intro h
    rcases h with h | h | h | h
    · exact ⟨f.entrustedCustody, by simp, h⟩
    · exact ⟨f.sealedContainer, by simp, h⟩
    · exact ⟨f.illegalAppropriation, by simp, h⟩
    · exact ⟨f.refusalToReturn, by simp, h⟩

theorem art270WholeQualification_undetermined_iff (f : SealedContainerFacts) :
    art270WholeQualification f = .undetermined ↔
      (f.entrustedCustody ≠ .negated ∧ f.sealedContainer ≠ .negated ∧
       f.illegalAppropriation ≠ .negated ∧ f.refusalToReturn ≠ .negated) ∧
      (f.entrustedCustody = .undetermined ∨ f.sealedContainer = .undetermined ∨
       f.illegalAppropriation = .undetermined ∨ f.refusalToReturn = .undetermined) := by
  unfold art270WholeQualification
  rw [FactStatus.all_eq_undetermined_iff]
  constructor
  · rintro ⟨hno, ⟨x, hx, hund⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine ⟨⟨hno _ (by simp), hno _ (by simp), hno _ (by simp), hno _ (by simp)⟩, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hund]
  · rintro ⟨⟨h1, h2, h3, h4⟩, hu⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rcases hu with hu | hu | hu | hu
      · exact ⟨f.entrustedCustody, by simp, hu⟩
      · exact ⟨f.sealedContainer, by simp, hu⟩
      · exact ⟨f.illegalAppropriation, by simp, hu⟩
      · exact ⟨f.refusalToReturn, by simp, hu⟩

theorem art264ContentsQualification_established_iff (f : SealedContainerFacts) :
    art264ContentsQualification f = .established ↔
      f.entrustedCustody = .established ∧
      f.sealedContainer = .established ∧
      f.illegalAppropriation = .established ∧
      f.brokeSealToExtract = .established := by
  simp [art264ContentsQualification, FactStatus.all_eq_established_iff]

theorem art264ContentsQualification_negated_iff (f : SealedContainerFacts) :
    art264ContentsQualification f = .negated ↔
      f.entrustedCustody = .negated ∨
      f.sealedContainer = .negated ∨
      f.illegalAppropriation = .negated ∨
      f.brokeSealToExtract = .negated := by
  unfold art264ContentsQualification
  rw [FactStatus.all_eq_negated_iff]
  constructor
  · rintro ⟨x, hx, hneg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hneg]
  · intro h
    rcases h with h | h | h | h
    · exact ⟨f.entrustedCustody, by simp, h⟩
    · exact ⟨f.sealedContainer, by simp, h⟩
    · exact ⟨f.illegalAppropriation, by simp, h⟩
    · exact ⟨f.brokeSealToExtract, by simp, h⟩

theorem art264ContentsQualification_undetermined_iff (f : SealedContainerFacts) :
    art264ContentsQualification f = .undetermined ↔
      (f.entrustedCustody ≠ .negated ∧ f.sealedContainer ≠ .negated ∧
       f.illegalAppropriation ≠ .negated ∧ f.brokeSealToExtract ≠ .negated) ∧
      (f.entrustedCustody = .undetermined ∨ f.sealedContainer = .undetermined ∨
       f.illegalAppropriation = .undetermined ∨ f.brokeSealToExtract = .undetermined) := by
  unfold art264ContentsQualification
  rw [FactStatus.all_eq_undetermined_iff]
  constructor
  · rintro ⟨hno, ⟨x, hx, hund⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine ⟨⟨hno _ (by simp), hno _ (by simp), hno _ (by simp), hno _ (by simp)⟩, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hund]
  · rintro ⟨⟨h1, h2, h3, h4⟩, hu⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rcases hu with hu | hu | hu | hu
      · exact ⟨f.entrustedCustody, by simp, hu⟩
      · exact ⟨f.sealedContainer, by simp, hu⟩
      · exact ⟨f.illegalAppropriation, by simp, hu⟩
      · exact ⟨f.brokeSealToExtract, by simp, hu⟩

theorem prosecutionProceeds_exact (f : SealedContainerFacts) :
    prosecutionProceeds .embezzlementArt270 f = f.complaintFiled ∧
    prosecutionProceeds .theftArt264 f = .established ∧
    prosecutionProceeds .none f = .negated := by
  simp [prosecutionProceeds]

/-- 强克莱尼混态见证：当 `refusalToReturn` 明确否定时，即便 `entrustedCustody` 待核，
整体仍直接返回 `.negated`；无明确否定且存在待核要件时，返回 `.undetermined`。 -/
theorem strongKleene_mixed_witness :
    art270WholeQualification
      ⟨.undetermined, .established, .established, .negated, .negated, .established⟩ = .negated ∧
    art270WholeQualification
      ⟨.established, .established, .established, .undetermined, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 四、法定刑封顶与议题 #2803 倒挂证明 -/

/-- 第 270 条在任意数额下有期徒刑最高均不超过 60 个月（5 年），不含无期徒刑，且入罪后须告诉才处理。 -/
theorem embezzlement_always_capped_at_60_months (et : EmbezzlementThresholds) (valFen : Int) :
    let p := embezzlementProfile et valFen
    p.allowsLife = false ∧
    (∃ m, p.fixedTermMaxMonths = some m ∧ m ≤ 60) ∧
    (p.tier ≠ .belowThreshold → p.complaintRequired = true) := by
  unfold embezzlementProfile
  split
  · simp
  · split
    · exact ⟨rfl, ⟨24, rfl, by omega⟩, fun _ => rfl⟩
    · exact ⟨rfl, ⟨60, rfl, by omega⟩, fun _ => rfl⟩

/-- 议题 #2803 所举 30 万元（30,000,000 分）典型场景见证（对任意非负容器价值均成立）：
在“区分说（整体侵占变体）”下，整体据为己有最高 5 年且须告诉才处理；
仅启封取走内容物则落入第 264 条“数额特别巨大”，10 年以上至无期徒刑且为公诉犯罪。 -/
theorem issue2803_witness_300k_inversion (containerFen : Int) (hCont : 0 ≤ containerFen) :
    let tt : TheftProvincialThresholds := ⟨100_000, 3_000_000, 30_000_000⟩
    let et : EmbezzlementThresholds := ⟨1_000_000, 10_000_000⟩
    let whole := evaluateCase .distinctionWholeEmbezzlement tt et containerFen 30_000_000 .takeWholeContainer
    let contents := evaluateCase .distinctionWholeEmbezzlement tt et containerFen 30_000_000 .openAndTakeContents
    whole.offence = .embezzlementArt270 ∧
    whole.tier = .huge ∧
    whole.fixedTermMinMonths = 24 ∧
    whole.fixedTermMaxMonths = some 60 ∧
    whole.allowsLife = false ∧
    whole.complaintRequired = true ∧
    contents.offence = .theftArt264 ∧
    contents.tier = .extraHuge ∧
    contents.fixedTermMinMonths = 120 ∧
    contents.fixedTermMaxMonths = none ∧
    contents.allowsLife = true ∧
    contents.complaintRequired = false ∧
    60 < contents.fixedTermMinMonths := by
  intro tt et whole contents
  have hW1 : ¬ (containerFen + 30_000_000 < 1_000_000) := by omega
  have hW2 : ¬ (containerFen + 30_000_000 < 10_000_000) := by omega
  simp [whole, contents, evaluateCase, embezzlementProfile, theftProfile, tt, et, hW1, hW2]

/-- 法定刑上限严格轻于判定（或无无期徒刑对可判无期徒刑，或有期上限严格更低）。 -/
def strictlyLighterCeiling (a b : SentencingProfile) : Prop :=
  (a.allowsLife = false ∧ b.allowsLife = true) ∨
  (∃ am bm, a.fixedTermMaxMonths = some am ∧ b.fixedTermMaxMonths = some bm ∧ am < bm)

/-- 法定刑与程序不倒挂判定（`a` 为整体行为，`b` 为仅取内容物行为）。
当两类行为均构成犯罪（`b.offence ≠ .none`）时，整体行为不得在追诉程序上反为自诉而部分行为为公诉。 -/
def notLighterThan (a b : SentencingProfile) : Prop :=
  (b.allowsLife = true → a.allowsLife = true) ∧
  (match a.fixedTermMaxMonths, b.fixedTermMaxMonths with
   | some am, some bm => bm ≤ am
   | none, _ => True
   | some _, none => False) ∧
  b.fixedTermMinMonths ≤ a.fixedTermMinMonths ∧
  (b.offence ≠ .none → a.complaintRequired = true → b.complaintRequired = true)

/-- 全称倒挂定理（区分说整体侵占变体）：对任意合法省级盗窃标准 `tt`、任意合法侵占标准 `et`、
任意 `containerFen ≥ 0` 及任意 `contentsFen ≥ tt.hugeFen`，整体侵吞的法定刑上限严格低于启封取走内容物
（侵占封顶 60 个月 `< 120` 个月）；一旦整体达到侵占入罪线，追诉程序亦由公诉倒挂为自诉（告诉才处理）。 -/
theorem distinction_universal_inversion_at_huge_or_above
    (tt : TheftProvincialThresholds) (et : EmbezzlementThresholds)
    (hTT : tt.valid) (_hET : et.valid)
    (containerFen contentsFen : Int)
    (_hCont : 0 ≤ containerFen)
    (hContents : tt.hugeFen ≤ contentsFen) :
    let whole := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .takeWholeContainer
    let contents := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .openAndTakeContents
    strictlyLighterCeiling whole contents ∧
    (whole.tier ≠ .belowThreshold → whole.complaintRequired = true ∧ contents.complaintRequired = false) := by
  intro whole contents
  have ⟨hLPos, hLH, hHE⟩ := theftThresholds_strictly_ordered tt hTT
  have ⟨hLifeW, ⟨mW, hMaxW, hmWLe⟩, hCompW⟩ := embezzlement_always_capped_at_60_months et (containerFen + contentsFen)
  have hNotLtLarge : ¬ (contentsFen < tt.largeFen) := by omega
  have hNotLtHuge : ¬ (contentsFen < tt.hugeFen) := by omega
  have hWholeEq : whole = embezzlementProfile et (containerFen + contentsFen) := rfl
  have hContentsEq : contents = theftProfile tt contentsFen := rfl
  by_cases hExtra : contentsFen < tt.extraHugeFen
  · have hC : contents.fixedTermMaxMonths = some 120 ∧ contents.complaintRequired = false := by
      simp [hContentsEq, theftProfile, hNotLtLarge, hNotLtHuge, hExtra]
    refine ⟨Or.inr ⟨mW, 120, by simpa [hWholeEq] using hMaxW, hC.1, by omega⟩, ?_⟩
    intro hne
    exact ⟨by simpa [hWholeEq] using hCompW (by simpa [hWholeEq] using hne), hC.2⟩
  · have hC : contents.allowsLife = true ∧ contents.complaintRequired = false := by
      simp [hContentsEq, theftProfile, hNotLtLarge, hNotLtHuge, hExtra]
    refine ⟨Or.inl ⟨by simpa [hWholeEq] using hLifeW, hC.1⟩, ?_⟩
    intro hne
    exact ⟨by simpa [hWholeEq] using hCompW (by simpa [hWholeEq] using hne), hC.2⟩

/-- 特别巨大档下限倍差倒挂：当 `contentsFen ≥ tt.extraHugeFen` 时，整体侵占最高刑（≤ 60 个月）
不足启封盗窃最低刑（120 个月）的一半，且前者无无期徒刑而后者可至无期徒刑。 -/
theorem distinction_severe_floor_doubling_at_extraHuge
    (tt : TheftProvincialThresholds) (et : EmbezzlementThresholds)
    (hTT : tt.valid) (_hET : et.valid)
    (containerFen contentsFen : Int)
    (_hCont : 0 ≤ containerFen)
    (hContents : tt.extraHugeFen ≤ contentsFen) :
    let whole := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .takeWholeContainer
    let contents := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .openAndTakeContents
    (∃ mW, whole.fixedTermMaxMonths = some mW ∧ 2 * mW ≤ contents.fixedTermMinMonths) ∧
    whole.allowsLife = false ∧
    contents.allowsLife = true ∧
    contents.complaintRequired = false := by
  intro whole contents
  have ⟨hLPos, hLH, hHE⟩ := theftThresholds_strictly_ordered tt hTT
  have ⟨hLifeW, ⟨mW, hMaxW, hmWLe⟩, _⟩ := embezzlement_always_capped_at_60_months et (containerFen + contentsFen)
  have hNotLtLarge : ¬ (contentsFen < tt.largeFen) := by omega
  have hNotLtHuge : ¬ (contentsFen < tt.hugeFen) := by omega
  have hNotLtExtra : ¬ (contentsFen < tt.extraHugeFen) := by omega
  have hC : contents.fixedTermMinMonths = 120 ∧ contents.allowsLife = true ∧ contents.complaintRequired = false := by
    simp [contents, evaluateCase, theftProfile, hNotLtLarge, hNotLtHuge, hNotLtExtra]
  refine ⟨⟨mW, hMaxW, by omega⟩, hLifeW, hC.2.1, hC.2.2⟩

/-- 数额较大档亦有倒挂：只要 `tt.largeFen ≤ contentsFen < tt.hugeFen` 且整体尚未达侵占“数额巨大”，
整体侵占最高 24 个月（或未入罪为 0），低于启封盗窃最高 36 个月。 -/
theorem distinction_large_tier_inversion
    (tt : TheftProvincialThresholds) (et : EmbezzlementThresholds)
    (hTT : tt.valid)
    (containerFen contentsFen : Int)
    (hLow : tt.largeFen ≤ contentsFen)
    (hHigh : contentsFen < tt.hugeFen)
    (hWholeBelowHuge : containerFen + contentsFen < et.hugeFen) :
    let whole := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .takeWholeContainer
    let contents := evaluateCase .distinctionWholeEmbezzlement tt et containerFen contentsFen .openAndTakeContents
    strictlyLighterCeiling whole contents := by
  intro whole contents
  have ⟨_, _, hHE⟩ := theftThresholds_strictly_ordered tt hTT
  have hNotLtLarge : ¬ (contentsFen < tt.largeFen) := by omega
  have hCMax : contents.fixedTermMaxMonths = some 36 := by
    simp [contents, evaluateCase, theftProfile, hNotLtLarge, hHigh]
  change strictlyLighterCeiling (embezzlementProfile et (containerFen + contentsFen)) contents
  by_cases hW1 : containerFen + contentsFen < et.largeFen
  · have hWMax : (embezzlementProfile et (containerFen + contentsFen)).fixedTermMaxMonths = some 0 := by
      simp [embezzlementProfile, hW1]
    exact Or.inr ⟨0, 36, hWMax, hCMax, by omega⟩
  · have hWMax : (embezzlementProfile et (containerFen + contentsFen)).fixedTermMaxMonths = some 24 := by
      simp [embezzlementProfile, hW1, hWholeBelowHuge]
    exact Or.inr ⟨24, 36, hWMax, hCMax, by omega⟩

/-! ## 五、统一占有规则消除倒挂证明（对应议题 #2803 修法/解释方向） -/

/-- 若统一采“整体归委托人占有说”（两种行为均依第 264 条评价），则对任意合法数额门槛及任意非负价值，
整体行为法定刑与程序严格不轻于仅取内容物行为，倒挂被全称消除。 -/
theorem wholeBailor_no_inversion
    (tt : TheftProvincialThresholds) (et : EmbezzlementThresholds)
    (containerFen contentsFen : Int) (hCont : 0 ≤ containerFen) :
    notLighterThan
      (evaluateCase .wholeBailorPossession tt et containerFen contentsFen .takeWholeContainer)
      (evaluateCase .wholeBailorPossession tt et containerFen contentsFen .openAndTakeContents) := by
  change notLighterThan (theftProfile tt (containerFen + contentsFen)) (theftProfile tt contentsFen)
  unfold theftProfile notLighterThan
  by_cases ha1 : containerFen + contentsFen < tt.largeFen <;>
    by_cases ha2 : containerFen + contentsFen < tt.hugeFen <;>
    by_cases ha3 : containerFen + contentsFen < tt.extraHugeFen <;>
    by_cases hb1 : contentsFen < tt.largeFen <;>
    by_cases hb2 : contentsFen < tt.hugeFen <;>
    by_cases hb3 : contentsFen < tt.extraHugeFen <;>
    simp [ha1, ha2, ha3, hb1, hb2, hb3] <;> omega

/-- 若统一采“整体归受托人占有说”（两种行为均依第 270 条评价），则对任意合法数额门槛及任意非负价值，
整体行为法定刑与程序严格不轻于仅取内容物行为，倒挂亦被全称消除。 -/
theorem wholeBailee_no_inversion
    (tt : TheftProvincialThresholds) (et : EmbezzlementThresholds)
    (containerFen contentsFen : Int) (hCont : 0 ≤ containerFen) :
    notLighterThan
      (evaluateCase .wholeBaileePossession tt et containerFen contentsFen .takeWholeContainer)
      (evaluateCase .wholeBaileePossession tt et containerFen contentsFen .openAndTakeContents) := by
  change notLighterThan (embezzlementProfile et (containerFen + contentsFen)) (embezzlementProfile et contentsFen)
  unfold embezzlementProfile notLighterThan
  by_cases ha1 : containerFen + contentsFen < et.largeFen <;>
    by_cases ha2 : containerFen + contentsFen < et.hugeFen <;>
    by_cases hb1 : contentsFen < et.largeFen <;>
    by_cases hb2 : contentsFen < et.hugeFen <;>
    simp [ha1, ha2, hb1, hb2] <;> omega

/-! ## 六、`CnLaw.Kernel.Interpretation` 多解释分歧与非稳健性证明 -/

/-- 封缄物案件数额与门槛场景。 -/
structure SealedScenario where
  tt : TheftProvincialThresholds
  et : EmbezzlementThresholds
  containerFen : Int
  contentsFen : Int
  deriving DecidableEq, Repr

/-- 目标适用域：合法省级盗窃标准、合法侵占标准、非负容器价值、内容物至少达省级“数额巨大”。 -/
def validScenario (s : SealedScenario) : Prop :=
  s.tt.valid ∧ s.et.valid ∧ 0 ≤ s.containerFen ∧ s.tt.hugeFen ≤ s.contentsFen

/-- 在指定学说下，该场景是否出现“整体法定刑上限严格低于启封取走内容物”的倒挂。 -/
def inversionHolds (d : PossessionDoctrine) (s : SealedScenario) : Prop :=
  strictlyLighterCeiling
    (evaluateCase d s.tt s.et s.containerFen s.contentsFen .takeWholeContainer)
    (evaluateCase d s.tt s.et s.containerFen s.contentsFen .openAndTakeContents)

private def mkDoctrineCandidate (id : String) (title note : String)
    (d : PossessionDoctrine) : Candidate SealedScenario :=
  { id := id
    provisionId := "cn_08_001#art264_art270"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := title
               scopeNote := note }
    status := .admissibleOpen
    applies := validScenario
    holds := inversionHolds d }

/-- 候选解释一：区分说（整体按侵占罪评价变体）。 -/
def distinctionCandidate : Candidate SealedScenario :=
  mkDoctrineCandidate
    "sealed-distinction-whole-embezzlement"
    "封缄物区分说（整体按第270条侵占罪、启封取走内容物按第264条盗窃罪评价变体）"
    "学理与实务争议解释之一，尚未获全国统一有权解释定性；不预设其为唯一现行法解。"
    .distinctionWholeEmbezzlement

/-- 候选解释二：整体归委托人占有说（两种方式均按第 264 条盗窃罪评价）。 -/
def wholeBailorCandidate : Candidate SealedScenario :=
  mkDoctrineCandidate
    "sealed-whole-bailor-possession"
    "封缄物整体归委托人占有说（统一按第264条盗窃罪评价）"
    "学理与实务争议解释之一，尚未获全国统一有权解释定性。"
    .wholeBailorPossession

/-- 候选解释三：整体归受托人占有说（两种方式均按第 270 条侵占罪评价）。 -/
def wholeBaileeCandidate : Candidate SealedScenario :=
  mkDoctrineCandidate
    "sealed-whole-bailee-possession"
    "封缄物整体归受托人占有说（统一按第270条侵占罪评价）"
    "学理与实务争议解释之一，尚未获全国统一有权解释定性。"
    .wholeBaileePossession

/-- 现行开放学说集合（均属 `admissibleOpen` 且均未获统一司法解释终局定性）。 -/
def doctrinalCandidates : List (Candidate SealedScenario) :=
  [distinctionCandidate, wholeBailorCandidate, wholeBaileeCandidate]

/-- 30 万元封缄物基准场景见证。 -/
def sampleScenario300k : SealedScenario :=
  { tt := ⟨100_000, 3_000_000, 30_000_000⟩
    et := ⟨1_000_000, 10_000_000⟩
    containerFen := 0
    contentsFen := 30_000_000 }

theorem sampleScenario300k_valid : validScenario sampleScenario300k := by
  simp [validScenario, TheftProvincialThresholds.valid, EmbezzlementThresholds.valid, sampleScenario300k]

private theorem not_strictlyLighterCeiling_of_notLighterThan
    {a b : SentencingProfile} (h : notLighterThan a b) :
    ¬ strictlyLighterCeiling a b := by
  intro hlt
  rcases h with ⟨hLife, hMax, _, _⟩
  rcases hlt with ⟨haF, hbT⟩ | ⟨am, bm, haM, hbM, hltM⟩
  · have := hLife hbT
    rw [haF] at this
    cases this
  · simp [haM, hbM] at hMax
    omega

theorem distinction_inversion_on_sample : distinctionCandidate.holds sampleScenario300k :=
  (distinction_universal_inversion_at_huge_or_above
    sampleScenario300k.tt sampleScenario300k.et
    sampleScenario300k_valid.1 sampleScenario300k_valid.2.1
    0 30_000_000 (by omega) sampleScenario300k_valid.2.2.2).1

theorem wholeBailor_no_inversion_on_all (s : SealedScenario) (hs : validScenario s) :
    ¬ wholeBailorCandidate.holds s :=
  not_strictlyLighterCeiling_of_notLighterThan
    (wholeBailor_no_inversion s.tt s.et s.containerFen s.contentsFen hs.2.2.1)

theorem wholeBailee_no_inversion_on_all (s : SealedScenario) (hs : validScenario s) :
    ¬ wholeBaileeCandidate.holds s :=
  not_strictlyLighterCeiling_of_notLighterThan
    (wholeBailee_no_inversion s.tt s.et s.containerFen s.contentsFen hs.2.2.1)

/-- 区分说与整体归委托人占有说在目标适用域上产生实质分歧。 -/
theorem disagree_distinction_vs_wholeBailor :
    DisagreeOn validScenario distinctionCandidate.holds wholeBailorCandidate.holds :=
  ⟨sampleScenario300k, sampleScenario300k_valid,
    Or.inl ⟨distinction_inversion_on_sample,
      wholeBailor_no_inversion_on_all sampleScenario300k sampleScenario300k_valid⟩⟩

/-- 区分说与整体归受托人占有说在目标适用域上产生实质分歧。 -/
theorem disagree_distinction_vs_wholeBailee :
    DisagreeOn validScenario distinctionCandidate.holds wholeBaileeCandidate.holds :=
  ⟨sampleScenario300k, sampleScenario300k_valid,
    Or.inl ⟨distinction_inversion_on_sample,
      wholeBailee_no_inversion_on_all sampleScenario300k sampleScenario300k_valid⟩⟩

/-- 两种统一占有学说在“是否发生倒挂”这一命题上语义等价（均无倒挂）。 -/
theorem wholeBailor_and_wholeBailee_agree_no_inversion :
    EquivalentOn validScenario wholeBailorCandidate.holds wholeBaileeCandidate.holds := by
  intro s hs
  constructor
  · intro h; exact False.elim (wholeBailor_no_inversion_on_all s hs h)
  · intro h; exact False.elim (wholeBailee_no_inversion_on_all s hs h)

/-- 跨解释非稳健性定理（正向）：“存在法定刑上限倒挂”并非在三类开放学说上均成立——
整体归委托人占有说与整体归受托人占有说均不存在该倒挂。 -/
theorem inversion_not_robust_across_doctrines :
    ¬ RobustPropertyOn validScenario doctrinalCandidates
        (fun holds => ∃ s, validScenario s ∧ holds s) :=
  single_branch_failure_refutes_robustOn
    validScenario doctrinalCandidates wholeBailorCandidate
    (fun holds => ∃ s, validScenario s ∧ holds s)
    (by simp [doctrinalCandidates])
    (by rfl)
    (fun _ hx => hx)
    (by
      intro ⟨s, hs, hh⟩
      exact wholeBailor_no_inversion_on_all s hs hh)

/-- 跨解释非稳健性定理（反向）：“绝不出现法定刑上限倒挂”亦非在三类开放学说上均成立——
一旦实务采纳区分说（整体按侵占评价变体），在 `contentsFen ≥ tt.hugeFen` 全域均必然倒挂。
由此严格证明：议题 #2803 所涉倒挂属于依赖占有学说选择的条件性规范冲突，需通过有权司法解释或立法修正消除分歧。 -/
theorem no_inversion_not_robust_across_doctrines :
    ¬ RobustPropertyOn validScenario doctrinalCandidates
        (fun holds => ∀ s, validScenario s → ¬ holds s) :=
  single_branch_failure_refutes_robustOn
    validScenario doctrinalCandidates distinctionCandidate
    (fun holds => ∀ s, validScenario s → ¬ holds s)
    (by simp [doctrinalCandidates])
    (by rfl)
    (fun _ hx => hx)
    (by
      intro hall
      exact hall sampleScenario300k sampleScenario300k_valid distinction_inversion_on_sample)

end CnLaw.Findings.CriminalSealedContainerInversion
