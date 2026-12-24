import CnLaw.Kernel.Edition
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》传唤、询问查证与家属通知专题

2025年6月27日修订，2026年1月1日起施行（全国骨架 `cn_04_046`，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。
法定条文逐字依据全国人大法律法规数据库公布的《治安管理处罚法》现行文本。

建模范围：第96条传唤证与口头传唤、原因依据告知、强制传唤；第97条询问查证
时限八/十二/二十四小时、执法办案场所同步录音录像、及时通知家属、饮食与
必要休息；第98条笔录核对/宣读、补充更正、签名、自行书写及未成年人通知；
第99条询问被侵害人/证人的地点、出示证件及转致第98条；第100条异地委托与
远程视频询问；第101条聋哑及语言翻译协助；第108条两人调查取证、一人例外
与同步录音录像；第109条处罚决定机关与派出所警告/千元以下罚款权限；
第110条行政拘留前限制人身自由时间的折抵义务。

开放概念（“及时”“情况复杂”“身份不明”“涉案人数众多”“必要”“规范设置、
严格管理”等）保留为外部核定事实，不自行折算成固定时长或阈值。八/十二/
二十四小时端点以全称定理刻画，含本数并以小时为精确整数单位。第97条家属
通知的“无法通知”替代规则仅有候选解释对照，全部标 `unverified`，不进入
现行规则集，亦不认定任何 `legislativeDefect`。待法学复核；防误报，不作为
缺陷入库。
-/

namespace CnLaw.Semantics.PublicSecurity

open CnLaw
open CnLaw.Organization
open CnLaw.Interpretation

inductive Edition where
  | revised2025
  deriving DecidableEq, Repr

@[legal_edition_family] def publicSecurityEditionFamily : CnLaw.Edition.Family Edition :=
  { instrument := "cn_04_046"
    registered := [(.revised2025, ⟨⟨"cn_04_046", "2026-01-01"⟩,
      "中华人民共和国治安管理处罚法"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide }

@[legal_auxiliary "三值析取的成立条件，供本专题合成规则定理复用"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的成立条件，供本专题违反义务定理复用"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取成立条件的方向，供数量与笔录规则定理复用"]
private theorem and_eq_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取否定的成立条件，供同步录音录像违反定理复用"]
private theorem and_not_established (a b : FactStatus) :
    (a.and b).not = .established ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "Bool真值转三值事实的成立条件，供人数与金额门槛定理复用"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值合取待定分支的独立刻画，供多分量三态定理复用"]
private theorem and_eq_undetermined_iff (a b : FactStatus) :
    a.and b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定分支的独立刻画，供多分量三态定理复用"]
private theorem or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取待定分支的独立刻画，供多分量三态定理复用"]
private theorem or_eq_undetermined_iff (a b : FactStatus) :
    a.or b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定为否的成立条件，供三态定理复用"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值否定为待定的成立条件，供三态定理复用"]
private theorem not_eq_undetermined_iff (a : FactStatus) :
    a.not = .undetermined ↔ a = .undetermined := by
  cases a <;> decide

@[legal_auxiliary "三值否定为成立的成立条件，供三态定理复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取不为否的条件，供三态定理展开嵌套合取"]
private theorem and_ne_negated_iff (a b : FactStatus) :
    a.and b ≠ .negated ↔ a ≠ .negated ∧ b ≠ .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取不为肯定的条件，供三态定理展开嵌套析取"]
private theorem or_ne_established_iff (a b : FactStatus) :
    a.or b ≠ .established ↔ a ≠ .established ∧ b ≠ .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三项合取待定分支的独立刻画，供嵌套合取三态定理复用"]
private theorem and3_eq_undetermined_iff (a b c : FactStatus) :
    a.and (b.and c) = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "左结合三项合取待定分支的独立刻画，供嵌套合取三态定理复用"]
private theorem and_left3_eq_undetermined_iff (a b c : FactStatus) :
    (a.and b).and c = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "四项合取待定分支的独立刻画，供四要件合取三态定理复用"]
private theorem and4_eq_undetermined_iff (a b c d : FactStatus) :
    a.and (b.and (c.and d)) = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_auxiliary "左结合合取与否定合取待定分支的独立刻画，供录音录像违反三态定理复用"]
private theorem and_not_undetermined_iff (a b c : FactStatus) :
    (a.and b).and c.not = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "三要件合取与整体否定待定分支的独立刻画，供家属通知违反三态定理复用"]
private theorem and_not3_undetermined_iff (a b c d : FactStatus) :
    a.and (b.and (c.and d)).not = .undetermined ↔
      a ≠ .negated ∧
        ¬ (b = .established ∧ c = .established ∧ d = .established) ∧
        (a = .undetermined ∨
          (b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
            (b = .undetermined ∨ c = .undetermined ∨ d = .undetermined))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_auxiliary "两要件合取与整体否定待定分支的独立刻画，供语言协助三态定理复用"]
private theorem and_not2_undetermined_iff (a b c : FactStatus) :
    a.and (b.and c).not = .undetermined ↔
      a ≠ .negated ∧ ¬ (b = .established ∧ c = .established) ∧
        (a = .undetermined ∨
          (b ≠ .negated ∧ c ≠ .negated ∧
            (b = .undetermined ∨ c = .undetermined))) := by
  cases a <;> cases b <;> cases c <;> decide

@[legal_auxiliary "三值合取不为成立的条件，供三态定理展开合取不是肯定"]
private theorem and_ne_established_iff (a b : FactStatus) :
    a.and b ≠ .established ↔ a ≠ .established ∨ b ≠ .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取不为否定的条件，供三态定理展开析取不是否定"]
private theorem or_ne_negated_iff (a b : FactStatus) :
    a.or b ≠ .negated ↔ a ≠ .negated ∨ b ≠ .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定不为否定的条件，供三态定理展开否定分量"]
private theorem not_ne_negated_iff (a : FactStatus) :
    a.not ≠ .negated ↔ a ≠ .established := by
  cases a <;> decide

@[legal_auxiliary "三值否定不为成立的条件，供三态定理展开否定分量"]
private theorem not_ne_established_iff (a : FactStatus) :
    a.not ≠ .established ↔ a ≠ .negated := by
  cases a <;> decide

@[legal_auxiliary "笔录核对义务待定分支的独立刻画，供笔录核对三态定理复用"]
private theorem record_verification_undet_iff (r n s a : FactStatus) :
    r.and (s.and (n.not.or a)) = .undetermined ↔
      r ≠ .negated ∧ s ≠ .negated ∧ (n ≠ .established ∨ a ≠ .negated) ∧
        (r = .undetermined ∨ s = .undetermined ∨
          (n ≠ .negated ∧ a ≠ .established ∧
            (n = .undetermined ∨ a = .undetermined))) := by
  cases r <;> cases s <;> cases n <;> cases a <;> decide

@[legal_auxiliary "远程视频未注明违反待定分支的独立刻画，供远程视频三态定理复用"]
private theorem remote_note_undet_iff (a b d e : FactStatus) :
    (a.and b).and (d.and e.not) = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ d ≠ .negated ∧ e ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ d = .undetermined ∨
          e = .undetermined) := by
  cases a <;> cases b <;> cases d <;> cases e <;> decide

/-! ## 第96条：传唤证、口头传唤、告知与强制传唤 -/

@[legal_source] def art96p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 96 "1"
  quotation := "需要传唤违反治安管理行为人接受调查的，经公安机关办案部门负责人批准，使用传唤证传唤。对现场发现的违反治安管理行为人，人民警察经出示人民警察证，可以口头传唤，但应当在询问笔录中注明。"

@[legal_source] def art96p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 96 "2"
  quotation := "公安机关应当将传唤的原因和依据告知被传唤人。\n对无正当理由不接受传唤或者逃避传唤的人，经公安机关办案部门负责人批准，可以强制传唤。"

@[legal_model, legal_non_action] inductive SummonsMode where
  | written
  | oral
  deriving DecidableEq, Repr

@[legal_model] def summonsModes : LegalModel (List SummonsMode) :=
  ⟨{ source := art96p1, methods := [.literal]
     conclusion := "第一款明列传唤证传唤与现场口头传唤两种方式。"
     scopeNote := "仅本款两种方式；不表示二者可无条件互换，也不判断个案是否符合现场发现。" },
   [.written, .oral]⟩

@[legal_model] def summonsModesMapping : LegalModel.EnumerationMapping summonsModes where
  entries := [("使用传唤证传唤", [.written]), ("口头传唤", [.oral])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure SummonsModeFacts where
  onSiteDiscovered : FactStatus
  departmentHeadApproved : FactStatus
  summonsCertificateUsed : FactStatus
  policeShownId : FactStatus
  notedInInterrogationRecord : FactStatus
  deriving DecidableEq

/-- 按实际采用的方式检查对应要件。传唤证路径要求批准和实际使用传唤证；
口头路径要求现场发现、出示人民警察证并在询问笔录中注明。 -/
@[legal_model] def summonsModeCondition (mode : SummonsMode) (f : SummonsModeFacts) : FactStatus :=
  match mode with
  | .written => f.departmentHeadApproved.and f.summonsCertificateUsed
  | .oral => f.onSiteDiscovered.and (f.policeShownId.and f.notedInInterrogationRecord)

@[legal_model] def summonsModeBinding :
    LegalModel (SummonsMode → SummonsModeFacts → FactStatus) :=
  ⟨{ source := art96p1, methods := [.literal]
     conclusion := "书面传唤须经公安机关办案部门负责人批准并使用传唤证；现场发现可口头传唤，但须出示人民警察证并在询问笔录中注明。"
     scopeNote := "只判断采用该方式时的法定要件；不判断“需要传唤”的个案必要性或强制传唤。"
     externalFacts := ["是否现场发现、批准、实际使用传唤证、出示人民警察证及笔录注明。"] },
   summonsModeCondition⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem summons_mode_iff (mode : SummonsMode) (f : SummonsModeFacts) :
    summonsModeBinding.expected mode f = .established ↔
      (match mode with
       | .written => f.departmentHeadApproved = .established ∧
           f.summonsCertificateUsed = .established
       | .oral => f.onSiteDiscovered = .established ∧
           f.policeShownId = .established ∧ f.notedInInterrogationRecord = .established) := by
  cases mode <;>
    simp [summonsModeBinding, summonsModeCondition, FactStatus.and_eq_established_iff]

/-- 传唤方式要件的完整三态刻画：各方式下肯定、否定与待定分别独立充要。 -/
theorem summons_mode_three_state (mode : SummonsMode) (f : SummonsModeFacts) :
    (summonsModeBinding.expected mode f = .established ↔
      (match mode with
       | .written => f.departmentHeadApproved = .established ∧
           f.summonsCertificateUsed = .established
       | .oral => f.onSiteDiscovered = .established ∧
           f.policeShownId = .established ∧ f.notedInInterrogationRecord = .established)) ∧
    (summonsModeBinding.expected mode f = .negated ↔
      (match mode with
       | .written => f.departmentHeadApproved = .negated ∨
           f.summonsCertificateUsed = .negated
       | .oral => f.onSiteDiscovered = .negated ∨ f.policeShownId = .negated ∨
           f.notedInInterrogationRecord = .negated)) ∧
    (summonsModeBinding.expected mode f = .undetermined ↔
      (match mode with
       | .written =>
           f.departmentHeadApproved ≠ .negated ∧
             f.summonsCertificateUsed ≠ .negated ∧
             (f.departmentHeadApproved = .undetermined ∨
               f.summonsCertificateUsed = .undetermined)
       | .oral =>
           f.onSiteDiscovered ≠ .negated ∧ f.policeShownId ≠ .negated ∧
             f.notedInInterrogationRecord ≠ .negated ∧
             (f.onSiteDiscovered = .undetermined ∨
               f.policeShownId = .undetermined ∨
               f.notedInInterrogationRecord = .undetermined))) := by
  cases mode
  · simp [summonsModeBinding, summonsModeCondition, FactStatus.and_eq_established_iff,
      and_eq_negated, and_eq_undetermined_iff]
  · rcases f with ⟨a, b, c, d, e⟩
    cases a <;> cases d <;> cases e <;>
      simp [summonsModeBinding, summonsModeCondition, FactStatus.and_eq_established_iff,
        and_eq_negated, and_eq_undetermined_iff] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem summons_mode_examples :
    summonsModeCondition .written ⟨.negated, .established, .negated, .negated, .negated⟩ =
      .negated ∧
    summonsModeCondition .oral ⟨.established, .negated, .negated, .established, .negated⟩ =
      .negated ∧
    summonsModeCondition .oral ⟨.established, .negated, .negated, .established, .established⟩ =
      .established ∧
    summonsModeCondition .written ⟨.negated, .undetermined, .established, .negated, .negated⟩ =
      .undetermined := by decide

@[legal_model] structure SummonsNoticeFacts where
  reasonInformed : FactStatus
  basisInformed : FactStatus
  noJustifiedReasonRefuses : FactStatus
  evadesSummons : FactStatus
  departmentHeadApproved : FactStatus
  deriving DecidableEq

/-- 告知原因和依据是两项独立内容，均须成立。 -/
@[legal_model] def reasonAndBasisInformed (f : SummonsNoticeFacts) : FactStatus :=
  f.reasonInformed.and f.basisInformed

/-- 拒绝或逃避择一，且均另需办案部门负责人批准；不使用暴力或强制本身不替代批准。 -/
@[legal_model] def compulsorySummonsCondition (f : SummonsNoticeFacts) : FactStatus :=
  (f.noJustifiedReasonRefuses.or f.evadesSummons).and f.departmentHeadApproved

@[legal_model] def summonsNoticeBinding :
    LegalModel (SummonsNoticeFacts → FactStatus × FactStatus) :=
  ⟨{ source := art96p2, methods := [.literal, .systematic]
     conclusion := "传唤时应告知原因和依据；无正当理由不接受或逃避传唤时，经办案部门负责人批准可以强制传唤。"
     scopeNote := "告知的两个内容分别核对；强制传唤的批准与拒绝/逃避事实均须外部核定，不将“可以”推定为实际强制。"
     externalFacts := ["原因和依据告知、有无正当理由、拒绝或逃避事实及批准。"] },
   fun f => (reasonAndBasisInformed f, compulsorySummonsCondition f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem summons_inform_iff (f : SummonsNoticeFacts) :
    (summonsNoticeBinding.expected f).1 = .established ↔
      f.reasonInformed = .established ∧ f.basisInformed = .established := by
  change reasonAndBasisInformed f = .established ↔ _
  simp [reasonAndBasisInformed, FactStatus.and_eq_established_iff]

/-- 告知原因和依据的完整三态刻画：肯定、否定与待定分别独立充要。
仅告知原因而依据未核时为待定，不得塌缩为否。 -/
theorem summons_inform_three_state (f : SummonsNoticeFacts) :
    ((summonsNoticeBinding.expected f).1 = .established ↔
      f.reasonInformed = .established ∧ f.basisInformed = .established) ∧
    ((summonsNoticeBinding.expected f).1 = .negated ↔
      f.reasonInformed = .negated ∨ f.basisInformed = .negated) ∧
    ((summonsNoticeBinding.expected f).1 = .undetermined ↔
      f.reasonInformed ≠ .negated ∧ f.basisInformed ≠ .negated ∧
        (f.reasonInformed = .undetermined ∨ f.basisInformed = .undetermined)) := by
  simp [summonsNoticeBinding, reasonAndBasisInformed,
    FactStatus.and_eq_established_iff, and_eq_negated, and_eq_undetermined_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem compulsory_summons_iff (f : SummonsNoticeFacts) :
    (summonsNoticeBinding.expected f).2 = .established ↔
      (f.noJustifiedReasonRefuses = .established ∨ f.evadesSummons = .established) ∧
        f.departmentHeadApproved = .established := by
  change compulsorySummonsCondition f = .established ↔ _
  simp [compulsorySummonsCondition, FactStatus.and_eq_established_iff, or_established]

/-- 强制传唤要件的完整三态刻画：拒绝或逃避择一且批准；任一项被否定即否定，
其余为待定。 -/
theorem compulsory_summons_three_state (f : SummonsNoticeFacts) :
    ((summonsNoticeBinding.expected f).2 = .established ↔
      (f.noJustifiedReasonRefuses = .established ∨ f.evadesSummons = .established) ∧
        f.departmentHeadApproved = .established) ∧
    ((summonsNoticeBinding.expected f).2 = .negated ↔
      (f.noJustifiedReasonRefuses = .negated ∧ f.evadesSummons = .negated) ∨
        f.departmentHeadApproved = .negated) ∧
    ((summonsNoticeBinding.expected f).2 = .undetermined ↔
      (f.noJustifiedReasonRefuses.or f.evadesSummons) ≠ .negated ∧
        f.departmentHeadApproved ≠ .negated ∧
        ((f.noJustifiedReasonRefuses.or f.evadesSummons) = .undetermined ∨
          f.departmentHeadApproved = .undetermined)) := by
  simp [summonsNoticeBinding, compulsorySummonsCondition,
    FactStatus.and_eq_established_iff, and_eq_negated, and_eq_undetermined_iff,
    or_established, or_eq_negated_iff, or_eq_undetermined_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem compulsory_unknown_approval :
    compulsorySummonsCondition ⟨.established, .established, .established, .negated, .undetermined⟩ =
      .undetermined := by
  decide

/-! ## 第97条：询问查证时限、录音录像、家属通知与生活保障 -/

@[legal_source] def art97p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 97 "1"
  quotation := "对违反治安管理行为人，公安机关传唤后应当及时询问查证，询问查证的时间不得超过八小时；涉案人数众多、违反治安管理行为人身份不明的，询问查证的时间不得超过十二小时；情况复杂，依照本法规定可能适用行政拘留处罚的，询问查证的时间不得超过二十四小时。\n在执法办案场所询问违反治安管理行为人，应当全程同步录音录像。"

@[legal_source] def art97p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 97 "2"
  quotation := "公安机关应当及时将传唤的原因和处所通知被传唤人家属。"

@[legal_source] def art97p3 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 97 "3"
  quotation := "询问查证期间，公安机关应当保证违反治安管理行为人的饮食、必要的休息时间等正当需求。"

/-- 三档时限条件保留三值状态。涉案人数众多与身份不明按本款并列情形择一；
情况复杂与可能适用行政拘留须同时成立。所有条件由外部事实核定。 -/
@[legal_source] def art98p3 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 98 "3"
  quotation := "询问不满十八周岁的违反治安管理行为人，应当通知其父母或者其他监护人到场；其父母或者其他监护人不能到场的，也可以通知其他成年亲属，所在学校、单位、居住地基层组织或者未成年人保护组织的代表等合适成年人到场，并将有关情况记录在案。确实无法通知或者通知后未到场的，应当在笔录中注明。"

@[legal_model] structure InquiryBasis where
  manyPersons : FactStatus
  identityUnknown : FactStatus
  complexCase : FactStatus
  possibleAdministrativeDetention : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def twelveHourCondition (b : InquiryBasis) : FactStatus :=
  b.manyPersons.or b.identityUnknown

@[legal_model] def twentyFourHourCondition (b : InquiryBasis) : FactStatus :=
  b.complexCase.and b.possibleAdministrativeDetention

/-- 在现有事实下必然可用的上限（最保守解读）：只有条件明确成立才升档。 -/
@[legal_model] def guaranteedCeiling (b : InquiryBasis) : Nat :=
  match twentyFourHourCondition b with
  | .established => 24
  | _ =>
    match twelveHourCondition b with
    | .established => 12
    | _ => 8

/-- 在现有事实下可能适用的最高上限：只有条件明确被否定才降档。 -/
@[legal_model] def possibleCeiling (b : InquiryBasis) : Nat :=
  match twentyFourHourCondition b with
  | .negated =>
    match twelveHourCondition b with
    | .negated => 8
    | _ => 12
  | _ => 24

/-- 以完整小时为精确整数单位，含上界本数。未决事实导致上下限之间待定；
超过可能最高上限才直接否定。 -/
@[legal_model] def withinInquiryLimit (b : InquiryBasis) (hours : Nat) : FactStatus :=
  if hours ≤ guaranteedCeiling b then .established
  else if hours ≤ possibleCeiling b then .undetermined
  else .negated

@[legal_model] def inquiryLimitBinding : LegalModel (InquiryBasis → Nat → FactStatus) :=
  ⟨{ source := art97p1, methods := [.literal, .systematic]
     conclusion := "询问查证一般不超过八小时；涉案人数众多或身份不明时不超过十二小时；情况复杂且可能适用行政拘留时不超过二十四小时。较重档满足时直接适用较高上限，不要求同时满足较轻档条件。"
     scopeNote := "只核对三档小时上限与条件；不决定实际起算点、未决事实的最终认定或“及时”的固定小时数。"
     assumptions := ["询问查证时间以完整小时为精确整数单位，端点含本数。"]
     externalFacts := ["涉案人数是否众多、身份是否不明、情况是否复杂、是否可能适用行政拘留及实际询问查证时长。"] },
   withinInquiryLimit⟩

/-- “及时询问查证”保留为外部事实，与法定小时上限并列，不自行折算固定时长。 -/
@[legal_model] def inquiryTimelyWithinLimit (b : InquiryBasis) (timely : FactStatus)
    (hours : Nat) : FactStatus :=
  timely.and (withinInquiryLimit b hours)

@[legal_model] def inquiryTimingBinding :
    LegalModel (InquiryBasis → FactStatus → Nat → FactStatus) :=
  ⟨{ source := art97p1, methods := [.literal]
     conclusion := "传唤后须及时询问查证，且实际询问查证时长须在对应法定上限内；及时与上限是两个独立要件。"
     scopeNote := "“及时”未设明文小时数，由外部事实核定，不由三档上限自动替代。"
     externalFacts := ["是否及时开始询问查证，以及实际询问查证时长。"] },
   inquiryTimelyWithinLimit⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem guaranteed_le_possible (b : InquiryBasis) :
    guaranteedCeiling b ≤ possibleCeiling b := by
  unfold guaranteedCeiling possibleCeiling
  generalize twentyFourHourCondition b = c24
  generalize twelveHourCondition b = c12
  cases c24 <;> cases c12 <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem twelve_hour_condition_iff (b : InquiryBasis) :
    twelveHourCondition b = .established ↔
      b.manyPersons = .established ∨ b.identityUnknown = .established := by
  unfold twelveHourCondition
  exact or_established b.manyPersons b.identityUnknown

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem twenty_four_hour_condition_iff (b : InquiryBasis) :
    twentyFourHourCondition b = .established ↔
      b.complexCase = .established ∧ b.possibleAdministrativeDetention = .established := by
  unfold twentyFourHourCondition
  exact FactStatus.and_eq_established_iff b.complexCase b.possibleAdministrativeDetention

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inquiry_limit_status (b : InquiryBasis) (hours : Nat) :
    (inquiryLimitBinding.expected b hours = .established ↔
      hours ≤ guaranteedCeiling b) ∧
    (inquiryLimitBinding.expected b hours = .negated ↔
      possibleCeiling b < hours) ∧
    (inquiryLimitBinding.expected b hours = .undetermined ↔
      guaranteedCeiling b < hours ∧ hours ≤ possibleCeiling b) := by
  have hle := guaranteed_le_possible b
  have hfun : inquiryLimitBinding.expected b hours = withinInquiryLimit b hours := rfl
  rw [hfun]
  unfold withinInquiryLimit
  by_cases h1 : hours ≤ guaranteedCeiling b
  · have h2 : hours ≤ possibleCeiling b := by omega
    have hm : ¬ possibleCeiling b < hours := by omega
    have hn : ¬ guaranteedCeiling b < hours := by omega
    simp [h1, h2, hm, hn]
  · by_cases h2 : hours ≤ possibleCeiling b
    · have hgt : guaranteedCeiling b < hours := by omega
      have hm : ¬ possibleCeiling b < hours := by omega
      simp [h1, h2, hgt, hm]
    · have hlt : possibleCeiling b < hours := by omega
      have hgt : guaranteedCeiling b < hours := by omega
      simp [h1, h2, hlt, hgt]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inquiry_timely_limit_iff (b : InquiryBasis) (timely : FactStatus) (hours : Nat) :
    inquiryTimingBinding.expected b timely hours = .established ↔
      timely = .established ∧ hours ≤ guaranteedCeiling b := by
  change inquiryTimelyWithinLimit b timely hours = .established ↔ _
  have hlim : withinInquiryLimit b hours = .established ↔ hours ≤ guaranteedCeiling b :=
    (inquiry_limit_status b hours).1
  rw [inquiryTimelyWithinLimit, FactStatus.and_eq_established_iff, hlim]

/-- 及时与时限要件的完整三态刻画：肯定、否定与待定分别独立充要。 -/
theorem inquiry_timely_limit_three_state (b : InquiryBasis) (timely : FactStatus)
    (hours : Nat) :
    (inquiryTimingBinding.expected b timely hours = .established ↔
      timely = .established ∧ hours ≤ guaranteedCeiling b) ∧
    (inquiryTimingBinding.expected b timely hours = .negated ↔
      timely = .negated ∨ possibleCeiling b < hours) ∧
    (inquiryTimingBinding.expected b timely hours = .undetermined ↔
      timely ≠ .negated ∧ ¬ possibleCeiling b < hours ∧
        (timely = .undetermined ∨
          (guaranteedCeiling b < hours ∧ hours ≤ possibleCeiling b))) := by
  have h1 : withinInquiryLimit b hours = .established ↔
      hours ≤ guaranteedCeiling b := (inquiry_limit_status b hours).1
  have h2 : withinInquiryLimit b hours = .negated ↔
      possibleCeiling b < hours := (inquiry_limit_status b hours).2.1
  have h3 : withinInquiryLimit b hours = .undetermined ↔
      guaranteedCeiling b < hours ∧ hours ≤ possibleCeiling b :=
    (inquiry_limit_status b hours).2.2
  simp [inquiryTimingBinding, inquiryTimelyWithinLimit,
    FactStatus.and_eq_established_iff, and_eq_negated, and_eq_undetermined_iff,
    h1, h2, h3]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inquiry_limit_boundaries :
    withinInquiryLimit ⟨.negated, .negated, .negated, .negated⟩ 8 = .established ∧
    withinInquiryLimit ⟨.negated, .negated, .negated, .negated⟩ 9 = .negated ∧
    withinInquiryLimit ⟨.negated, .established, .negated, .negated⟩ 12 = .established ∧
    withinInquiryLimit ⟨.negated, .established, .negated, .negated⟩ 13 = .negated ∧
    withinInquiryLimit ⟨.negated, .negated, .established, .established⟩ 24 = .established ∧
    withinInquiryLimit ⟨.negated, .negated, .established, .established⟩ 25 = .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inquiry_limit_pending_conditions (b : InquiryBasis)
    (h24 : twentyFourHourCondition b = .undetermined)
    (h12 : twelveHourCondition b = .negated) :
    guaranteedCeiling b = 8 ∧ possibleCeiling b = 24 ∧
      withinInquiryLimit b 8 = .established ∧
      withinInquiryLimit b 9 = .undetermined ∧
      withinInquiryLimit b 24 = .undetermined ∧
      withinInquiryLimit b 25 = .negated := by
  have hg : guaranteedCeiling b = 8 := by
    simp [guaranteedCeiling, h24, h12]
  have hp : possibleCeiling b = 24 := by
    simp [possibleCeiling, h24]
  refine ⟨hg, hp, ?_, ?_, ?_, ?_⟩
  · simp [withinInquiryLimit, hg]
  · simp [withinInquiryLimit, hg, hp]
  · simp [withinInquiryLimit, hg, hp]
  · simp [withinInquiryLimit, hg, hp]

/-- 较重档二十四小时条件成立时，上限即为二十四小时，不要求十二小时档条件同时成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem twenty_four_priority (b : InquiryBasis)
    (h24 : twentyFourHourCondition b = .established) :
    guaranteedCeiling b = 24 ∧ possibleCeiling b = 24 ∧
      withinInquiryLimit b 24 = .established ∧ withinInquiryLimit b 25 = .negated := by
  have hg : guaranteedCeiling b = 24 := by simp [guaranteedCeiling, h24]
  have hp : possibleCeiling b = 24 := by simp [possibleCeiling, h24]
  refine ⟨hg, hp, ?_, ?_⟩
  · simp [withinInquiryLimit, hg]
  · simp [withinInquiryLimit, hg, hp]

/-! ### 第97条第1款后句：执法办案场所全程同步录音录像 -/

@[legal_model] structure RecordingFacts where
  atPremises : FactStatus
  inquiryConducted : FactStatus
  continuousSyncRecording : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure RecordingOutcome where
  required : FactStatus
  satisfied : FactStatus
  breached : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def recordingRequired (f : RecordingFacts) : FactStatus :=
  f.atPremises.and f.inquiryConducted

@[legal_model] def recordingOutcome (f : RecordingFacts) : RecordingOutcome :=
  let required := recordingRequired f
  { required := required
    satisfied := required.and f.continuousSyncRecording
    breached := required.and f.continuousSyncRecording.not }

@[legal_model] def recordingBinding : LegalModel (RecordingFacts → RecordingOutcome) :=
  ⟨{ source := art97p1, methods := [.literal, .systematic]
     conclusion := "在执法办案场所询问违反治安管理行为人时，全程同步录音录像义务被触发；实际录音录像须全程同步。"
     scopeNote := "只判断该款录音录像义务的触发与履行，不把非执法办案场所询问推定为必须录音录像，也不判断录音完整性技术标准。"
     externalFacts := ["询问地点是否为执法办案场所、是否实际询问、是否全程同步录音录像。"] },
   recordingOutcome⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem recording_required_iff (f : RecordingFacts) :
    (recordingBinding.expected f).required = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established := by
  change recordingRequired f = .established ↔ _
  simp [recordingRequired, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem recording_satisfied_iff (f : RecordingFacts) :
    (recordingBinding.expected f).satisfied = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established ∧
        f.continuousSyncRecording = .established := by
  change (recordingRequired f).and f.continuousSyncRecording = .established ↔ _
  simp [recordingRequired, FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem recording_breached_iff (f : RecordingFacts) :
    (recordingBinding.expected f).breached = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established ∧
        f.continuousSyncRecording = .negated := by
  change (recordingRequired f).and f.continuousSyncRecording.not = .established ↔ _
  simp [recordingRequired, FactStatus.and_eq_established_iff, not_established, and_assoc]

/-- 录音录像义务触发、履行与违反三个分量的完整三态刻画。 -/
theorem recording_three_state (f : RecordingFacts) :
    ((recordingBinding.expected f).required = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established) ∧
    ((recordingBinding.expected f).required = .negated ↔
      f.atPremises = .negated ∨ f.inquiryConducted = .negated) ∧
    ((recordingBinding.expected f).required = .undetermined ↔
      f.atPremises ≠ .negated ∧ f.inquiryConducted ≠ .negated ∧
        (f.atPremises = .undetermined ∨ f.inquiryConducted = .undetermined)) ∧
    ((recordingBinding.expected f).satisfied = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established ∧
        f.continuousSyncRecording = .established) ∧
    ((recordingBinding.expected f).satisfied = .negated ↔
      f.atPremises = .negated ∨ f.inquiryConducted = .negated ∨
        f.continuousSyncRecording = .negated) ∧
    ((recordingBinding.expected f).satisfied = .undetermined ↔
      f.atPremises ≠ .negated ∧ f.inquiryConducted ≠ .negated ∧
        f.continuousSyncRecording ≠ .negated ∧
        (f.atPremises = .undetermined ∨ f.inquiryConducted = .undetermined ∨
          f.continuousSyncRecording = .undetermined)) ∧
    ((recordingBinding.expected f).breached = .established ↔
      f.atPremises = .established ∧ f.inquiryConducted = .established ∧
        f.continuousSyncRecording = .negated) ∧
    ((recordingBinding.expected f).breached = .negated ↔
      f.atPremises = .negated ∨ f.inquiryConducted = .negated ∨
        f.continuousSyncRecording = .established) ∧
    ((recordingBinding.expected f).breached = .undetermined ↔
      f.atPremises ≠ .negated ∧ f.inquiryConducted ≠ .negated ∧
        f.continuousSyncRecording ≠ .established ∧
        (f.atPremises = .undetermined ∨ f.inquiryConducted = .undetermined ∨
          f.continuousSyncRecording = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [recordingBinding, recordingOutcome, recordingRequired,
      FactStatus.and_eq_established_iff]
  · simp [recordingBinding, recordingOutcome, recordingRequired, and_eq_negated]
  · simp [recordingBinding, recordingOutcome, recordingRequired, and_eq_undetermined_iff]
  · simp [recordingBinding, recordingOutcome, recordingRequired,
      FactStatus.and_eq_established_iff]
    exact and_assoc
  · simp [recordingBinding, recordingOutcome, recordingRequired, and_eq_negated, or_assoc]
  · dsimp only [recordingBinding, recordingOutcome, recordingRequired]
    rw [and_left3_eq_undetermined_iff]
  · simp [recordingBinding, recordingOutcome, recordingRequired,
      FactStatus.and_eq_established_iff, not_eq_established_iff]
    exact and_assoc
  · simp [recordingBinding, recordingOutcome, recordingRequired, and_eq_negated,
      not_eq_negated_iff, or_assoc]
  · dsimp only [recordingBinding, recordingOutcome, recordingRequired]
    rw [and_not_undetermined_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem recording_examples :
    recordingOutcome ⟨.established, .established, .negated⟩ =
      ⟨.established, .negated, .established⟩ ∧
    recordingOutcome ⟨.established, .established, .established⟩ =
      ⟨.established, .established, .negated⟩ ∧
    recordingOutcome ⟨.negated, .established, .negated⟩ =
      ⟨.negated, .negated, .negated⟩ ∧
    recordingOutcome ⟨.established, .undetermined, .negated⟩ =
      ⟨.undetermined, .negated, .undetermined⟩ := by decide

/-! ### 第97条第2款：及时通知被传唤人家属 -/

@[legal_model] structure FamilyNoticeFacts where
  summoned : FactStatus
  timely : FactStatus
  familyNotified : FactStatus
  reasonAndPlaceConveyed : FactStatus
  familyContactKnown : FactStatus
  recordOfInability : FactStatus
  deriving DecidableEq, Repr

/-- 按本款字面，触发传唤即并核及时、通知家属及告知原因处所三项，
不因家属联系方式不明或已作记录而转换要件。 -/
@[legal_model] def familyNoticeDischarged (f : FamilyNoticeFacts) : FactStatus :=
  f.summoned.and (f.familyNotified.and (f.reasonAndPlaceConveyed.and f.timely))

@[legal_model] def familyNoticeBreached (f : FamilyNoticeFacts) : FactStatus :=
  f.summoned.and (f.familyNotified.and (f.reasonAndPlaceConveyed.and f.timely)).not

@[legal_model] def familyNoticeBinding :
    LegalModel (FamilyNoticeFacts → FactStatus × FactStatus) :=
  ⟨{ source := art97p2, methods := [.literal]
     conclusion := "传唤后应及时将传唤原因和处所通知家属；本款未列出无法通知、身份不明或家属未到场的替代履行、记录或免除条件。"
     scopeNote := "“及时”保留为外部事实，不自行折算小时。familyContactKnown 与 recordOfInability 仅用于记录外部事实，不进入本款字面履行条件。《公安机关办理行政案件程序规定》第67条第4款转致第55条第1款第5项对传唤家属通知另设身份不明、拒不提供联系方式或不可抗力时可不通知及询问笔录注明规则；其规章适用性及与上位法关系待法学复核，并与单纯联系方式未知的事实区分。不据此认定立法缺陷。"
     externalFacts := ["是否实际传唤、通知是否及时、是否通知家属、是否同时告知原因和处所、家属联系是否可得及有无不能通知记录。"] },
   fun f => (familyNoticeDischarged f, familyNoticeBreached f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem family_notice_discharge_iff (f : FamilyNoticeFacts) :
    (familyNoticeBinding.expected f).1 = .established ↔
      f.summoned = .established ∧ f.familyNotified = .established ∧
        f.reasonAndPlaceConveyed = .established ∧ f.timely = .established := by
  change familyNoticeDischarged f = .established ↔ _
  simp [familyNoticeDischarged, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem family_notice_breach_iff (f : FamilyNoticeFacts) :
    (familyNoticeBinding.expected f).2 = .established ↔
      f.summoned = .established ∧
        (f.familyNotified = .negated ∨ f.reasonAndPlaceConveyed = .negated ∨
          f.timely = .negated) := by
  change familyNoticeBreached f = .established ↔ _
  simp [familyNoticeBreached, FactStatus.and_eq_established_iff, not_established,
    and_eq_negated]

/-- 家属通知履行与违反两个分量的完整三态刻画。 -/
theorem family_notice_three_state (f : FamilyNoticeFacts) :
    ((familyNoticeBinding.expected f).1 = .established ↔
      f.summoned = .established ∧ f.familyNotified = .established ∧
        f.reasonAndPlaceConveyed = .established ∧ f.timely = .established) ∧
    ((familyNoticeBinding.expected f).1 = .negated ↔
      f.summoned = .negated ∨ f.familyNotified = .negated ∨
        f.reasonAndPlaceConveyed = .negated ∨ f.timely = .negated) ∧
    ((familyNoticeBinding.expected f).1 = .undetermined ↔
      f.summoned ≠ .negated ∧ f.familyNotified ≠ .negated ∧
        f.reasonAndPlaceConveyed ≠ .negated ∧ f.timely ≠ .negated ∧
        (f.summoned = .undetermined ∨ f.familyNotified = .undetermined ∨
          f.reasonAndPlaceConveyed = .undetermined ∨ f.timely = .undetermined)) ∧
    ((familyNoticeBinding.expected f).2 = .established ↔
      f.summoned = .established ∧
        (f.familyNotified = .negated ∨ f.reasonAndPlaceConveyed = .negated ∨
          f.timely = .negated)) ∧
    ((familyNoticeBinding.expected f).2 = .negated ↔
      f.summoned = .negated ∨
        (f.familyNotified = .established ∧ f.reasonAndPlaceConveyed = .established ∧
          f.timely = .established)) ∧
    ((familyNoticeBinding.expected f).2 = .undetermined ↔
      f.summoned ≠ .negated ∧
        ¬ (f.familyNotified = .established ∧ f.reasonAndPlaceConveyed = .established ∧
          f.timely = .established) ∧
        (f.summoned = .undetermined ∨
          (f.familyNotified ≠ .negated ∧ f.reasonAndPlaceConveyed ≠ .negated ∧
            f.timely ≠ .negated ∧
            (f.familyNotified = .undetermined ∨
              f.reasonAndPlaceConveyed = .undetermined ∨
              f.timely = .undetermined)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [familyNoticeBinding, familyNoticeDischarged,
      FactStatus.and_eq_established_iff]
  · simp [familyNoticeBinding, familyNoticeDischarged, and_eq_negated]
  · dsimp only [familyNoticeBinding, familyNoticeDischarged]
    rw [and4_eq_undetermined_iff]
  · simp [familyNoticeBinding, familyNoticeBreached,
      FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated]
  · simp [familyNoticeBinding, familyNoticeBreached, and_eq_negated,
      not_eq_negated_iff, FactStatus.and_eq_established_iff]
  · dsimp only [familyNoticeBinding, familyNoticeBreached]
    rw [and_not3_undetermined_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem family_notice_no_inability_exception (f : FamilyNoticeFacts) :
    familyNoticeDischarged ({ f with familyContactKnown := .negated, recordOfInability := .established }) =
      familyNoticeDischarged f ∧
    familyNoticeBreached ({ f with familyContactKnown := .negated, recordOfInability := .established }) =
      familyNoticeBreached f := by
  simp [familyNoticeDischarged, familyNoticeBreached]

/-- 身份不明触发十二小时档，但传唤通知义务在字面上仍无“无法通知”分支：
只证明条文衔接张力，防误报；不作为缺陷入库；待法学复核。 -/
theorem identity_unknown_notice_tension (b : InquiryBasis) (f : FamilyNoticeFacts) :
    twelveHourCondition ({ b with identityUnknown := .established }) = .established ∧
    familyNoticeBreached
      ({ f with summoned := .established, familyNotified := .negated, familyContactKnown := .negated, recordOfInability := .established }) =
        .established := by
  constructor
  · unfold twelveHourCondition
    cases b.manyPersons <;> rfl
  · simp [familyNoticeBreached, FactStatus.and, FactStatus.not]

/-! ### 第97条第2款“及时”与“无法通知”的并列候选解释（全部 unverified） -/

@[legal_model] structure NoticeTimingCase where
  notified : Bool
  noticeHour : Nat
  firstInterrogationHour : Nat
  decisionHour : Nat
  otherNormTimely : Bool
  deriving DecidableEq, Repr

/-- 候选一：类比第97条第1款二十四小时上限判断“及时”。 -/
@[legal_model] def timelyWithin24 : Candidate NoticeTimingCase where
  id := "art97-notice-timely-24h"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以第97条第1款二十四小时上限类比“及时”的待复核候选"
             scopeNote := "第97条第1款仅规定询问查证上限，并非通知期限；非法定明文，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.notified = true ∧ c.noticeHour ≤ 24

/-- 候选二：参照首次讯问前完成通知。 -/
@[legal_model] def timelyBeforeFirstInterrogation : Candidate NoticeTimingCase where
  id := "art97-notice-before-first-interrogation"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以首次讯问前作为“及时”参照点的待复核候选"
             scopeNote := "未见于条文明文，无法定固定期限；通知时点须严格早于首次讯问时点，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.notified = true ∧ c.noticeHour < c.firstInterrogationHour

/-- 候选三：参照作出处罚决定前完成通知。 -/
@[legal_model] def timelyBeforeDecision : Candidate NoticeTimingCase where
  id := "art97-notice-before-decision"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以作出处罚决定前作为“及时”参照点的待复核候选"
             scopeNote := "未见于条文明文，无法定固定期限；通知时点须严格早于处罚决定时点，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.notified = true ∧ c.noticeHour < c.decisionHour

/-- 候选四：其他执法规范补充“及时”标准，由外部判定字段表示。 -/
@[legal_model] def timelyByOtherNorms : Candidate NoticeTimingCase where
  id := "art97-notice-other-enforcement-norms"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.systematic, .custom "其他执法规范补充"]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "待核明具体执法规范的补充标准"
             scopeNote := "未指定具体规范文本；otherNormTimely 由外部核定，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.notified = true ∧ c.otherNormTimely = true

@[legal_model] def noticeTimingCandidates : List (Candidate NoticeTimingCase) :=
  [timelyWithin24, timelyBeforeFirstInterrogation, timelyBeforeDecision, timelyByOtherNorms]

@[legal_model] def noticeTimingBinding :
    LegalModel (Unit → List (Candidate NoticeTimingCase)) :=
  ⟨{ source := art97p2, methods := [.systematic, .purposive]
     supporting := [⟨art97p1, .relatedProvision,
       "第97条第1款只提供询问查证二十四小时上限；用于候选对照，不是家属通知期限的直接规定。"⟩]
     conclusion := "“及时”不换算为固定小时。四种待复核解释并列：二十四小时、首次讯问前、处罚决定前、其他执法规范。"
     scopeNote := "仅并列候选及同案分歧，全部 unverified，不进入现行规则集；不认定任何缺陷性质。"
     externalFacts := ["实际通知时点、首次讯问时点、处罚决定时点及其他执法规范的外部判定。"] },
   fun _ => noticeTimingCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem timelyWithin24_holds_iff (c : NoticeTimingCase) :
    timelyWithin24.holds c ↔ c.notified = true ∧ c.noticeHour ≤ 24 := by
  simp [timelyWithin24]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem timelyBeforeFirst_holds_iff (c : NoticeTimingCase) :
    timelyBeforeFirstInterrogation.holds c ↔
      c.notified = true ∧ c.noticeHour < c.firstInterrogationHour := by
  simp [timelyBeforeFirstInterrogation]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem timelyBeforeDecision_holds_iff (c : NoticeTimingCase) :
    timelyBeforeDecision.holds c ↔ c.notified = true ∧ c.noticeHour < c.decisionHour := by
  simp [timelyBeforeDecision]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem timelyByOtherNorms_holds_iff (c : NoticeTimingCase) :
    timelyByOtherNorms.holds c ↔ c.notified = true ∧ c.otherNormTimely = true := by
  simp [timelyByOtherNorms]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem notice_timing_candidates_all_unverified :
    ∀ c ∈ noticeTimingBinding.expected (), c.status = .unverified := by
  intro c hc
  simp only [noticeTimingBinding, noticeTimingCandidates, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h <;> rw [h] <;> rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem notice_timing_candidates_not_current :
    ∀ c ∈ noticeTimingBinding.expected (), c.isCurrent = false := by
  intro c hc
  have hs := notice_timing_candidates_all_unverified c hc
  simp [Candidate.isCurrent, hs, CandidateStatus.inCurrentRuleSet]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem notice_timing_candidates_disagree :
    DisagreeOn (fun _ : NoticeTimingCase => True)
      timelyWithin24.holds timelyBeforeFirstInterrogation.holds ∧
    DisagreeOn (fun _ : NoticeTimingCase => True)
      timelyWithin24.holds timelyBeforeDecision.holds ∧
    DisagreeOn (fun _ : NoticeTimingCase => True)
      timelyBeforeFirstInterrogation.holds timelyBeforeDecision.holds ∧
    DisagreeOn (fun _ : NoticeTimingCase => True)
      timelyWithin24.holds timelyByOtherNorms.holds := by
  constructor
  · refine ⟨⟨true, 20, 2, 48, false⟩, trivial, Or.inl ?_⟩
    simp [timelyWithin24, timelyBeforeFirstInterrogation]
  constructor
  · refine ⟨⟨true, 25, 2, 48, false⟩, trivial, Or.inr ?_⟩
    simp [timelyWithin24, timelyBeforeDecision]
  constructor
  · refine ⟨⟨true, 10, 2, 48, false⟩, trivial, Or.inr ?_⟩
    simp [timelyBeforeFirstInterrogation, timelyBeforeDecision]
  · refine ⟨⟨true, 25, 2, 48, true⟩, trivial, Or.inr ?_⟩
    simp [timelyWithin24, timelyByOtherNorms]

@[legal_model] structure UnableNoticeCase where
  summoned : Bool
  familyContactKnown : Bool
  notified : Bool
  recordedNote : Bool
  deriving DecidableEq, Repr

/-- 字面路径：传唤后只要求通知，不承认无法联系家属的免除分支。 -/
@[legal_model] def literalUnconditionalNotice : Candidate UnableNoticeCase where
  id := "art97-unable-notice-literal"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《治安管理处罚法》第97条第2款字面义务"
             scopeNote := "仅作文义对照，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.summoned = false ∨ c.notified = true

/-- 候选路径：无法联系家属时可不通知，但须记录在案。 -/
@[legal_model] def unableNoticeWithRecord : Candidate UnableNoticeCase where
  id := "art97-unable-notice-excused-with-record"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "参照第98条第3款记录分支补充的无法通知例外候选"
             scopeNote := "第97条未明文规定；《公安机关办理行政案件程序规定》第67条第4款转致第55条第1款第5项另设特定无法通知及笔录注明规则，其适用性与上位法关系待核；仅候选对照，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.summoned = false ∨ c.notified = true ∨
    (c.familyContactKnown = false ∧ c.recordedNote = true)

/-- 候选路径：无法联系家属即免除通知，不要求记录。 -/
@[legal_model] def unableNoticeWithoutRecord : Candidate UnableNoticeCase where
  id := "art97-unable-notice-excused-without-record"
  provisionId := "cn_04_046:2026-01-01:97.2"
  methods := [.purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "将无法通知径行理解为不通知的对照候选"
             scopeNote := "未要求记录；仅用于比较记录要件，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => c.summoned = false ∨ c.notified = true ∨ c.familyContactKnown = false

@[legal_model] def unableNoticeCandidates : List (Candidate UnableNoticeCase) :=
  [literalUnconditionalNotice, unableNoticeWithRecord, unableNoticeWithoutRecord]

@[legal_model] def unableNoticeBinding :
    LegalModel (Unit → List (Candidate UnableNoticeCase)) :=
  ⟨{ source := art97p2, methods := [.literal, .systematic]
     supporting := [⟨art98p3, .relatedProvision,
       "同法第98条第3款对未成年人通知另设确实无法通知或通知后未到场的笔录注明分支；仅作体系对照，不直接移用于第97条第2款。"⟩]
     conclusion := "无法通知或家属不在场时，第97条第2款本身没有替代通知、记录或不通知条件；三种候选并列，全部 unverified。"
     scopeNote := "不选择任一候选为现行规则，不认定立法缺陷或解释空白性质；仅证明候选间同案分歧。"
     externalFacts := ["是否传唤、家属联系是否可得、是否通知及是否记录在案。"] },
   fun _ => unableNoticeCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem literal_notice_holds_iff (c : UnableNoticeCase) :
    literalUnconditionalNotice.holds c ↔
      c.summoned = false ∨ c.notified = true := by
  simp [literalUnconditionalNotice]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem notice_with_record_holds_iff (c : UnableNoticeCase) :
    unableNoticeWithRecord.holds c ↔
      c.summoned = false ∨ c.notified = true ∨
        (c.familyContactKnown = false ∧ c.recordedNote = true) := by
  simp [unableNoticeWithRecord]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem notice_without_record_holds_iff (c : UnableNoticeCase) :
    unableNoticeWithoutRecord.holds c ↔
      c.summoned = false ∨ c.notified = true ∨ c.familyContactKnown = false := by
  simp [unableNoticeWithoutRecord]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unable_notice_candidates_all_unverified :
    ∀ c ∈ unableNoticeBinding.expected (), c.status = .unverified := by
  intro c hc
  simp only [unableNoticeBinding, unableNoticeCandidates, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h <;> rw [h] <;> rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unable_notice_candidates_not_current :
    ∀ c ∈ unableNoticeBinding.expected (), c.isCurrent = false := by
  intro c hc
  have hs := unable_notice_candidates_all_unverified c hc
  simp [Candidate.isCurrent, hs, CandidateStatus.inCurrentRuleSet]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unable_notice_candidates_disagree :
    DisagreeOn (fun _ : UnableNoticeCase => True)
      literalUnconditionalNotice.holds unableNoticeWithRecord.holds ∧
    DisagreeOn (fun _ : UnableNoticeCase => True)
      unableNoticeWithRecord.holds unableNoticeWithoutRecord.holds ∧
    DisagreeOn (fun _ : UnableNoticeCase => True)
      literalUnconditionalNotice.holds unableNoticeWithoutRecord.holds := by
  constructor
  · refine ⟨⟨true, false, false, true⟩, trivial, Or.inr ?_⟩
    simp [literalUnconditionalNotice, unableNoticeWithRecord]
  constructor
  · refine ⟨⟨true, false, false, false⟩, trivial, Or.inr ?_⟩
    simp [unableNoticeWithRecord, unableNoticeWithoutRecord]
  · refine ⟨⟨true, false, false, false⟩, trivial, Or.inr ?_⟩
    simp [literalUnconditionalNotice, unableNoticeWithoutRecord]

/-! ### 第97条第3款：饮食、必要休息等正当需求 -/

@[legal_model] structure RestFacts where
  inquiryOngoing : FactStatus
  foodProvided : FactStatus
  necessaryRestProvided : FactStatus
  otherLegitimateNeedsMet : FactStatus
  deriving DecidableEq, Repr

/-- “等正当需求”为开放集合；otherLegitimateNeedsMet 为外部核定的剩余正当需求，
不借此自行扩展固定清单。 -/
@[legal_model] def restCompliance (f : RestFacts) : FactStatus :=
  f.inquiryOngoing.and
    (f.foodProvided.and (f.necessaryRestProvided.and f.otherLegitimateNeedsMet))

@[legal_model] def restBinding : LegalModel (RestFacts → FactStatus) :=
  ⟨{ source := art97p3, methods := [.literal]
     conclusion := "询问查证期间应保障饮食、必要的休息时间及其他正当需求；四项均须在询问期间满足。"
     scopeNote := "“必要”“等正当需求”保留外部核定；不规定固定时长、次数或餐食标准。"
     externalFacts := ["询问查证是否持续、饮食、必要休息及剩余正当需求是否满足。"] },
   restCompliance⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem rest_compliance_iff (f : RestFacts) :
    restBinding.expected f = .established ↔
      f.inquiryOngoing = .established ∧ f.foodProvided = .established ∧
        f.necessaryRestProvided = .established ∧ f.otherLegitimateNeedsMet = .established := by
  change restCompliance f = .established ↔ _
  simp [restCompliance, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem rest_missing_food_breach (f : RestFacts)
    (h1 : f.inquiryOngoing = .established) (h2 : f.foodProvided = .negated) :
    restBinding.expected f = .negated := by
  change restCompliance f = .negated
  simp [restCompliance, h1, h2, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem rest_missing_fact_pending (f : RestFacts)
    (h1 : f.inquiryOngoing = .established) (h2 : f.foodProvided = .established)
    (h3 : f.necessaryRestProvided = .established)
    (h4 : f.otherLegitimateNeedsMet = .undetermined) :
    restBinding.expected f = .undetermined := by
  change restCompliance f = .undetermined
  simp [restCompliance, h1, h2, h3, h4, FactStatus.and]

/-- 饮食、必要休息等正当需求保障义务的完整三态刻画。 -/
theorem rest_compliance_three_state (f : RestFacts) :
    (restBinding.expected f = .established ↔
      f.inquiryOngoing = .established ∧ f.foodProvided = .established ∧
        f.necessaryRestProvided = .established ∧
        f.otherLegitimateNeedsMet = .established) ∧
    (restBinding.expected f = .negated ↔
      f.inquiryOngoing = .negated ∨ f.foodProvided = .negated ∨
        f.necessaryRestProvided = .negated ∨
        f.otherLegitimateNeedsMet = .negated) ∧
    (restBinding.expected f = .undetermined ↔
      f.inquiryOngoing ≠ .negated ∧ f.foodProvided ≠ .negated ∧
        f.necessaryRestProvided ≠ .negated ∧
        f.otherLegitimateNeedsMet ≠ .negated ∧
        (f.inquiryOngoing = .undetermined ∨ f.foodProvided = .undetermined ∨
          f.necessaryRestProvided = .undetermined ∨
          f.otherLegitimateNeedsMet = .undetermined)) := by
  simp [restBinding, restCompliance, FactStatus.and_eq_established_iff,
    and_eq_negated, and4_eq_undetermined_iff]

/-! ## 第98条：询问笔录核对、更正、签名、自行书写与未成年人通知 -/

@[legal_source] def art98p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 98 "1"
  quotation := "询问笔录应当交被询问人核对；对没有阅读能力的，应当向其宣读。记载有遗漏或者差错的，被询问人可以提出补充或者更正。被询问人确认笔录无误后，应当签名、盖章或者按指印，询问的人民警察也应当在笔录上签名。"

@[legal_source] def art98p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 98 "2"
  quotation := "被询问人要求就被询问事项自行提供书面材料的，应当准许；必要时，人民警察也可以要求被询问人自行书写。"


@[legal_model] structure RecordReviewFacts where
  recordPrepared : FactStatus
  noReadingAbility : FactStatus
  shownForVerification : FactStatus
  readAloud : FactStatus
  omissionOrError : FactStatus
  confirmedAccurate : FactStatus
  intervieweeSigned : FactStatus
  officerSigned : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure RecordReviewOutcome where
  verificationDutyMet : FactStatus
  correctionRequestAvailable : FactStatus
  signatureBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def recordVerificationMet (f : RecordReviewFacts) : FactStatus :=
  f.recordPrepared.and (f.shownForVerification.and
    (f.noReadingAbility.not.or f.readAloud))

@[legal_model] def recordCorrectionAvailable (f : RecordReviewFacts) : FactStatus :=
  f.recordPrepared.and f.omissionOrError

@[legal_model] def recordSignatureBreach (f : RecordReviewFacts) : FactStatus :=
  (f.recordPrepared.and f.confirmedAccurate).and
    (f.intervieweeSigned.and f.officerSigned).not

@[legal_model] def recordReviewOutcome (f : RecordReviewFacts) : RecordReviewOutcome :=
  { verificationDutyMet := recordVerificationMet f
    correctionRequestAvailable := recordCorrectionAvailable f
    signatureBreach := recordSignatureBreach f }

@[legal_model] def recordReviewBinding : LegalModel (RecordReviewFacts → RecordReviewOutcome) :=
  ⟨{ source := art98p1, methods := [.literal]
     conclusion := "笔录应交被询问人核对，无阅读能力者应向其宣读；有遗漏差错时可提出补充或更正；确认无误后双方签名。"
     scopeNote := "官方文本第一款项下连续规定核对、宣读、补充更正与双方签名义务，未重复载明签名句；本模型按各项义务分别核对。签名方式在同一句中以签名、盖章或按指印择一，未细分为三值模型。"
     externalFacts := ["是否制作笔录、阅读能力、是否交核对或宣读、有无遗漏差错、是否确认无误及双方是否签名。"] },
   recordReviewOutcome⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem record_verification_iff (f : RecordReviewFacts) :
    (recordReviewBinding.expected f).verificationDutyMet = .established ↔
      f.recordPrepared = .established ∧ f.shownForVerification = .established ∧
        (f.noReadingAbility = .negated ∨ f.readAloud = .established) := by
  simp [recordReviewBinding, recordReviewOutcome, recordVerificationMet,
    FactStatus.and_eq_established_iff, or_established, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem record_correction_iff (f : RecordReviewFacts) :
    (recordReviewBinding.expected f).correctionRequestAvailable = .established ↔
      f.recordPrepared = .established ∧ f.omissionOrError = .established := by
  simp [recordReviewBinding, recordReviewOutcome, recordCorrectionAvailable,
    FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem record_signature_breach_iff (f : RecordReviewFacts) :
    (recordReviewBinding.expected f).signatureBreach = .established ↔
      f.recordPrepared = .established ∧ f.confirmedAccurate = .established ∧
        (f.intervieweeSigned = .negated ∨ f.officerSigned = .negated) := by
  simp [recordReviewBinding, recordReviewOutcome, recordSignatureBreach,
    FactStatus.and_eq_established_iff, not_established, and_eq_negated, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem record_review_examples :
    let noAbility : RecordReviewFacts :=
      ⟨.established, .established, .established, .negated, .negated, .established,
        .established, .established⟩
    let withAbility : RecordReviewFacts :=
      ⟨.established, .negated, .established, .negated, .negated, .established,
        .established, .established⟩
    let unsigned : RecordReviewFacts :=
      ⟨.established, .negated, .established, .negated, .negated, .established,
        .negated, .established⟩
    (recordReviewOutcome noAbility).verificationDutyMet = .negated ∧
    (recordReviewOutcome withAbility).verificationDutyMet = .established ∧
    (recordReviewOutcome unsigned).signatureBreach = .established := by decide

/-- 笔录核对、更正请求权与签名违反三个分量的完整三态刻画。 -/
theorem record_review_three_state (f : RecordReviewFacts) :
    ((recordReviewBinding.expected f).verificationDutyMet = .established ↔
      f.recordPrepared = .established ∧ f.shownForVerification = .established ∧
        (f.noReadingAbility = .negated ∨ f.readAloud = .established)) ∧
    ((recordReviewBinding.expected f).verificationDutyMet = .negated ↔
      f.recordPrepared = .negated ∨ f.shownForVerification = .negated ∨
        (f.noReadingAbility = .established ∧ f.readAloud = .negated)) ∧
    ((recordReviewBinding.expected f).verificationDutyMet = .undetermined ↔
      f.recordPrepared ≠ .negated ∧ f.shownForVerification ≠ .negated ∧
        (f.noReadingAbility ≠ .established ∨ f.readAloud ≠ .negated) ∧
        (f.recordPrepared = .undetermined ∨
          f.shownForVerification = .undetermined ∨
          (f.noReadingAbility ≠ .negated ∧ f.readAloud ≠ .established ∧
            (f.noReadingAbility = .undetermined ∨
              f.readAloud = .undetermined)))) ∧
    ((recordReviewBinding.expected f).correctionRequestAvailable = .established ↔
      f.recordPrepared = .established ∧ f.omissionOrError = .established) ∧
    ((recordReviewBinding.expected f).correctionRequestAvailable = .negated ↔
      f.recordPrepared = .negated ∨ f.omissionOrError = .negated) ∧
    ((recordReviewBinding.expected f).correctionRequestAvailable = .undetermined ↔
      f.recordPrepared ≠ .negated ∧ f.omissionOrError ≠ .negated ∧
        (f.recordPrepared = .undetermined ∨ f.omissionOrError = .undetermined)) ∧
    ((recordReviewBinding.expected f).signatureBreach = .established ↔
      f.recordPrepared = .established ∧ f.confirmedAccurate = .established ∧
        (f.intervieweeSigned = .negated ∨ f.officerSigned = .negated)) ∧
    ((recordReviewBinding.expected f).signatureBreach = .negated ↔
      f.recordPrepared = .negated ∨ f.confirmedAccurate = .negated ∨
        (f.intervieweeSigned = .established ∧ f.officerSigned = .established)) ∧
    ((recordReviewBinding.expected f).signatureBreach = .undetermined ↔
      f.recordPrepared ≠ .negated ∧ f.confirmedAccurate ≠ .negated ∧
        (f.intervieweeSigned ≠ .established ∨ f.officerSigned ≠ .established) ∧
        (f.recordPrepared = .undetermined ∨ f.confirmedAccurate = .undetermined ∨
          (f.intervieweeSigned ≠ .negated ∧ f.officerSigned ≠ .negated ∧
            (f.intervieweeSigned = .undetermined ∨
              f.officerSigned = .undetermined)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [recordReviewBinding, recordReviewOutcome, recordVerificationMet,
      FactStatus.and_eq_established_iff, or_established, not_eq_established_iff]
  · simp [recordReviewBinding, recordReviewOutcome, recordVerificationMet,
      and_eq_negated, or_eq_negated_iff, not_eq_negated_iff]
  · dsimp only [recordReviewBinding, recordReviewOutcome, recordVerificationMet]
    rw [record_verification_undet_iff]
  · simp [recordReviewBinding, recordReviewOutcome, recordCorrectionAvailable,
      FactStatus.and_eq_established_iff]
  · simp [recordReviewBinding, recordReviewOutcome, recordCorrectionAvailable,
      and_eq_negated]
  · dsimp only [recordReviewBinding, recordReviewOutcome, recordCorrectionAvailable]
    rw [and_eq_undetermined_iff]
  · simp [recordReviewBinding, recordReviewOutcome, recordSignatureBreach,
      FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated,
      and_assoc]
  · simp [recordReviewBinding, recordReviewOutcome, recordSignatureBreach,
      and_eq_negated, not_eq_negated_iff, FactStatus.and_eq_established_iff,
      or_assoc]
  · dsimp only [recordReviewBinding, recordReviewOutcome, recordSignatureBreach]
    rw [and_not_undetermined_iff]
    simp [and_ne_established_iff, and_eq_undetermined_iff]

@[legal_model] structure SelfWrittenFacts where
  inquiryOngoing : FactStatus
  recordAlreadyFormed : FactStatus
  requestsSelfWritten : FactStatus
  selfWrittenAllowed : FactStatus
  necessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def selfWrittenPermissionBreach (f : SelfWrittenFacts) : FactStatus :=
  (f.inquiryOngoing.and f.requestsSelfWritten).and f.selfWrittenAllowed.not

@[legal_model] def officerSelfWritingRequestPermitted (f : SelfWrittenFacts) : FactStatus :=
  f.inquiryOngoing.and f.necessary

@[legal_model] def selfWrittenBinding :
    LegalModel (SelfWrittenFacts → FactStatus × FactStatus) :=
  ⟨{ source := art98p2, methods := [.literal]
     conclusion := "第98条第2款：被询问人要求就被询问事项自行提供书面材料的应当准许；必要时，人民警察也可以要求被询问人自行书写。"
     scopeNote := "以询问场景（处于询问中）而非笔录已形成为前提；第98条第2款没有笔录已制作的前置条件，recordAlreadyFormed 仅作外部事实，不进入义务触发条件。“必要时”保留外部核定；未规定书面材料的具体格式或提交期限。"
     externalFacts := ["是否处于询问场景、笔录是否已形成、被询问人是否要求自行提供书面材料、是否准许及是否必要。"] },
   fun f => (selfWrittenPermissionBreach f, officerSelfWritingRequestPermitted f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem self_written_permission_breach_iff (f : SelfWrittenFacts) :
    (selfWrittenBinding.expected f).1 = .established ↔
      f.inquiryOngoing = .established ∧ f.requestsSelfWritten = .established ∧
        f.selfWrittenAllowed = .negated := by
  change selfWrittenPermissionBreach f = .established ↔ _
  simp [selfWrittenPermissionBreach, FactStatus.and_eq_established_iff, not_established, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem officer_self_writing_permitted_iff (f : SelfWrittenFacts) :
    (selfWrittenBinding.expected f).2 = .established ↔
      f.inquiryOngoing = .established ∧ f.necessary = .established := by
  change officerSelfWritingRequestPermitted f = .established ↔ _
  simp [officerSelfWritingRequestPermitted, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。询问场景中即使笔录尚未形成，被询问人
要求自行提供书面材料仍应准许，拒绝即构成第98条第2款义务违反。 -/
theorem self_written_refusal_before_record (f : SelfWrittenFacts)
    (hinq : f.inquiryOngoing = .established)
    (hreq : f.requestsSelfWritten = .established)
    (hallow : f.selfWrittenAllowed = .negated)
    (hrec : f.recordAlreadyFormed = .negated) :
    f.recordAlreadyFormed = .negated ∧
      (selfWrittenBinding.expected f).1 = .established := by
  refine ⟨hrec, ?_⟩
  change selfWrittenPermissionBreach f = .established
  simp [selfWrittenPermissionBreach, FactStatus.and_eq_established_iff,
    not_established, hinq, hreq, hallow]

/-- 自行提供书面材料的准许义务违反与警员要求自行书写权限两个分量的完整三态刻画。
触发只取决于询问场景，不以笔录已形成（recordAlreadyFormed）为前提。 -/
theorem self_written_three_state (f : SelfWrittenFacts) :
    ((selfWrittenBinding.expected f).1 = .established ↔
      f.inquiryOngoing = .established ∧ f.requestsSelfWritten = .established ∧
        f.selfWrittenAllowed = .negated) ∧
    ((selfWrittenBinding.expected f).1 = .negated ↔
      f.inquiryOngoing = .negated ∨ f.requestsSelfWritten = .negated ∨
        f.selfWrittenAllowed = .established) ∧
    ((selfWrittenBinding.expected f).1 = .undetermined ↔
      f.inquiryOngoing ≠ .negated ∧ f.requestsSelfWritten ≠ .negated ∧
        f.selfWrittenAllowed ≠ .established ∧
        (f.inquiryOngoing = .undetermined ∨
          f.requestsSelfWritten = .undetermined ∨
          f.selfWrittenAllowed = .undetermined)) ∧
    ((selfWrittenBinding.expected f).2 = .established ↔
      f.inquiryOngoing = .established ∧ f.necessary = .established) ∧
    ((selfWrittenBinding.expected f).2 = .negated ↔
      f.inquiryOngoing = .negated ∨ f.necessary = .negated) ∧
    ((selfWrittenBinding.expected f).2 = .undetermined ↔
      f.inquiryOngoing ≠ .negated ∧ f.necessary ≠ .negated ∧
        (f.inquiryOngoing = .undetermined ∨ f.necessary = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [selfWrittenBinding, selfWrittenPermissionBreach,
      FactStatus.and_eq_established_iff, not_eq_established_iff]
    exact and_assoc
  · simp [selfWrittenBinding, selfWrittenPermissionBreach, and_eq_negated,
      not_eq_negated_iff]
    exact or_assoc
  · dsimp only [selfWrittenBinding, selfWrittenPermissionBreach]
    rw [and_not_undetermined_iff]
  · simp [selfWrittenBinding, officerSelfWritingRequestPermitted,
      FactStatus.and_eq_established_iff]
  · simp [selfWrittenBinding, officerSelfWritingRequestPermitted, and_eq_negated]
  · simp [selfWrittenBinding, officerSelfWritingRequestPermitted,
      and_eq_undetermined_iff]

@[legal_model] structure MinorNoticeFacts where
  minorUnder18 : FactStatus
  parentOrGuardianNotified : FactStatus
  parentOrGuardianCannotAttend : FactStatus
  suitableAdultNotified : FactStatus
  circumstancesRecorded : FactStatus
  trulyUnableToNotify : FactStatus
  notifiedButNotAppeared : FactStatus
  transcriptNoted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure MinorNoticeOutcome where
  guardianNoticeDischarged : FactStatus
  substituteRoutePermitted : FactStatus
  substituteRecordBreach : FactStatus
  transcriptNoteRequired : FactStatus
  transcriptNoteBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def minorGuardianNoticeDischarged (f : MinorNoticeFacts) : FactStatus :=
  f.minorUnder18.and
    (f.parentOrGuardianNotified.or (f.trulyUnableToNotify.and f.transcriptNoted))

@[legal_model] def minorSubstituteRoutePermitted (f : MinorNoticeFacts) : FactStatus :=
  f.minorUnder18.and f.parentOrGuardianCannotAttend

@[legal_model] def minorSubstituteRecordBreach (f : MinorNoticeFacts) : FactStatus :=
  ((minorSubstituteRoutePermitted f).and f.suitableAdultNotified).and
    f.circumstancesRecorded.not

@[legal_model] def minorTranscriptNoteRequired (f : MinorNoticeFacts) : FactStatus :=
  f.minorUnder18.and (f.trulyUnableToNotify.or f.notifiedButNotAppeared)

@[legal_model] def minorTranscriptNoteBreach (f : MinorNoticeFacts) : FactStatus :=
  (minorTranscriptNoteRequired f).and f.transcriptNoted.not

@[legal_model] def minorNoticeOutcome (f : MinorNoticeFacts) : MinorNoticeOutcome :=
  { guardianNoticeDischarged := minorGuardianNoticeDischarged f
    substituteRoutePermitted := minorSubstituteRoutePermitted f
    substituteRecordBreach := minorSubstituteRecordBreach f
    transcriptNoteRequired := minorTranscriptNoteRequired f
    transcriptNoteBreach := minorTranscriptNoteBreach f }

@[legal_model] def minorNoticeBinding : LegalModel (MinorNoticeFacts → MinorNoticeOutcome) :=
  ⟨{ source := art98p3, methods := [.literal, .systematic]
     conclusion := "询问不满十八周岁者应通知父母或其他监护人到场；不能到场时可通知其他合适成年人并记录；确实无法通知或通知后未到场应在笔录注明。"
     scopeNote := "“等合适成年人”为开放范围，由外部事实核定其资格；未成年通知分支与第97条第2款家属通知分别绑定，不互相移植条件。"
     externalFacts := ["是否不满十八周岁、是否通知监护人、监护人或合适成年人能否到场、是否记录及是否确实无法通知或通知后未到场。"] },
   minorNoticeOutcome⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem minor_guardian_notice_iff (f : MinorNoticeFacts) :
    (minorNoticeBinding.expected f).guardianNoticeDischarged = .established ↔
      f.minorUnder18 = .established ∧
        (f.parentOrGuardianNotified = .established ∨
          (f.trulyUnableToNotify = .established ∧ f.transcriptNoted = .established)) := by
  simp [minorNoticeBinding, minorNoticeOutcome, minorGuardianNoticeDischarged,
    FactStatus.and_eq_established_iff, or_established]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem minor_substitute_iff (f : MinorNoticeFacts) :
    (minorNoticeBinding.expected f).substituteRoutePermitted = .established ↔
      f.minorUnder18 = .established ∧ f.parentOrGuardianCannotAttend = .established := by
  simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRoutePermitted,
    FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem minor_substitute_record_breach_iff (f : MinorNoticeFacts) :
    (minorNoticeBinding.expected f).substituteRecordBreach = .established ↔
      f.minorUnder18 = .established ∧ f.parentOrGuardianCannotAttend = .established ∧
        f.suitableAdultNotified = .established ∧ f.circumstancesRecorded = .negated := by
  simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRecordBreach,
    minorSubstituteRoutePermitted, FactStatus.and_eq_established_iff, not_established, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem minor_transcript_note_iff (f : MinorNoticeFacts) :
    ((minorNoticeBinding.expected f).transcriptNoteRequired = .established ↔
      f.minorUnder18 = .established ∧
        (f.trulyUnableToNotify = .established ∨ f.notifiedButNotAppeared = .established)) ∧
    ((minorNoticeBinding.expected f).transcriptNoteBreach = .established ↔
      (minorNoticeBinding.expected f).transcriptNoteRequired = .established ∧
        f.transcriptNoted = .negated) := by
  constructor
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteRequired,
      FactStatus.and_eq_established_iff, or_established]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteBreach,
      FactStatus.and_eq_established_iff, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem minor_has_unable_notice_branch (f : MinorNoticeFacts)
    (h1 : f.minorUnder18 = .established)
    (h2 : f.trulyUnableToNotify = .established) :
    (minorNoticeBinding.expected f).transcriptNoteRequired = .established := by
  change minorTranscriptNoteRequired f = .established
  simp [minorTranscriptNoteRequired, h1, h2, FactStatus.and, FactStatus.or]

/-- 未成年人通知五个分量的完整三态刻画：监护人通知履行、合适成年人替代路径、
替代记录违反、笔录注明触发与笔录注明违反。 -/
theorem minor_notice_three_state (f : MinorNoticeFacts) :
    ((minorNoticeBinding.expected f).guardianNoticeDischarged = .established ↔
      f.minorUnder18 = .established ∧
        (f.parentOrGuardianNotified = .established ∨
          (f.trulyUnableToNotify = .established ∧
            f.transcriptNoted = .established))) ∧
    ((minorNoticeBinding.expected f).guardianNoticeDischarged = .negated ↔
      f.minorUnder18 = .negated ∨
        (f.parentOrGuardianNotified = .negated ∧
          (f.trulyUnableToNotify = .negated ∨ f.transcriptNoted = .negated))) ∧
    ((minorNoticeBinding.expected f).guardianNoticeDischarged = .undetermined ↔
      f.minorUnder18 ≠ .negated ∧
        (f.parentOrGuardianNotified.or
          (f.trulyUnableToNotify.and f.transcriptNoted)) ≠ .negated ∧
        (f.minorUnder18 = .undetermined ∨
          (f.parentOrGuardianNotified.or
            (f.trulyUnableToNotify.and f.transcriptNoted)) = .undetermined)) ∧
    ((minorNoticeBinding.expected f).substituteRoutePermitted = .established ↔
      f.minorUnder18 = .established ∧
        f.parentOrGuardianCannotAttend = .established) ∧
    ((minorNoticeBinding.expected f).substituteRoutePermitted = .negated ↔
      f.minorUnder18 = .negated ∨
        f.parentOrGuardianCannotAttend = .negated) ∧
    ((minorNoticeBinding.expected f).substituteRoutePermitted = .undetermined ↔
      f.minorUnder18 ≠ .negated ∧ f.parentOrGuardianCannotAttend ≠ .negated ∧
        (f.minorUnder18 = .undetermined ∨
          f.parentOrGuardianCannotAttend = .undetermined)) ∧
    ((minorNoticeBinding.expected f).substituteRecordBreach = .established ↔
      f.minorUnder18 = .established ∧
        f.parentOrGuardianCannotAttend = .established ∧
        f.suitableAdultNotified = .established ∧
        f.circumstancesRecorded = .negated) ∧
    ((minorNoticeBinding.expected f).substituteRecordBreach = .negated ↔
      f.minorUnder18 = .negated ∨
        f.parentOrGuardianCannotAttend = .negated ∨
        f.suitableAdultNotified = .negated ∨
        f.circumstancesRecorded = .established) ∧
    ((minorNoticeBinding.expected f).substituteRecordBreach = .undetermined ↔
      (f.minorUnder18.and f.parentOrGuardianCannotAttend) ≠ .negated ∧
        f.suitableAdultNotified ≠ .negated ∧
        f.circumstancesRecorded ≠ .established ∧
        ((f.minorUnder18.and f.parentOrGuardianCannotAttend) = .undetermined ∨
          f.suitableAdultNotified = .undetermined ∨
          f.circumstancesRecorded = .undetermined)) ∧
    ((minorNoticeBinding.expected f).transcriptNoteRequired = .established ↔
      f.minorUnder18 = .established ∧
        (f.trulyUnableToNotify = .established ∨
          f.notifiedButNotAppeared = .established)) ∧
    ((minorNoticeBinding.expected f).transcriptNoteRequired = .negated ↔
      f.minorUnder18 = .negated ∨
        (f.trulyUnableToNotify = .negated ∧
          f.notifiedButNotAppeared = .negated)) ∧
    ((minorNoticeBinding.expected f).transcriptNoteRequired = .undetermined ↔
      f.minorUnder18 ≠ .negated ∧
        (f.trulyUnableToNotify.or f.notifiedButNotAppeared) ≠ .negated ∧
        (f.minorUnder18 = .undetermined ∨
          (f.trulyUnableToNotify.or f.notifiedButNotAppeared) = .undetermined)) ∧
    ((minorNoticeBinding.expected f).transcriptNoteBreach = .established ↔
      f.minorUnder18 = .established ∧
        (f.trulyUnableToNotify = .established ∨
          f.notifiedButNotAppeared = .established) ∧
        f.transcriptNoted = .negated) ∧
    ((minorNoticeBinding.expected f).transcriptNoteBreach = .negated ↔
      f.minorUnder18 = .negated ∨
        (f.trulyUnableToNotify = .negated ∧
          f.notifiedButNotAppeared = .negated) ∨
        f.transcriptNoted = .established) ∧
    ((minorNoticeBinding.expected f).transcriptNoteBreach = .undetermined ↔
      f.minorUnder18 ≠ .negated ∧
        (f.trulyUnableToNotify.or f.notifiedButNotAppeared) ≠ .negated ∧
        f.transcriptNoted ≠ .established ∧
        (f.minorUnder18 = .undetermined ∨
          (f.trulyUnableToNotify.or f.notifiedButNotAppeared) = .undetermined ∨
          f.transcriptNoted = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [minorNoticeBinding, minorNoticeOutcome, minorGuardianNoticeDischarged,
      FactStatus.and_eq_established_iff, or_established]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorGuardianNoticeDischarged,
      and_eq_negated, or_eq_negated_iff]
  · dsimp only [minorNoticeBinding, minorNoticeOutcome, minorGuardianNoticeDischarged]
    rw [and_eq_undetermined_iff]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRoutePermitted,
      FactStatus.and_eq_established_iff]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRoutePermitted,
      and_eq_negated]
  · dsimp only [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRoutePermitted]
    rw [and_eq_undetermined_iff]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRecordBreach,
      minorSubstituteRoutePermitted, FactStatus.and_eq_established_iff,
      not_eq_established_iff]
    repeat rw [and_assoc]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRecordBreach,
      minorSubstituteRoutePermitted, and_eq_negated, not_eq_negated_iff,
      or_assoc]
  · dsimp only [minorNoticeBinding, minorNoticeOutcome, minorSubstituteRecordBreach,
      minorSubstituteRoutePermitted]
    rw [and_not_undetermined_iff]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteRequired,
      FactStatus.and_eq_established_iff, or_established]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteRequired,
      and_eq_negated, or_eq_negated_iff]
  · dsimp only [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteRequired]
    rw [and_eq_undetermined_iff]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteBreach,
      minorTranscriptNoteRequired, FactStatus.and_eq_established_iff, or_established,
      not_eq_established_iff]
    repeat rw [and_assoc]
  · simp [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteBreach,
      minorTranscriptNoteRequired, and_eq_negated, or_eq_negated_iff,
      not_eq_negated_iff, or_assoc]
  · dsimp only [minorNoticeBinding, minorNoticeOutcome, minorTranscriptNoteBreach,
      minorTranscriptNoteRequired]
    rw [and_not_undetermined_iff]

/-! ## 第99条：询问被侵害人、其他证人 -/

@[legal_source] def art99p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 99 "1"
  quotation := "人民警察询问被侵害人或者其他证人，可以在现场进行，也可以到其所在单位、住处或者其提出的地点进行；必要时，也可以通知其到公安机关提供证言。"

@[legal_source] def art99p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 99 "2"
  quotation := "人民警察在公安机关以外询问被侵害人或者其他证人，应当出示人民警察证。"

@[legal_source] def art99p3 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 99 "3"
  quotation := "询问被侵害人或者其他证人，同时适用本法第九十八条的规定。"

@[legal_model, legal_non_action] inductive WitnessInterviewPlace where
  | scene
  | unit
  | residence
  | proposedPlace
  | publicSecurityOrgan
  deriving DecidableEq, Repr

@[legal_model] def witnessPlaces : LegalModel (List WitnessInterviewPlace) :=
  ⟨{ source := art99p1, methods := [.literal]
     conclusion := "询问被侵害人、其他证人的地点包括现场、所在单位、住处、其提出的地点；必要时可通知到公安机关提供证言。"
     scopeNote := "“必要时”仅修饰公安机关路径，由外部事实核定；不推定具体地点均同等便利或已实际取得同意。" },
   [.scene, .unit, .residence, .proposedPlace, .publicSecurityOrgan]⟩

@[legal_model] def witnessPlacesMapping : LegalModel.EnumerationMapping witnessPlaces where
  entries := [("现场", [.scene]), ("其所在单位", [.unit]), ("住处", [.residence]),
    ("其提出的地点", [.proposedPlace]),
    ("通知其到公安机关提供证言", [.publicSecurityOrgan])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 公安机关路径以“必要时”为条件；其他四类地点在本款许可范围内。 -/
@[legal_model] def witnessPlacePermitted (place : WitnessInterviewPlace)
    (necessary : FactStatus) : FactStatus :=
  match place with
  | .publicSecurityOrgan => necessary
  | _ => .established

@[legal_model] def witnessPlaceBinding :
    LegalModel (WitnessInterviewPlace → FactStatus → FactStatus) :=
  ⟨{ source := art99p1, methods := [.literal]
     conclusion := "现场、单位、住处及其提出地点可直接许可；通知到公安机关须以必要为前提。"
     scopeNote := "只核地点许可，不决定具体询问时间、陪同人员或是否实际到公安机关。"
     externalFacts := ["地点类别及通知到公安机关是否必要。"] },
   witnessPlacePermitted⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem witness_place_iff (place : WitnessInterviewPlace) (necessary : FactStatus) :
    witnessPlaceBinding.expected place necessary = .established ↔
      place ≠ .publicSecurityOrgan ∨ necessary = .established := by
  cases place <;> simp [witnessPlaceBinding, witnessPlacePermitted]

/-- 证人询问地点许可的完整三态刻画。 -/
theorem witness_place_three_state (place : WitnessInterviewPlace) (necessary : FactStatus) :
    (witnessPlaceBinding.expected place necessary = .established ↔
      place ≠ .publicSecurityOrgan ∨ necessary = .established) ∧
    (witnessPlaceBinding.expected place necessary = .negated ↔
      place = .publicSecurityOrgan ∧ necessary = .negated) ∧
    (witnessPlaceBinding.expected place necessary = .undetermined ↔
      place = .publicSecurityOrgan ∧ necessary = .undetermined) := by
  cases place <;> simp [witnessPlaceBinding, witnessPlacePermitted]

/-- 公安机关以外询问的出示证件义务；公安机关内部询问不触发该义务。 -/
@[legal_model] def outsidePoliceIdentificationBreach (place : WitnessInterviewPlace)
    (shown : FactStatus) : FactStatus :=
  match place with
  | .publicSecurityOrgan => .negated
  | _ => shown.not

@[legal_model] def witnessIdBinding :
    LegalModel (WitnessInterviewPlace → FactStatus → FactStatus) :=
  ⟨{ source := art99p2, methods := [.literal]
     conclusion := "在公安机关以外询问被侵害人或其他证人应出示人民警察证；在公安机关内询问不触发本款义务。"
     scopeNote := "只核地点与出示义务，不将未着装或未主动表明身份的其他情形纳入本处。"
     externalFacts := ["询问地点是否在公安机关以外、是否出示人民警察证。"] },
   outsidePoliceIdentificationBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem witness_id_breach_iff (place : WitnessInterviewPlace) (shown : FactStatus) :
    witnessIdBinding.expected place shown = .established ↔
      place ≠ .publicSecurityOrgan ∧ shown = .negated := by
  cases place <;> simp [witnessIdBinding, outsidePoliceIdentificationBreach, not_established]

/-- 公安机关以外询问出示证件违反义务的完整三态刻画。 -/
theorem witness_id_three_state (place : WitnessInterviewPlace) (shown : FactStatus) :
    (witnessIdBinding.expected place shown = .established ↔
      place ≠ .publicSecurityOrgan ∧ shown = .negated) ∧
    (witnessIdBinding.expected place shown = .negated ↔
      place = .publicSecurityOrgan ∨ shown = .established) ∧
    (witnessIdBinding.expected place shown = .undetermined ↔
      place ≠ .publicSecurityOrgan ∧ shown = .undetermined) := by
  cases place <;>
    simp [witnessIdBinding, outsidePoliceIdentificationBreach,
      not_eq_established_iff, not_eq_negated_iff, not_eq_undetermined_iff]

/-- 第99条第3款转致第98条：询问证人、被侵害人的笔录规则复用第98条已绑定模型。 -/
@[legal_model] def witnessRecordP1Binding :
    LegalModel (RecordReviewFacts → RecordReviewOutcome) :=
  ⟨{ source := art99p3, methods := [.literal, .systematic]
     supporting := [⟨art98p1, .relatedProvision,
       "第98条第1款核对、宣读、补充更正及签名规则经第99条第3款转致适用于证人、被侵害人。"⟩]
     conclusion := "询问被侵害人、其他证人同时适用第98条；笔录规则与第98条绑定模型一致。"
     scopeNote := "本模型仅显式转致第98条第1款；第2款由下一绑定核对；第3款未成年人通知分支不在本转致中建模，被侵害人或证人为未成年人时须另行核对。" },
   recordReviewOutcome⟩

@[legal_model] def witnessRecordP2Binding :
    LegalModel (SelfWrittenFacts → FactStatus × FactStatus) :=
  ⟨{ source := art99p3, methods := [.literal, .systematic]
     supporting := [⟨art98p2, .relatedProvision,
       "第98条第2款自行提供书面材料规则经第99条第3款转致适用于证人、被侵害人。"⟩]
     conclusion := "被侵害人、其他证人要求自行提供书面材料或被告知自行书写时，适用第98条第2款规则。"
     scopeNote := "仅转致核验，不新增独立要件。" },
   fun f => (selfWrittenPermissionBreach f, officerSelfWritingRequestPermitted f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem witness_art98_p1_equivalence (f : RecordReviewFacts) :
    witnessRecordP1Binding.expected f = recordReviewBinding.expected f := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem witness_art98_p2_equivalence (f : SelfWrittenFacts) :
    witnessRecordP2Binding.expected f = selfWrittenBinding.expected f := by
  rfl

/-! ## 第100条：异地委托询问与远程视频询问 -/

@[legal_source] def art100p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 100 "1"
  quotation := "违反治安管理行为人、被侵害人或者其他证人在异地的，公安机关可以委托异地公安机关代为询问，也可以通过公安机关的视频系统远程询问。"

@[legal_source] def art100p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 100 "2"
  quotation := "通过远程视频方式询问的，应当向被询问人宣读询问笔录，被询问人确认笔录无误后，询问的人民警察应当在笔录上注明。\n询问和宣读过程应当全程同步录音录像。"

@[legal_model, legal_non_action] inductive DistantInterviewRoute where
  | entrusted
  | remoteVideo
  deriving DecidableEq, Repr

@[legal_model] def distantInterviewRoutes : LegalModel (List DistantInterviewRoute) :=
  ⟨{ source := art100p1, methods := [.literal]
     conclusion := "对象在异地时，公安机关可委托异地公安机关代为询问，也可通过公安机关视频系统远程询问。"
     scopeNote := "两项均为可选择路径，不推定必须委托或远程；不判断异地管辖或受委托机关具体办理。" },
   [.entrusted, .remoteVideo]⟩

@[legal_model] def distantInterviewRoutesMapping :
    LegalModel.EnumerationMapping distantInterviewRoutes where
  entries := [("委托异地公安机关代为询问", [.entrusted]),
    ("通过公安机关的视频系统远程询问", [.remoteVideo])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 两种异地路径均以对象在异地为适用前提；路径选择自由不替代异地要件。 -/
@[legal_model] def distantRoutePermitted (route : DistantInterviewRoute)
    (inDifferentPlace : FactStatus) : FactStatus :=
  match route with
  | .entrusted => inDifferentPlace
  | .remoteVideo => inDifferentPlace

@[legal_model] def distantRouteBinding :
    LegalModel (DistantInterviewRoute → FactStatus → FactStatus) :=
  ⟨{ source := art100p1, methods := [.literal]
     conclusion := "委托异地公安机关代为询问与公安机关视频系统远程询问均以对象在异地为前提。"
     scopeNote := "不判断具体选择哪一路径，也不判断远程系统是否满足技术条件。"
     externalFacts := ["被询问人是否在异地。"] },
   distantRoutePermitted⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distant_route_iff (route : DistantInterviewRoute) (inDifferentPlace : FactStatus) :
    distantRouteBinding.expected route inDifferentPlace = .established ↔
      inDifferentPlace = .established := by
  cases route <;> simp [distantRouteBinding, distantRoutePermitted]

/-- 异地委托或远程视频两条路径许可的完整三态刻画。 -/
theorem distant_route_three_state (route : DistantInterviewRoute)
    (inDifferentPlace : FactStatus) :
    (distantRouteBinding.expected route inDifferentPlace = .established ↔
      inDifferentPlace = .established) ∧
    (distantRouteBinding.expected route inDifferentPlace = .negated ↔
      inDifferentPlace = .negated) ∧
    (distantRouteBinding.expected route inDifferentPlace = .undetermined ↔
      inDifferentPlace = .undetermined) := by
  cases route <;> simp [distantRouteBinding, distantRoutePermitted]

@[legal_model] structure RemoteVideoFacts where
  inDifferentPlace : FactStatus
  remoteVideoUsed : FactStatus
  recordReadToInterviewee : FactStatus
  confirmedAccurate : FactStatus
  officerNoted : FactStatus
  continuousSyncRecording : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure RemoteVideoOutcome where
  routeActive : FactStatus
  readBreach : FactStatus
  noteBreach : FactStatus
  procedureBreach : FactStatus
  recordingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def remoteRouteActive (f : RemoteVideoFacts) : FactStatus :=
  f.inDifferentPlace.and f.remoteVideoUsed

@[legal_auxiliary "远程视频宣读并确认无误后注明的合成履行状态，供履行条件定理复用"]
def remoteReadAndNoteMet (f : RemoteVideoFacts) : FactStatus :=
  f.recordReadToInterviewee.and (f.confirmedAccurate.and f.officerNoted)

/-- 未向被询问人宣读询问笔录的违反分支。 -/
@[legal_model] def remoteReadBreach (f : RemoteVideoFacts) : FactStatus :=
  (remoteRouteActive f).and f.recordReadToInterviewee.not

/-- 被询问人确认笔录无误后，警察未在笔录上注明的违反分支；有异议待更正时尚未
进入注明义务。 -/
@[legal_model] def remoteNoteBreach (f : RemoteVideoFacts) : FactStatus :=
  (remoteRouteActive f).and (f.confirmedAccurate.and f.officerNoted.not)

@[legal_model] def remoteProcedureBreach (f : RemoteVideoFacts) : FactStatus :=
  (remoteReadBreach f).or (remoteNoteBreach f)

@[legal_model] def remoteRecordingBreach (f : RemoteVideoFacts) : FactStatus :=
  (remoteRouteActive f).and f.continuousSyncRecording.not

@[legal_model] def remoteVideoOutcome (f : RemoteVideoFacts) : RemoteVideoOutcome :=
  { routeActive := remoteRouteActive f
    readBreach := remoteReadBreach f
    noteBreach := remoteNoteBreach f
    procedureBreach := remoteProcedureBreach f
    recordingBreach := remoteRecordingBreach f }

@[legal_model] def remoteVideoBinding : LegalModel (RemoteVideoFacts → RemoteVideoOutcome) :=
  ⟨{ source := art100p2, methods := [.literal, .systematic]
     supporting := [⟨art100p1, .relatedProvision, "远程视频询问路径属于第100条第1款异地情形。"⟩]
     conclusion := "采用公安机关远程视频询问时，应向被询问人宣读询问笔录；被询问人确认笔录无误后，询问的人民警察应当在笔录上注明；且询问和宣读全过程同步录音录像。"
     scopeNote := "只判断本款远程视频路径的两项程序义务与录音录像：未宣读与确认无误后未注明分别为独立违反分支；有异议尚未确认无误时不触发注明义务。委托代为询问的场所程序另由受托公安机关依法办理。"
     externalFacts := ["对象是否异地、是否采用远程视频、笔录是否宣读、是否确认无误、是否注明及是否全程同步录音录像。"] },
   remoteVideoOutcome⟩

@[legal_auxiliary "未宣读违反分支的成立条件"]
private theorem remoteReadBreach_iff (f : RemoteVideoFacts) :
    remoteReadBreach f = .established ↔
      remoteRouteActive f = .established ∧ f.recordReadToInterviewee = .negated := by
  simp [remoteReadBreach, FactStatus.and_eq_established_iff, not_established]

@[legal_auxiliary "确认无误后未注明违反分支的成立条件"]
private theorem remoteNoteBreach_iff (f : RemoteVideoFacts) :
    remoteNoteBreach f = .established ↔
      remoteRouteActive f = .established ∧
        (f.confirmedAccurate = .established ∧ f.officerNoted = .negated) := by
  simp [remoteNoteBreach, FactStatus.and_eq_established_iff, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem remote_route_active_iff (f : RemoteVideoFacts) :
    (remoteVideoBinding.expected f).routeActive = .established ↔
      f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established := by
  simp [remoteVideoBinding, remoteVideoOutcome, remoteRouteActive, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem remote_read_note_met_iff (f : RemoteVideoFacts) :
    remoteReadAndNoteMet f = .established ↔
      f.recordReadToInterviewee = .established ∧ f.confirmedAccurate = .established ∧
        f.officerNoted = .established := by
  simp [remoteReadAndNoteMet, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。程序违反拆分为未宣读与确认无误后未注明
两个独立分支，任一成立即构成程序违反。 -/
theorem remote_procedure_breach_iff (f : RemoteVideoFacts) :
    (remoteVideoBinding.expected f).procedureBreach = .established ↔
      (remoteRouteActive f = .established ∧ f.recordReadToInterviewee = .negated) ∨
      (remoteRouteActive f = .established ∧
        (f.confirmedAccurate = .established ∧ f.officerNoted = .negated)) := by
  change (remoteReadBreach f).or (remoteNoteBreach f) = .established ↔ _
  rw [or_established, remoteReadBreach_iff, remoteNoteBreach_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem remote_recording_breach_iff (f : RemoteVideoFacts) :
    (remoteVideoBinding.expected f).recordingBreach = .established ↔
      remoteRouteActive f = .established ∧ f.continuousSyncRecording = .negated := by
  change (remoteRouteActive f).and f.continuousSyncRecording.not = .established ↔ _
  simp [FactStatus.and_eq_established_iff, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem remote_video_examples :
    (remoteVideoOutcome ⟨.established, .established, .established, .established,
      .established, .negated⟩).recordingBreach = .established ∧
    (remoteVideoOutcome ⟨.undetermined, .established, .negated, .established,
      .established, .negated⟩).procedureBreach = .undetermined := by decide

/-- 防误报；不作为缺陷入库；待法学复核。核验未宣读违反、确认无误后未注明违反，
以及被询问人有异议待更正时未注明不构成该分支违反。 -/
theorem remote_procedure_breach_examples :
    let notRead : RemoteVideoFacts :=
      ⟨.established, .established, .negated, .negated, .negated, .established⟩
    let confirmedNotNoted : RemoteVideoFacts :=
      ⟨.established, .established, .established, .established, .negated, .established⟩
    let objected : RemoteVideoFacts :=
      ⟨.established, .established, .established, .negated, .negated, .established⟩
    (remoteVideoOutcome notRead).readBreach = .established ∧
    (remoteVideoOutcome confirmedNotNoted).readBreach = .negated ∧
    (remoteVideoOutcome confirmedNotNoted).noteBreach = .established ∧
    (remoteVideoOutcome confirmedNotNoted).procedureBreach = .established ∧
    (remoteVideoOutcome objected).noteBreach = .negated ∧
    (remoteVideoOutcome objected).procedureBreach = .negated := by decide

/-- 远程视频询问五个分量的完整三态刻画：路径激活、未宣读违反、未注明违反、
程序违反与同步录音录像违反。 -/
theorem remote_video_three_state (f : RemoteVideoFacts) :
    ((remoteVideoBinding.expected f).routeActive = .established ↔
      f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established) ∧
    ((remoteVideoBinding.expected f).routeActive = .negated ↔
      f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated) ∧
    ((remoteVideoBinding.expected f).routeActive = .undetermined ↔
      f.inDifferentPlace ≠ .negated ∧ f.remoteVideoUsed ≠ .negated ∧
        (f.inDifferentPlace = .undetermined ∨
          f.remoteVideoUsed = .undetermined)) ∧
    ((remoteVideoBinding.expected f).readBreach = .established ↔
      f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established ∧
        f.recordReadToInterviewee = .negated) ∧
    ((remoteVideoBinding.expected f).readBreach = .negated ↔
      f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated ∨
        f.recordReadToInterviewee = .established) ∧
    ((remoteVideoBinding.expected f).readBreach = .undetermined ↔
      f.inDifferentPlace ≠ .negated ∧ f.remoteVideoUsed ≠ .negated ∧
        f.recordReadToInterviewee ≠ .established ∧
        (f.inDifferentPlace = .undetermined ∨
          f.remoteVideoUsed = .undetermined ∨
          f.recordReadToInterviewee = .undetermined)) ∧
    ((remoteVideoBinding.expected f).noteBreach = .established ↔
      f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established ∧
        f.confirmedAccurate = .established ∧ f.officerNoted = .negated) ∧
    ((remoteVideoBinding.expected f).noteBreach = .negated ↔
      f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated ∨
        f.confirmedAccurate = .negated ∨ f.officerNoted = .established) ∧
    ((remoteVideoBinding.expected f).noteBreach = .undetermined ↔
      f.inDifferentPlace ≠ .negated ∧ f.remoteVideoUsed ≠ .negated ∧
        f.confirmedAccurate ≠ .negated ∧ f.officerNoted ≠ .established ∧
        (f.inDifferentPlace = .undetermined ∨
          f.remoteVideoUsed = .undetermined ∨
          f.confirmedAccurate = .undetermined ∨
          f.officerNoted = .undetermined)) ∧
    ((remoteVideoBinding.expected f).procedureBreach = .established ↔
      (f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established ∧
        f.recordReadToInterviewee = .negated) ∨
      (f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established ∧
        f.confirmedAccurate = .established ∧ f.officerNoted = .negated)) ∧
    ((remoteVideoBinding.expected f).procedureBreach = .negated ↔
      (f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated ∨
        f.recordReadToInterviewee = .established) ∧
      (f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated ∨
        f.confirmedAccurate = .negated ∨ f.officerNoted = .established)) ∧
    ((remoteVideoBinding.expected f).procedureBreach = .undetermined ↔
      (f.inDifferentPlace.and f.remoteVideoUsed).and
          f.recordReadToInterviewee.not ≠ .established ∧
        (f.inDifferentPlace.and f.remoteVideoUsed).and
          (f.confirmedAccurate.and f.officerNoted.not) ≠ .established ∧
        ((f.inDifferentPlace.and f.remoteVideoUsed).and
            f.recordReadToInterviewee.not = .undetermined ∨
          (f.inDifferentPlace.and f.remoteVideoUsed).and
            (f.confirmedAccurate.and f.officerNoted.not) = .undetermined)) ∧
    ((remoteVideoBinding.expected f).recordingBreach = .established ↔
      f.inDifferentPlace = .established ∧ f.remoteVideoUsed = .established ∧
        f.continuousSyncRecording = .negated) ∧
    ((remoteVideoBinding.expected f).recordingBreach = .negated ↔
      f.inDifferentPlace = .negated ∨ f.remoteVideoUsed = .negated ∨
        f.continuousSyncRecording = .established) ∧
    ((remoteVideoBinding.expected f).recordingBreach = .undetermined ↔
      f.inDifferentPlace ≠ .negated ∧ f.remoteVideoUsed ≠ .negated ∧
        f.continuousSyncRecording ≠ .established ∧
        (f.inDifferentPlace = .undetermined ∨
          f.remoteVideoUsed = .undetermined ∨
          f.continuousSyncRecording = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteRouteActive,
      FactStatus.and_eq_established_iff]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteRouteActive, and_eq_negated]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteRouteActive,
      and_eq_undetermined_iff]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteReadBreach,
      remoteRouteActive, FactStatus.and_eq_established_iff, not_eq_established_iff]
    exact and_assoc
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteReadBreach,
      remoteRouteActive, and_eq_negated, not_eq_negated_iff, or_assoc]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteReadBreach,
      remoteRouteActive]
    rw [and_not_undetermined_iff]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteNoteBreach,
      remoteRouteActive, FactStatus.and_eq_established_iff, not_eq_established_iff,
      and_assoc]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteNoteBreach,
      remoteRouteActive, and_eq_negated, not_eq_negated_iff, or_assoc]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteNoteBreach,
      remoteRouteActive]
    rw [remote_note_undet_iff]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteProcedureBreach,
      remoteReadBreach, remoteNoteBreach, remoteRouteActive]
    simp [or_established, FactStatus.and_eq_established_iff, not_eq_established_iff]
    repeat rw [and_assoc]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteProcedureBreach,
      remoteReadBreach, remoteNoteBreach, remoteRouteActive]
    simp [or_eq_negated_iff, and_eq_negated, not_eq_negated_iff, or_assoc]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteProcedureBreach,
      remoteReadBreach, remoteNoteBreach, remoteRouteActive]
    rw [or_eq_undetermined_iff]
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteRecordingBreach,
      remoteRouteActive, FactStatus.and_eq_established_iff, not_eq_established_iff]
    exact and_assoc
  · simp [remoteVideoBinding, remoteVideoOutcome, remoteRecordingBreach,
      remoteRouteActive, and_eq_negated, not_eq_negated_iff, or_assoc]
  · dsimp only [remoteVideoBinding, remoteVideoOutcome, remoteRecordingBreach,
      remoteRouteActive]
    rw [and_not_undetermined_iff]

/-! ## 第101条：聋哑与语言翻译协助 -/

@[legal_source] def art101p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 101 "1"
  quotation := "询问聋哑的违反治安管理行为人、被侵害人或者其他证人，应当有通晓手语等交流方式的人提供帮助，并在笔录上注明。"

@[legal_source] def art101p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 101 "2"
  quotation := "询问不通晓当地通用的语言文字的违反治安管理行为人、被侵害人或者其他证人，应当配备翻译人员，并在笔录上注明。"

@[legal_model] structure SignLanguageFacts where
  deafOrMute : FactStatus
  communicationAssistant : FactStatus
  notesMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def signLanguageAssistanceBreach (f : SignLanguageFacts) : FactStatus :=
  f.deafOrMute.and (f.communicationAssistant.and f.notesMade).not

@[legal_model] def signLanguageBinding : LegalModel (SignLanguageFacts → FactStatus) :=
  ⟨{ source := art101p1, methods := [.literal]
     conclusion := "询问聋哑对象须有通晓手语等交流方式的人提供帮助，并在笔录上注明。"
     scopeNote := "“等交流方式”为开放类别，communicationAssistant 由外部核定其是否通晓适当交流方式；不限于手语翻译。" },
   signLanguageAssistanceBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem sign_language_breach_iff (f : SignLanguageFacts) :
    signLanguageBinding.expected f = .established ↔
      f.deafOrMute = .established ∧
        (f.communicationAssistant = .negated ∨ f.notesMade = .negated) := by
  change signLanguageAssistanceBreach f = .established ↔ _
  simp [signLanguageAssistanceBreach, FactStatus.and_eq_established_iff, not_established,
    and_eq_negated]

/-- 聋哑对象交流协助与笔录注明义务的完整三态刻画。 -/
theorem sign_language_three_state (f : SignLanguageFacts) :
    (signLanguageBinding.expected f = .established ↔
      f.deafOrMute = .established ∧
        (f.communicationAssistant = .negated ∨ f.notesMade = .negated)) ∧
    (signLanguageBinding.expected f = .negated ↔
      f.deafOrMute = .negated ∨
        (f.communicationAssistant = .established ∧ f.notesMade = .established)) ∧
    (signLanguageBinding.expected f = .undetermined ↔
      f.deafOrMute ≠ .negated ∧
        ¬ (f.communicationAssistant = .established ∧ f.notesMade = .established) ∧
        (f.deafOrMute = .undetermined ∨
          (f.communicationAssistant ≠ .negated ∧ f.notesMade ≠ .negated ∧
            (f.communicationAssistant = .undetermined ∨
              f.notesMade = .undetermined)))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [signLanguageBinding, signLanguageAssistanceBreach,
      FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated]
  · simp [signLanguageBinding, signLanguageAssistanceBreach, and_eq_negated,
      not_eq_negated_iff, FactStatus.and_eq_established_iff]
  · dsimp only [signLanguageBinding, signLanguageAssistanceBreach]
    rw [and_not2_undetermined_iff]

@[legal_model] structure TranslationFacts where
  doesNotUnderstandLocalLanguage : FactStatus
  interpreterProvided : FactStatus
  notesMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def translationBreach (f : TranslationFacts) : FactStatus :=
  f.doesNotUnderstandLocalLanguage.and (f.interpreterProvided.and f.notesMade).not

@[legal_model] def translationBinding : LegalModel (TranslationFacts → FactStatus) :=
  ⟨{ source := art101p2, methods := [.literal]
     conclusion := "询问不通晓当地通用语言文字的对象，应配备翻译人员并在笔录注明。"
     scopeNote := "“当地通用的语言文字”由外部核定；不判断翻译资质标准或具体语种。" },
   translationBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem translation_breach_iff (f : TranslationFacts) :
    translationBinding.expected f = .established ↔
      f.doesNotUnderstandLocalLanguage = .established ∧
        (f.interpreterProvided = .negated ∨ f.notesMade = .negated) := by
  change translationBreach f = .established ↔ _
  simp [translationBreach, FactStatus.and_eq_established_iff, not_established, and_eq_negated]

/-- 翻译人员配备与笔录注明义务的完整三态刻画。 -/
theorem translation_three_state (f : TranslationFacts) :
    (translationBinding.expected f = .established ↔
      f.doesNotUnderstandLocalLanguage = .established ∧
        (f.interpreterProvided = .negated ∨ f.notesMade = .negated)) ∧
    (translationBinding.expected f = .negated ↔
      f.doesNotUnderstandLocalLanguage = .negated ∨
        (f.interpreterProvided = .established ∧ f.notesMade = .established)) ∧
    (translationBinding.expected f = .undetermined ↔
      f.doesNotUnderstandLocalLanguage ≠ .negated ∧
        ¬ (f.interpreterProvided = .established ∧ f.notesMade = .established) ∧
        (f.doesNotUnderstandLocalLanguage = .undetermined ∨
          (f.interpreterProvided ≠ .negated ∧ f.notesMade ≠ .negated ∧
            (f.interpreterProvided = .undetermined ∨ f.notesMade = .undetermined)))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [translationBinding, translationBreach,
      FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated]
  · simp [translationBinding, translationBreach, and_eq_negated,
      not_eq_negated_iff, FactStatus.and_eq_established_iff]
  · dsimp only [translationBinding, translationBreach]
    rw [and_not2_undetermined_iff]

/-! ## 第108条：调查取证人数、一人例外与同步录音录像 -/

@[legal_source] def art108p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 108 "1"
  quotation := "公安机关进行询问、辨认、勘验，实施行政强制措施等调查取证工作时，人民警察不得少于二人。"

@[legal_source] def art108p2 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 108 "2"
  quotation := "公安机关在规范设置、严格管理的执法办案场所进行询问、扣押、辨认的，或者进行调解的，可以由一名人民警察进行。"

@[legal_source] def art108p3 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 108 "3"
  quotation := "依照前款规定由一名人民警察进行询问、扣押、辨认、调解的，应当全程同步录音录像。未按规定全程同步录音录像或者录音录像资料损毁、丢失的，相关证据不能作为处罚的根据。"

@[legal_model, legal_non_action] inductive PoliceTask where
  | inquiry
  | identification
  | inspection
  | administrativeCoercion
  | otherEvidenceWork
  | seizure
  | mediation
  deriving DecidableEq, Repr

@[legal_model] def policeTasksP1 : LegalModel (List PoliceTask) :=
  ⟨{ source := art108p1, methods := [.literal]
     conclusion := "第1款列明询问、辨认、勘验、实施行政强制措施等调查取证工作，人民警察不得少于二人。"
     scopeNote := "“等调查取证工作”为开放兜底，otherEvidenceWork 表示经外部核定属于该等调查取证的工作；不借此推定具体任务清单封闭。" },
   [.inquiry, .identification, .inspection, .administrativeCoercion, .otherEvidenceWork]⟩

@[legal_model] def policeTasksP1Mapping : LegalModel.EnumerationMapping policeTasksP1 where
  entries := [("询问", [.inquiry]), ("辨认", [.identification]), ("勘验", [.inspection]),
    ("实施行政强制措施", [.administrativeCoercion]),
    ("等调查取证工作", [.otherEvidenceWork])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def policeTasksP2 : LegalModel (List PoliceTask) :=
  ⟨{ source := art108p2, methods := [.literal]
     conclusion := "第2款在规范设置、严格管理的执法办案场所进行询问、扣押、辨认，或者进行调解时，可由一名人民警察进行。"
     scopeNote := "一人例外仅限本款明列情形及场所条件，不扩及勘验、实施行政强制措施或其他调查取证。" },
   [.inquiry, .seizure, .identification, .mediation]⟩

@[legal_model] def policeTasksP2Mapping : LegalModel.EnumerationMapping policeTasksP2 where
  entries := [("询问", [.inquiry]), ("扣押", [.seizure]), ("辨认", [.identification]),
    ("调解", [.mediation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure PoliceNumberFacts where
  task : PoliceTask
  policeCount : Nat
  standardStrictPremises : FactStatus
  continuousSyncRecording : FactStatus
  recordingDestroyedOrLost : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure PoliceNumberOutcome where
  twoPoliceRequired : FactStatus
  twoPoliceBreach : FactStatus
  onePoliceRouteActive : FactStatus
  onePoliceRecordingBreach : FactStatus
  evidenceInadmissible : FactStatus
  deriving DecidableEq, Repr

/-- 第108条第1款“实施行政强制措施”涵盖扣押财物：《行政强制法》第9条第3项将扣押
财物列为行政强制措施，第18条第2项要求由两名以上行政执法人员实施，故扣押继承第108条
第1款两人要求，同时仍可适用第2款一人例外。 -/
@[legal_auxiliary "第108条第1款任务是否属于已绑定明列范围，或属于扣押这一行政强制措施，供人数规则计算"]
private def requiresTwo (t : PoliceTask) : Bool :=
  policeTasksP1.expected.contains t ||
    match t with
    | .seizure => true
    | _ => false

@[legal_auxiliary "第108条第2款一人例外任务是否属于已绑定明列范围，供例外计算"]
private def allowsOne (t : PoliceTask) : Bool :=
  policeTasksP2.expected.contains t

@[legal_auxiliary "由已核定的任务成员事实推出应适用两人要求，避免手写第二份任务清单"]
private theorem requiresTwo_of_mem (t : PoliceTask)
    (h : t ∈ policeTasksP1.expected) : requiresTwo t = true := by
  cases t <;> simp [requiresTwo, policeTasksP1] at h ⊢

@[legal_auxiliary "扣押财物属于行政强制措施，继承第108条第1款两人要求"]
private theorem requiresTwo_seizure : requiresTwo .seizure = true := by
  decide

@[legal_auxiliary "由已核定的例外任务事实推出一人例外可用"]
private theorem allowsOne_of_mem (t : PoliceTask)
    (h : t ∈ policeTasksP2.expected) : allowsOne t = true := by
  cases t <;> simp [allowsOne, policeTasksP2] at h ⊢

@[legal_auxiliary "由已核定的不在例外任务事实推出一人例外不可用"]
private theorem not_allowsOne_of_not_mem (t : PoliceTask)
    (h : t ∉ policeTasksP2.expected) : allowsOne t = false := by
  cases t <;> simp [allowsOne, policeTasksP2] at h ⊢

@[legal_model] def twoPoliceRequired (f : PoliceNumberFacts) : FactStatus :=
  FactStatus.ofBool (requiresTwo f.task)

/-- 第108条第2款一人例外：询问、扣押、辨认须在规范设置、严格管理的执法办案场所进行；
「或者进行调解的」为该款独立并列情形，调解不以该场所条件为前提。 -/
@[legal_model] def onePoliceRouteActive (f : PoliceNumberFacts) : FactStatus :=
  if allowsOne f.task then
    if f.policeCount = 1 then
      if f.task = .mediation then .established else f.standardStrictPremises
    else .negated
  else .negated

@[legal_model] def twoPoliceBreach (f : PoliceNumberFacts) : FactStatus :=
  let shortfall :=
    if requiresTwo f.task then
      FactStatus.ofBool (decide (f.policeCount < 2))
    else .negated
  shortfall.and (onePoliceRouteActive f).not

@[legal_model] def onePoliceRecordingBreach (f : PoliceNumberFacts) : FactStatus :=
  (onePoliceRouteActive f).and f.continuousSyncRecording.not

/-- 第108条第3款后句：一人执法路径未按规定全程同步录音录像，或者录音录像资料
损毁、丢失的，相关证据不能作为处罚的根据。 -/
@[legal_model] def evidenceInadmissible (f : PoliceNumberFacts) : FactStatus :=
  (onePoliceRouteActive f).and
    (f.continuousSyncRecording.not.or f.recordingDestroyedOrLost)

@[legal_model] def policeNumberOutcome (f : PoliceNumberFacts) : PoliceNumberOutcome :=
  { twoPoliceRequired := twoPoliceRequired f
    twoPoliceBreach := twoPoliceBreach f
    onePoliceRouteActive := onePoliceRouteActive f
    onePoliceRecordingBreach := onePoliceRecordingBreach f
    evidenceInadmissible := evidenceInadmissible f }

@[legal_model] def policeNumberBinding : LegalModel (PoliceNumberFacts → PoliceNumberOutcome) :=
  ⟨{ source := art108p1, methods := [.literal, .systematic]
     supporting := [⟨art108p2, .relatedProvision,
       "一人例外限于第2款所列任务：询问、扣押、辨认须在规范设置、严格管理的执法办案场所进行；调解为该款独立并列情形，不受该场所条件限制。"⟩,
       ⟨art108p3, .relatedProvision,
         "依前款由一名人民警察进行询问、扣押、辨认、调解时须全程同步录音录像；未按规定录音录像或者资料损毁、丢失的，相关证据不能作为处罚根据。"⟩]
     conclusion := "调查取证原则不少于二人；第2款明列情形且场所合规时可由一名警察进行，使用一人例外须全程同步录音录像；一人路径未按规定全程同步录音录像或录音录像资料损毁、丢失的，相关证据不能作为处罚根据。"
     scopeNote := "只判断人数、例外适用、录音录像及第3款后句的证据后果，不判断询问、辨认、调解本身的实体条件；policeCount=0 不因一人例外而合法。"
     externalFacts := ["任务类别、实际民警人数、场所是否规范设置并严格管理、是否全程同步录音录像以及录音录像资料是否损毁或丢失。"] },
   policeNumberOutcome⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem police_tasks_p1_iff (t : PoliceTask) :
    policeTasksP1.expected.contains t = true ↔
      t = .inquiry ∨ t = .identification ∨ t = .inspection ∨
        t = .administrativeCoercion ∨ t = .otherEvidenceWork := by
  cases t <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem police_tasks_p2_iff (t : PoliceTask) :
    policeTasksP2.expected.contains t = true ↔
      t = .inquiry ∨ t = .seizure ∨ t = .identification ∨ t = .mediation := by
  cases t <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem two_police_required_iff (f : PoliceNumberFacts) :
    (policeNumberBinding.expected f).twoPoliceRequired = .established ↔
      f.task ∈ policeTasksP1.expected ∨ f.task = .seizure := by
  change FactStatus.ofBool (requiresTwo f.task) = .established ↔ _
  rw [ofBool_established]
  cases f.task <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。扣押财物继承第108条第1款两人要求，并在
规范设置、严格管理的执法办案场所适用第2款一人例外；场所条件不符时一人扣押不成立一人路径，
构成两人要求违反；同一事实下实施行政强制措施（不含一人例外的任务类型）一人进行亦构成违反。 -/
theorem seizure_two_police_and_one_person_exception :
    let seizure : PoliceNumberFacts :=
      { task := .seizure, policeCount := 1, standardStrictPremises := .established,
        continuousSyncRecording := .negated, recordingDestroyedOrLost := .negated }
    let seizureOutside : PoliceNumberFacts :=
      { seizure with standardStrictPremises := .negated }
    let coercion : PoliceNumberFacts := { seizure with task := .administrativeCoercion }
    (policeNumberBinding.expected seizure).twoPoliceRequired = .established ∧
    (policeNumberBinding.expected seizure).onePoliceRouteActive = .established ∧
    (policeNumberBinding.expected seizure).twoPoliceBreach = .negated ∧
    (policeNumberBinding.expected seizureOutside).onePoliceRouteActive = .negated ∧
    (policeNumberBinding.expected seizureOutside).twoPoliceBreach = .established ∧
    (policeNumberBinding.expected coercion).twoPoliceBreach = .established := by decide

/-- 防误报；不作为缺陷入库；待法学复核。第108条第2款「或者进行调解的」不受
规范设置、严格管理的执法办案场所条件限制：一名人民警察在非办案场所进行调解时
仍属一人路径；未全程同步录音录像或录音录像资料损毁、丢失的，触发第108条第3款
录音录像违反与证据排除后果。 -/
theorem one_police_mediation_outside_premises :
    let mediation : PoliceNumberFacts :=
      { task := .mediation, policeCount := 1, standardStrictPremises := .negated,
        continuousSyncRecording := .negated, recordingDestroyedOrLost := .negated }
    let lost : PoliceNumberFacts :=
      { task := .mediation, policeCount := 1, standardStrictPremises := .negated,
        continuousSyncRecording := .established, recordingDestroyedOrLost := .established }
    onePoliceRouteActive mediation = .established ∧
    onePoliceRecordingBreach mediation = .established ∧
    evidenceInadmissible mediation = .established ∧
    evidenceInadmissible lost = .established := by
  dsimp only
  decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem one_police_route_active_iff (f : PoliceNumberFacts) :
    (policeNumberBinding.expected f).onePoliceRouteActive = .established ↔
      allowsOne f.task = true ∧ f.policeCount = 1 ∧
        (f.task = .mediation ∨ f.standardStrictPremises = .established) := by
  change onePoliceRouteActive f = .established ↔ _
  unfold onePoliceRouteActive
  by_cases hall : allowsOne f.task = true
  · by_cases hc : f.policeCount = 1
    · by_cases hm : f.task = .mediation
      · simp [hc, hm]
      · simp [hall, hc, hm]
    · simp [hall, hc]
  · simp [hall]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem two_officers_sufficient (f : PoliceNumberFacts) (h : 2 ≤ f.policeCount) :
    (policeNumberBinding.expected f).twoPoliceBreach = .negated := by
  change twoPoliceBreach f = .negated
  unfold twoPoliceBreach
  have hshort : (if requiresTwo f.task then
      FactStatus.ofBool (decide (f.policeCount < 2)) else .negated) = .negated := by
    by_cases hr : requiresTwo f.task = true
    · simp [hr, FactStatus.ofBool, show ¬ f.policeCount < 2 by omega]
    · have hf : requiresTwo f.task = false := by
        cases h : requiresTwo f.task
        · rfl
        · simp [h] at hr
      simp [hf]
  rw [hshort]
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem one_officer_outside_exception_breach (f : PoliceNumberFacts)
    (hP1 : f.task ∈ policeTasksP1.expected)
    (hnotP2 : f.task ∉ policeTasksP2.expected) (hcount : f.policeCount = 1) :
    (policeNumberBinding.expected f).twoPoliceBreach = .established := by
  change twoPoliceBreach f = .established
  have h2 : requiresTwo f.task = true := requiresTwo_of_mem f.task hP1
  have h1 : allowsOne f.task = false := not_allowsOne_of_not_mem f.task hnotP2
  simp [twoPoliceBreach, onePoliceRouteActive, h2, h1, hcount,
    FactStatus.ofBool, FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem one_officer_in_premises_rule (f : PoliceNumberFacts)
    (hP1 : f.task ∈ policeTasksP1.expected)
    (hP2 : f.task ∈ policeTasksP2.expected) (hcount : f.policeCount = 1) :
    (policeNumberBinding.expected f).twoPoliceBreach = f.standardStrictPremises.not ∧
    (policeNumberBinding.expected f).onePoliceRecordingBreach =
      f.standardStrictPremises.and f.continuousSyncRecording.not := by
  have h2 : requiresTwo f.task = true := requiresTwo_of_mem f.task hP1
  have h1 : allowsOne f.task = true := allowsOne_of_mem f.task hP2
  have hne : f.task ≠ .mediation := by
    intro h
    rw [h] at hP1
    exact absurd hP1 (by decide)
  constructor
  · change twoPoliceBreach f = f.standardStrictPremises.not
    simp [twoPoliceBreach, onePoliceRouteActive, h2, h1, hcount, hne, FactStatus.ofBool]
    exact FactStatus.established_and _
  · change onePoliceRecordingBreach f = _
    simp [onePoliceRecordingBreach, onePoliceRouteActive, h1, hcount, hne, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem one_police_recording_breach_iff (f : PoliceNumberFacts) :
    (policeNumberBinding.expected f).onePoliceRecordingBreach = .established ↔
      onePoliceRouteActive f = .established ∧
        f.continuousSyncRecording = .negated := by
  change (onePoliceRouteActive f).and f.continuousSyncRecording.not = .established ↔ _
  simp [FactStatus.and_eq_established_iff, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。一人执法路径未按规定全程同步录音录像，
或者录音录像资料损毁、丢失时，相关证据不能作为处罚的根据。 -/
theorem police_evidence_inadmissible_iff (f : PoliceNumberFacts) :
    (policeNumberBinding.expected f).evidenceInadmissible = .established ↔
      onePoliceRouteActive f = .established ∧
        (f.continuousSyncRecording = .negated ∨
          f.recordingDestroyedOrLost = .established) := by
  change (onePoliceRouteActive f).and
      (f.continuousSyncRecording.not.or f.recordingDestroyedOrLost) = .established ↔ _
  simp [FactStatus.and_eq_established_iff, or_established, not_established]

/-- 防误报；不作为缺陷入库；待法学复核。核验录音录像资料损毁、丢失与录音未完成
两条证据排除分支以及不属于一人执法路径时不触发。 -/
theorem police_evidence_examples :
    let base : PoliceNumberFacts :=
      { task := .inquiry, policeCount := 1, standardStrictPremises := .established,
        continuousSyncRecording := .negated, recordingDestroyedOrLost := .negated }
    evidenceInadmissible base = .established ∧
    evidenceInadmissible ({ base with continuousSyncRecording := .established, recordingDestroyedOrLost := .established } : PoliceNumberFacts) = .established ∧
    evidenceInadmissible ({ base with task := .inspection } : PoliceNumberFacts) = .negated ∧
    evidenceInadmissible ({ base with continuousSyncRecording := .undetermined, recordingDestroyedOrLost := .negated } : PoliceNumberFacts) = .undetermined := by
  decide

/-! ## 第109条：治安管理处罚决定机关与派出所权限 -/

@[legal_source] def art109p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 109 "1"
  quotation := "治安管理处罚由县级以上地方人民政府公安机关决定；其中警告、一千元以下的罚款，可以由公安派出所决定。"

@[legal_model, legal_non_action] inductive PenaltyDecisionBody where
  | countyOrHigherPublicSecurity
  | localPoliceStation
  deriving DecidableEq, Repr

@[legal_model] def penaltyDecisionBodies : LegalModel (List PenaltyDecisionBody) :=
  ⟨{ source := art109p1, methods := [.literal]
     conclusion := "治安管理处罚原则上由县级以上地方人民政府公安机关决定；“其中警告、一千元以下罚款”可由公安派出所决定。"
     scopeNote := "仅核条文列明两类决定主体，不推定具体地域公安机关的职权配置或派出所实际授权。" },
   [.countyOrHigherPublicSecurity, .localPoliceStation]⟩

@[legal_model] def penaltyDecisionBodiesMapping :
    LegalModel.EnumerationMapping penaltyDecisionBodies where
  entries := [("县级以上地方人民政府公安机关", [.countyOrHigherPublicSecurity]),
    ("公安派出所", [.localPoliceStation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive PenaltyKind where
  | warning
  | fine
  | other
  deriving DecidableEq, Repr

@[legal_model] def penaltyKinds : LegalModel (List PenaltyKind) :=
  ⟨{ source := art109p1, methods := [.literal]
     conclusion := "派出所可决定的处罚类型限于警告与一千元以下罚款；其他治安管理处罚不属于该款授权清单。"
     scopeNote := "other 表示警告与罚款以外的治安管理处罚类别，包括行政拘留及超过一千元的罚款等；不表示该类别当然由派出所决定。" },
   [.warning, .fine, .other]⟩

@[legal_model] def penaltyKindsMapping : LegalModel.EnumerationMapping penaltyKinds where
  entries := [("警告", [.warning]), ("一千元以下的罚款", [.fine]),
    ("治安管理处罚", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- fineFen 以分为精确整数单位；“一千元以下”对应上限 100000 分（即 1000 元），
端点含本数。警告不依赖 fineFen。 -/
@[legal_model] structure DecisionAuthorityFacts where
  organ : PenaltyDecisionBody
  kind : PenaltyKind
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def mayDecidePenalty (f : DecisionAuthorityFacts) : FactStatus :=
  match f.organ with
  | .countyOrHigherPublicSecurity => .established
  | .localPoliceStation =>
    match f.kind with
    | .warning => .established
    | .fine => FactStatus.ofBool (decide (f.fineFen ≤ 100000))
    | .other => .negated

@[legal_model] def decisionAuthorityBinding : LegalModel (DecisionAuthorityFacts → FactStatus) :=
  ⟨{ source := art109p1, methods := [.literal]
     conclusion := "县级以上地方人民政府公安机关可决定治安管理处罚；公安派出所可决定警告及一千元以下罚款，一千元端点含本数。"
     scopeNote := "只核决定主体的处罚权限，不判断具体案件处罚是否已经作出、是否需负责人批准或是否受其他程序制约。"
     assumptions := ["罚款金额以分为非负整数。"],
     externalFacts := ["决定主体类别、处罚种类及罚款金额。"] },
   mayDecidePenalty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_authority_iff (f : DecisionAuthorityFacts) :
    decisionAuthorityBinding.expected f = .established ↔
      f.organ = .countyOrHigherPublicSecurity ∨
        (f.organ = .localPoliceStation ∧
          (f.kind = .warning ∨ (f.kind = .fine ∧ f.fineFen ≤ 100000))) := by
  rcases f with ⟨organ, kind, fineFen⟩
  change mayDecidePenalty ⟨organ, kind, fineFen⟩ = .established ↔ _
  cases organ <;> cases kind
  · simp [mayDecidePenalty]
  · simp [mayDecidePenalty]
  · simp [mayDecidePenalty]
  · simp [mayDecidePenalty]
  · by_cases h : fineFen ≤ 100000 <;> simp [mayDecidePenalty, FactStatus.ofBool, h]
  · simp [mayDecidePenalty]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_authority_fine_boundaries :
    let warning : DecisionAuthorityFacts := ⟨.localPoliceStation, .warning, 0⟩
    let zero : DecisionAuthorityFacts := ⟨.localPoliceStation, .fine, 0⟩
    let cap : DecisionAuthorityFacts := ⟨.localPoliceStation, .fine, 100000⟩
    let over : DecisionAuthorityFacts := ⟨.localPoliceStation, .fine, 100001⟩
    let detention : DecisionAuthorityFacts := ⟨.localPoliceStation, .other, 0⟩
    mayDecidePenalty warning = .established ∧
    mayDecidePenalty zero = .established ∧
    mayDecidePenalty cap = .established ∧
    mayDecidePenalty over = .negated ∧
    mayDecidePenalty detention = .negated := by
  decide

/-- 处罚决定主体权限的完整三态刻画；本模型仅取肯定与否定两态，不存在待定分支。 -/
theorem decision_authority_three_state (f : DecisionAuthorityFacts) :
    (decisionAuthorityBinding.expected f = .established ↔
      f.organ = .countyOrHigherPublicSecurity ∨
        (f.organ = .localPoliceStation ∧
          (f.kind = .warning ∨ (f.kind = .fine ∧ f.fineFen ≤ 100000)))) ∧
    (decisionAuthorityBinding.expected f = .negated ↔
      f.organ = .localPoliceStation ∧
        (f.kind = .other ∨ (f.kind = .fine ∧ 100000 < f.fineFen))) ∧
    (decisionAuthorityBinding.expected f = .undetermined ↔ False) := by
  rcases f with ⟨organ, kind, fineFen⟩
  cases organ
  · simp [decisionAuthorityBinding, mayDecidePenalty]
  · cases kind
    · simp [decisionAuthorityBinding, mayDecidePenalty]
    · by_cases h : fineFen ≤ 100000
      · simp [decisionAuthorityBinding, mayDecidePenalty, FactStatus.ofBool, h]
      · have hlt : 100000 < fineFen := by omega
        simp [decisionAuthorityBinding, mayDecidePenalty, FactStatus.ofBool, h, hlt]
    · simp [decisionAuthorityBinding, mayDecidePenalty]

/-! ## 第110条：行政拘留前限制人身自由时间的折抵 -/

@[legal_source] def art110p1 : LawSource.SourceText where
  provision := .fromFamily publicSecurityEditionFamily .revised2025 110 "1"
  quotation := "对决定给予行政拘留处罚的人，在处罚前已经采取强制措施限制人身自由的时间，应当折抵。限制人身自由一日，折抵行政拘留一日。"

@[legal_model] structure DetentionCreditFacts where
  detentionDecided : FactStatus
  priorRestrictionOfLiberty : FactStatus
  deductionMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def deductionRequired (f : DetentionCreditFacts) : FactStatus :=
  f.detentionDecided.and f.priorRestrictionOfLiberty

@[legal_model] def deductionBreach (f : DetentionCreditFacts) : FactStatus :=
  (deductionRequired f).and f.deductionMade.not

@[legal_model] def detentionCreditBinding :
    LegalModel (DetentionCreditFacts → FactStatus × FactStatus) :=
  ⟨{ source := art110p1, methods := [.literal]
     conclusion := "决定行政拘留且处罚前已采取强制措施限制人身自由时，应当折抵；未折抵构成本款义务违反。后句一日折抵一日的比例由 detentionCreditRatioBinding 单独核对。"
     scopeNote := "本模型只判断折抵义务是否触发及是否履行；后句“限制人身自由一日，折抵行政拘留一日”的具体折算由另一绑定模型核对，不推断起止时点或不足一日规则。"
     externalFacts := ["是否决定行政拘留、处罚前是否采取限制人身自由的强制措施及是否实际折抵。"] },
   fun f => (deductionRequired f, deductionBreach f)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deduction_required_iff (f : DetentionCreditFacts) :
    (detentionCreditBinding.expected f).1 = .established ↔
      f.detentionDecided = .established ∧ f.priorRestrictionOfLiberty = .established := by
  change deductionRequired f = .established ↔ _
  simp [deductionRequired, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deduction_breach_iff (f : DetentionCreditFacts) :
    (detentionCreditBinding.expected f).2 = .established ↔
      f.detentionDecided = .established ∧ f.priorRestrictionOfLiberty = .established ∧
        f.deductionMade = .negated := by
  change deductionBreach f = .established ↔ _
  simp [deductionBreach, deductionRequired, FactStatus.and_eq_established_iff, not_established, and_assoc]

/-- 折抵义务触发与违反两个分量的完整三态刻画。 -/
theorem detention_credit_three_state (f : DetentionCreditFacts) :
    ((detentionCreditBinding.expected f).1 = .established ↔
      f.detentionDecided = .established ∧
        f.priorRestrictionOfLiberty = .established) ∧
    ((detentionCreditBinding.expected f).1 = .negated ↔
      f.detentionDecided = .negated ∨
        f.priorRestrictionOfLiberty = .negated) ∧
    ((detentionCreditBinding.expected f).1 = .undetermined ↔
      f.detentionDecided ≠ .negated ∧ f.priorRestrictionOfLiberty ≠ .negated ∧
        (f.detentionDecided = .undetermined ∨
          f.priorRestrictionOfLiberty = .undetermined)) ∧
    ((detentionCreditBinding.expected f).2 = .established ↔
      f.detentionDecided = .established ∧
        f.priorRestrictionOfLiberty = .established ∧
        f.deductionMade = .negated) ∧
    ((detentionCreditBinding.expected f).2 = .negated ↔
      f.detentionDecided = .negated ∨
        f.priorRestrictionOfLiberty = .negated ∨
        f.deductionMade = .established) ∧
    ((detentionCreditBinding.expected f).2 = .undetermined ↔
      f.detentionDecided ≠ .negated ∧
        f.priorRestrictionOfLiberty ≠ .negated ∧
        f.deductionMade ≠ .established ∧
        (f.detentionDecided = .undetermined ∨
          f.priorRestrictionOfLiberty = .undetermined ∨
          f.deductionMade = .undetermined)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [detentionCreditBinding, deductionRequired,
      FactStatus.and_eq_established_iff]
  · simp [detentionCreditBinding, deductionRequired, and_eq_negated]
  · dsimp only [detentionCreditBinding, deductionRequired]
    rw [and_eq_undetermined_iff]
  · simp [detentionCreditBinding, deductionBreach, deductionRequired,
      FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]
  · simp [detentionCreditBinding, deductionBreach, deductionRequired,
      and_eq_negated, not_eq_negated_iff, or_assoc]
  · dsimp only [detentionCreditBinding, deductionBreach, deductionRequired]
    rw [and_not_undetermined_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deduction_examples :
    deductionRequired ⟨.established, .established, .negated⟩ = .established ∧
    deductionBreach ⟨.established, .established, .negated⟩ = .established ∧
    deductionBreach ⟨.established, .negated, .negated⟩ = .negated ∧
    deductionBreach ⟨.established, .established, .undetermined⟩ = .undetermined := by decide

/-- 第110条后句折抵比例的事实输入：处罚前实际限制人身自由日数与行政拘留决定日数。 -/
@[legal_model] structure DetentionCreditRatioFacts where
  priorRestrictionDays : Nat
  detentionDays : Nat
  deriving DecidableEq, Repr

/-- 限制人身自由一日折抵行政拘留一日：剩余行政拘留日数按相同整数日逐日扣减，
不足扣减时为零。 -/
@[legal_model] def remainingDetentionDays (f : DetentionCreditRatioFacts) : Nat :=
  f.detentionDays - f.priorRestrictionDays

@[legal_model] def detentionCreditRatioBinding :
    LegalModel (DetentionCreditRatioFacts → Nat) :=
  ⟨{ source := art110p1, methods := [.literal, .systematic]
     conclusion := "限制人身自由一日折抵行政拘留一日，按相同整数日一比一扣减；已折抵后的剩余行政拘留日数为决定日数减去限制人身自由日数。"
     scopeNote := "仅按完整自然日以整数一比一计算；不判断处罚前限制人身自由起止时点、不足一日是否折算、折抵审批或其他强制措施类型争议。"
     assumptions := ["以完整自然日为精确整数单位；限制人身自由日数超过行政拘留日数时剩余日数为零。"]
     externalFacts := ["处罚前实际限制人身自由的完整日数及行政拘留决定日数。"] },
   remainingDetentionDays⟩

/-- 防误报；不作为缺陷入库；待法学复核。一日限制人身自由恰折抵一日行政拘留；
在限制日数不超过决定日数时，剩余日数加已折抵日数等于决定日数。 -/
theorem credit_ratio_spec (f : DetentionCreditRatioFacts)
    (h : f.priorRestrictionDays ≤ f.detentionDays) :
    detentionCreditRatioBinding.expected f =
        f.detentionDays - f.priorRestrictionDays ∧
      detentionCreditRatioBinding.expected f + f.priorRestrictionDays =
        f.detentionDays := by
  constructor <;> simp [detentionCreditRatioBinding, remainingDetentionDays] <;> omega

/-- 防误报；不作为缺陷入库；待法学复核。核验一日折一日、零日不折抵、限制超出
决定日数及部分折抵的端点。 -/
theorem credit_ratio_examples :
    let oneToTen : DetentionCreditRatioFacts := ⟨1, 10⟩
    let oneToOne : DetentionCreditRatioFacts := ⟨1, 1⟩
    let over : DetentionCreditRatioFacts := ⟨10, 1⟩
    let zero : DetentionCreditRatioFacts := ⟨0, 10⟩
    remainingDetentionDays oneToTen = 9 ∧
    remainingDetentionDays oneToOne = 0 ∧
    remainingDetentionDays over = 0 ∧
    remainingDetentionDays zero = 10 := by
  decide

/-- 折抵域的完整全称刻画：不限于限制日数不超过拘留日数；超额折抵一律归零，
且剩余日数为零当且仅当限制日数不少于拘留日数。 -/
theorem credit_ratio_domain_spec (f : DetentionCreditRatioFacts) :
    detentionCreditRatioBinding.expected f =
        f.detentionDays - f.priorRestrictionDays ∧
    (f.priorRestrictionDays ≤ f.detentionDays →
      detentionCreditRatioBinding.expected f + f.priorRestrictionDays =
        f.detentionDays) ∧
    (f.detentionDays < f.priorRestrictionDays →
      detentionCreditRatioBinding.expected f = 0) ∧
    (detentionCreditRatioBinding.expected f = 0 ↔
      f.detentionDays ≤ f.priorRestrictionDays) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [detentionCreditRatioBinding, remainingDetentionDays]
  · intro h
    simp [detentionCreditRatioBinding, remainingDetentionDays]
    omega
  · intro h
    simp [detentionCreditRatioBinding, remainingDetentionDays]
    omega
  · simp [detentionCreditRatioBinding, remainingDetentionDays, Nat.sub_eq_zero_iff_le]

/-- 超额折抵边界：限制人身自由十一日、决定拘留二日时剩余为零，不得记为一日。 -/
theorem credit_ratio_over_deduction_boundary :
    remainingDetentionDays ⟨11, 2⟩ = 0 ∧
    detentionCreditRatioBinding.expected ⟨11, 2⟩ = 0 := by
  decide

end CnLaw.Semantics.PublicSecurity
