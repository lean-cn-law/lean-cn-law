import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政强制法》查封扣押当场交付与金融机构冻结、划拨责任

2011-06-30 通过，2012-01-01 施行，现行文本对应全国法骨架 `cn_04_057`
（`CnLawNational.S.Administrative.S057`，71 条）。官方公开文本可核对：
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html

本模块核验两组高信号线索：
1. `7f8dabcd0186` / `924d7395c5c3`：《行政强制法》第 18 条第（八）（九）项与第 24 条
   在当事人缺席时，第 18 条以见证人签名或盖章补足现场笔录程序，但第 24 条仍要求
   “制作并当场交付查封、扣押决定书和清单”，且清单一式二份由当事人和行政机关分别保存。
   模型分别刻画“字面个人交付读法”与“见证人/另行送达解释候选”，只证明模型层面的
   衔接缺口与分歧见证，不把未决线索定性为立法瑕疵。
2. `2735073bec5c`：《行政强制法》第 65 条第（二）项以“致使存款、汇款转移”为金融机构
   不冻结、不划拨的责任后果要件。若银行仅不划拨而未发生转移，字面条款不触发；
   第 68 条赔偿又以造成损失为前提。模型证明“不划拨 + 未转移 + 未造成损失”状态下
   字面责任落空，并把取消转移要件或独立列举不作为的规则标为修法/解释对照。

建模边界：
- 只处理已核定的行政强制措施种类与事实状态；不判断查封、扣押是否属于涉案范围、
  是否属于生活必需品，亦不处理《行政强制法》其他条款的管辖、期限与救济。
- `FactStatus` 保留未核定事实，不用单点算例代替全称定理，不虚构送达方式或转移事实。
- 法条原文逐字来自全国骨架 `cn_04_057` 固定文本；本模块不修改全局生成文件。
-/

namespace CnLaw.Semantics.SeizureAndFreeze

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.Organization
open CnLaw.Organization.FactStatus (established negated undetermined)

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem and_negated_right (a : FactStatus) : a.and negated = negated := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem negated_and (a : FactStatus) : negated.and a = negated := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem and_established_left (a : FactStatus) : established.and a = a := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem and_established_right (a : FactStatus) : a.and established = a := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem or_established_left (a : FactStatus) : established.or a = established := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem or_established_right (a : FactStatus) : a.or established = established := by
  cases a <;> rfl

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = negated ↔ a = negated ∨ b = negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = established ↔ a = established ∨ b = established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem all_eq_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = negated ↔ ∃ x ∈ xs, x = negated := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
      change a.and (FactStatus.all xs) = negated ↔ ∃ x ∈ a :: xs, x = negated
      rw [and_eq_negated_iff, ih]
      constructor
      · rintro (ha | ⟨x, hx, hxeq⟩)
        · exact ⟨a, by simp, ha⟩
        · exact ⟨x, by simp [hx], hxeq⟩
      · rintro ⟨x, hx, hxeq⟩
        simp only [List.mem_cons] at hx
        rcases hx with hxa | hx
        · exact Or.inl (hxa.symm.trans hxeq)
        · exact Or.inr ⟨x, hx, hxeq⟩

@[legal_auxiliary "三值 FactStatus 通用运算辅助引理，不含独立法律判断"]
private theorem all3_eq_undetermined_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = undetermined ↔
      a ≠ negated ∧ b ≠ negated ∧ c ≠ negated ∧
        ¬ (a = established ∧ b = established ∧ c = established) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 一、法源原文 -/

@[legal_source] def article18Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1"⟩
  quotation := "行政机关实施行政强制措施应当遵守下列规定：\n（一）实施前须向行政机关负责人报告并经批准；\n（二）由两名以上行政执法人员实施；\n（三）出示执法身份证件；\n（四）通知当事人到场；\n（五）当场告知当事人采取行政强制措施的理由、依据以及当事人依法享有的权利、救济途径；\n（六）听取当事人的陈述和申辩；\n（七）制作现场笔录；\n（八）现场笔录由当事人和行政执法人员签名或者盖章，当事人拒绝的，在笔录中予以注明；\n（九）当事人不到场的，邀请见证人到场，由见证人和行政执法人员在现场笔录上签名或者盖章；\n（十）法律、法规规定的其他程序。"

@[legal_source] def article24Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 24, "1"⟩
  quotation := "行政机关决定实施查封、扣押的，应当履行本法第十八条规定的程序，制作并当场交付查封、扣押决定书和清单。"

@[legal_source] def article24ListText : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 24, "3"⟩
  quotation := "查封、扣押清单一式二份，由当事人和行政机关分别保存。"

@[legal_source] def article30Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 30, "2"⟩
  quotation := "金融机构接到行政机关依法作出的冻结通知书后，应当立即予以冻结，不得拖延，不得在冻结前向当事人泄露信息。"

@[legal_source] def article47Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 47, "1"⟩
  quotation := "划拨存款、汇款应当由法律规定的行政机关决定，并书面通知金融机构。金融机构接到行政机关依法作出划拨存款、汇款的决定后，应当立即划拨。"

@[legal_source] def article65Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 65, "1"⟩
  quotation := "违反本法规定，金融机构有下列行为之一的，由金融业监督管理机构责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分：\n（一）在冻结前向当事人泄露信息的；\n（二）对应当立即冻结、划拨的存款、汇款不冻结或者不划拨，致使存款、汇款转移的；\n（三）将不应当冻结、划拨的存款、汇款予以冻结或者划拨的；\n（四）未及时解除冻结存款、汇款的。"

@[legal_source] def article68Text : SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 68, "1"⟩
  quotation := "违反本法规定，给公民、法人或者其他组织造成损失的，依法给予赔偿。"

/-! ## 二、第 18 条与第 24 条：当事人缺席时的现场程序与当场交付 -/

/-- 查封、扣押现场的事实输入。所有字段由外部核定，不用推断替代证据。
`deliveredOnSpotToParty` 与 `partyListCopyDelivered` 仅记录是否实际向当事人本人
当场交付决定书/清单，不自行补造见证人代收或留置送达的效力。 -/
@[legal_model] structure SeizureCase where
  notifiedParty : FactStatus
  partyPresent : FactStatus
  witnessPresent : FactStatus
  witnessSignedRecord : FactStatus
  partySigned : FactStatus
  partyRefusalRemarked : FactStatus
  officialsSignedRecord : FactStatus
  article18OtherSteps : FactStatus
  decisionAndListPrepared : FactStatus
  deliveredOnSpotToParty : FactStatus
  partyListCopyDelivered : FactStatus
  agencyListCopyRetained : FactStatus
  actualReceiptByPartyOrAgent : FactStatus
  laterServiceCompleted : FactStatus
  deriving DecidableEq, Repr

/-- 当事人签名路径是否满足：本人已签名，或拒绝签名并已在笔录中注明。 -/
def partySignaturePathSatisfied (c : SeizureCase) : FactStatus :=
  c.partySigned.or c.partyRefusalRemarked

/-- 第 18 条现场笔录程序：当事人到场时由其签名/盖章（拒绝的注明），
不到场时邀请见证人到场并由见证人与执法人员签名/盖章。未核定到场事实时保留待定。 -/
@[legal_model] def article18Record (c : SeizureCase) : FactStatus :=
  let signaturePath :=
    match c.partyPresent with
    | .established =>
        FactStatus.all [c.officialsSignedRecord, partySignaturePathSatisfied c]
    | .negated =>
        FactStatus.all [c.witnessPresent, c.witnessSignedRecord, c.officialsSignedRecord]
    | .undetermined => .undetermined
  FactStatus.all [c.notifiedParty, signaturePath, c.article18OtherSteps]

@[legal_model] def article18Model : LegalModel (SeizureCase → FactStatus) :=
  ⟨{ source := article18Text, methods := [.literal, .systematic]
     conclusion := "第 18 条规定通知、现场告知、笔录与签名程序；当事人不到场时改由见证人签名或盖章补足笔录程序。"
     scopeNote := "本模型只核第 18 条列举的到场与签名路径，不判断其他九项是否实质遵守。"
     assumptions := ["未核定是否到场时，不推定到场或不到场。"]
     externalFacts := ["通知、到场、见证人到场与签名/盖章、当事人拒绝签名及注明、执法人员签名、其他第 18 条程序事实。"] },
   article18Record⟩

/-- 第 24 条字面交付：决定实施查封、扣押的，须制作并当场交付决定书和清单；
清单一式二份由当事人与行政机关分别保存。按字面文义，交付对象是当事人本人。 -/
@[legal_model] def article24DeliveryLiteral (c : SeizureCase) : FactStatus :=
  FactStatus.all [c.decisionAndListPrepared, c.partyPresent, c.deliveredOnSpotToParty,
    c.partyListCopyDelivered, c.agencyListCopyRetained]

@[legal_model] def article24DeliveryModel : LegalModel (SeizureCase → FactStatus) :=
  ⟨{ source := article24Text, methods := [.literal, .systematic]
     supporting := [⟨article24ListText, .relatedProvision, "清单一式二份由当事人和行政机关分别保存，指向当事人本人交付。"⟩]
     conclusion := "第 24 条要求履行第 18 条程序，并制作决定书、清单当场交付当事人；清单一式二份分别保存。"
     scopeNote := "字面模型仅承认向当事人本人的当场交付；不把见证人代收、留置或另期送达自动补入现行规则。"
     assumptions := ["当事人不在场时，没有法定替代交付方式时不能成立向本人当场交付。"]
     externalFacts := ["决定书、清单制作、当场交付与各执一份的客观事实。"] },
   article24DeliveryLiteral⟩

/-- 第 24 条整体字面义务：第 18 条程序与第 24 条交付均须完成。 -/
@[legal_model] def article24SeizureLiteral (c : SeizureCase) : FactStatus :=
  (article18Record c).and (article24DeliveryLiteral c)

@[legal_model] def article24SeizureModel : LegalModel (SeizureCase → FactStatus) :=
  ⟨{ source := article24Text, methods := [.literal, .systematic]
     supporting := [⟨article18Text, .relatedProvision, "第 24 条明定应当履行第 18 条规定的程序。"⟩,
                    ⟨article24ListText, .relatedProvision, "清单一式二份分别保存。 "⟩]
     conclusion := "实施查封、扣押须同时完成第 18 条现场程序，并当场交付查封、扣押决定书和清单；清单一式二份由当事人和行政机关分别保存；缺一不成立。"
     scopeNote := "只判断程序完成状态，不判断查封、扣押实体要件或其他文书事项。"
     externalFacts := ["第 18 条程序及第 24 条决定书、清单制作与交付事实。"] },
   article24SeizureLiteral⟩

/-- 当事人拒绝签名并已在笔录中注明（仅此一事；是否另行已签名见 `partySigned`）。 -/
@[legal_model] def partyRefusalNoted (c : SeizureCase) : FactStatus := c.partyRefusalRemarked

@[legal_model] def partyRefusalModel : LegalModel (SeizureCase → FactStatus) :=
  ⟨{ source := article18Text, methods := [.literal]
     conclusion := "第 18 条第（八）项允许当事人拒绝签名时在笔录中注明；已注明与已签名分列两事实。"
     scopeNote := "只核第（八）项拒签已注明这一认定，不含已签名事实、拒绝动机或见证人程序。"
     externalFacts := ["当事人拒绝签名及已在笔录中注明的事实（与已签名事实分列）。"] },
   partyRefusalNoted⟩

/-- 防误报；不作为缺陷入库；待法学复核。
第 18 条第（八）项签名路径三态完整刻画：成立当且仅当本人已签名或拒签已注明；
否定当且仅当两项均被否定；待核当且仅当均未成立且未双双否定。
已签名与拒签已注明分列两事实，仅把拒绝注明字段改恒否即破坏该定理。 -/
theorem partySignaturePathSatisfied_iff (c : SeizureCase) :
    (partySignaturePathSatisfied c = .established ↔
        c.partySigned = .established ∨ c.partyRefusalRemarked = .established) ∧
    (partySignaturePathSatisfied c = .negated ↔
        c.partySigned = .negated ∧ c.partyRefusalRemarked = .negated) ∧
    (partySignaturePathSatisfied c = .undetermined ↔
        c.partySigned ≠ .established ∧ c.partyRefusalRemarked ≠ .established ∧
          ¬ (c.partySigned = .negated ∧ c.partyRefusalRemarked = .negated)) := by
  unfold partySignaturePathSatisfied
  cases c.partySigned <;> cases c.partyRefusalRemarked <;>
    simp [FactStatus.or] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
拒签已注明这一独立输出的三态刻画：仅对应 `partyRefusalRemarked`，不因已签名而为成立。 -/
theorem partyRefusalNoted_three_state (c : SeizureCase) :
    (partyRefusalNoted c = .established ↔ c.partyRefusalRemarked = .established) ∧
    (partyRefusalNoted c = .negated ↔ c.partyRefusalRemarked = .negated) ∧
    (partyRefusalNoted c = .undetermined ↔ c.partyRefusalRemarked = .undetermined) := by
  unfold partyRefusalNoted
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 第 18 条见证人路径在缺席时可单独完成；第 24 条字面交付则因缺少当事人而必然被阻断。
这构成两条程序衔接的模型见证，不断言实际案件无法通过其他方式送达。 -/
theorem absent_party_literal_gap (c : SeizureCase)
    (hNotified : c.notifiedParty = established)
    (hAbsent : c.partyPresent = negated)
    (hWitness : c.witnessPresent = established)
    (hWitnessSigned : c.witnessSignedRecord = established)
    (hOfficials : c.officialsSignedRecord = established)
    (hOther : c.article18OtherSteps = established) :
    article18Record c = established ∧ article24DeliveryLiteral c = negated := by
  constructor
  · simp [article18Record, hNotified, hAbsent, hWitness, hWitnessSigned, hOfficials, hOther,
      FactStatus.all_eq_established_iff]
  · rw [article24DeliveryLiteral]
    exact (all_eq_negated_iff _).mpr ⟨c.partyPresent, by simp, hAbsent⟩

/-- 第 18 条与第 24 条整体字面义务在当事人缺席时不能同时成立：
若第 18 条见证人路径通过，则第 24 条当场向本人交付必然未通过。 -/
theorem absent_party_no_literal_seizure (c : SeizureCase)
    (hNotified : c.notifiedParty = established)
    (hAbsent : c.partyPresent = negated)
    (hWitness : c.witnessPresent = established)
    (hWitnessSigned : c.witnessSignedRecord = established)
    (hOfficials : c.officialsSignedRecord = established)
    (hOther : c.article18OtherSteps = established) :
    article24SeizureLiteral c ≠ established := by
  have hgap := absent_party_literal_gap c hNotified hAbsent hWitness hWitnessSigned hOfficials hOther
  rw [article24SeizureLiteral, hgap.2]
  intro h
  exact absurd h (by cases article18Record c <;> decide)

/-- 修法/解释候选：允许见证人代收或另期送达补足交付，但须另有实际收受或
完成送达的独立事实；仅见证人在笔录上签名不能替代第 24 条交付。该规则不是现行
第 24 条明文。 -/
@[legal_auxiliary "第 24 条见证人代收或另期送达属于修法/解释候选，不是现行条文"]
def article24DeliveryWithWitness (c : SeizureCase) : FactStatus :=
  if c.partyPresent = negated then
    FactStatus.all [c.decisionAndListPrepared, c.witnessPresent, c.witnessSignedRecord,
      c.agencyListCopyRetained, c.actualReceiptByPartyOrAgent.or c.laterServiceCompleted]
  else article24DeliveryLiteral c

/-- 同一缺席案件，在字面读法下交付不成立，在实际收受或另期送达完成后方可在
见证人候选下成立。该定理仅作模型层面的防误报对照，不作为缺陷入库，不认定立法
瑕疵，最终定性待法学复核。 -/
theorem witness_reading_diverges (c : SeizureCase)
    (hAbsent : c.partyPresent = negated)
    (hPrepared : c.decisionAndListPrepared = established)
    (hWitness : c.witnessPresent = established)
    (hWitnessSigned : c.witnessSignedRecord = established)
    (hRetained : c.agencyListCopyRetained = established)
    (hService : (c.actualReceiptByPartyOrAgent.or c.laterServiceCompleted) = established) :
    article24DeliveryLiteral c = negated ∧
      article24DeliveryWithWitness c = established := by
  constructor
  · rw [article24DeliveryLiteral]
    exact (all_eq_negated_iff _).mpr ⟨c.partyPresent, by simp, hAbsent⟩
  · simp [article24DeliveryWithWitness, hAbsent, hPrepared, hWitness, hWitnessSigned,
      hRetained, hService, FactStatus.all_eq_established_iff]

/-- 仅有见证人签名、既无实际收受也未完成另期送达时，不得推出决定书和清单已经
送达；见证笔录只补足第 18 条现场程序，不能补足第 24 条交付。 -/
theorem witness_signature_alone_not_delivery (c : SeizureCase)
    (hAbsent : c.partyPresent = negated)
    (hPrepared : c.decisionAndListPrepared = established)
    (hWitness : c.witnessPresent = established)
    (hWitnessSigned : c.witnessSignedRecord = established)
    (hRetained : c.agencyListCopyRetained = established)
    (hNoReceipt : c.actualReceiptByPartyOrAgent = negated)
    (hNoLater : c.laterServiceCompleted = negated) :
    article24DeliveryWithWitness c = negated := by
  simp [article24DeliveryWithWitness, hAbsent, hPrepared, hWitness, hWitnessSigned,
    hRetained, hNoReceipt, hNoLater, FactStatus.all]
  decide

/-- 第 18 条自身两种签名路径的完备刻画：
到场看当事人签名/拒绝注明；不到场看见证人到场且签名。 -/
theorem article18Record_iff (c : SeizureCase) :
    article18Record c = established ↔
      c.notifiedParty = established ∧ c.article18OtherSteps = established ∧
        ((c.partyPresent = established ∧ c.officialsSignedRecord = established ∧
            partySignaturePathSatisfied c = established) ∨
          (c.partyPresent = negated ∧ c.witnessPresent = established ∧
            c.witnessSignedRecord = established ∧ c.officialsSignedRecord = established)) := by
  cases hp : c.partyPresent <;>
    simp [article18Record, hp, FactStatus.all_eq_established_iff, and_assoc, and_comm,
      or_comm]

/-- 当事人拒绝签名但已注明时，在其余第 18 条、第 24 条事实齐备下整体字面义务成立。 -/
theorem refusal_noted_satisfies_literal (c : SeizureCase)
    (hNotified : c.notifiedParty = established)
    (hPresent : c.partyPresent = established)
    (hRefusal : c.partyRefusalRemarked = established)
    (hOfficials : c.officialsSignedRecord = established)
    (hOther : c.article18OtherSteps = established)
    (hPrepared : c.decisionAndListPrepared = established)
    (hDelivered : c.deliveredOnSpotToParty = established)
    (hCopy : c.partyListCopyDelivered = established)
    (hRetained : c.agencyListCopyRetained = established) :
    article24SeizureLiteral c = established := by
  unfold article24SeizureLiteral article24DeliveryLiteral article18Record
  dsimp only
  rw [hPresent]
  have hPath : partySignaturePathSatisfied c = established := by
    rw [partySignaturePathSatisfied, hRefusal]
    exact or_established_right c.partySigned
  simp only [hNotified, hPath, hOfficials, hOther, hPrepared, hDelivered, hCopy, hRetained]
  decide

/-- 到场但拒绝签名且未注明时，第 18 条签名路径不成立，整体第 24 条义务也不成立。 -/
theorem refusal_not_noted_blocks (c : SeizureCase)
    (hPresent : c.partyPresent = established)
    (hNotSigned : c.partySigned = negated)
    (hNoNote : c.partyRefusalRemarked = negated) :
    article18Record c = negated := by
  rw [article18Record]
  simp only [hPresent]
  have hPath : partySignaturePathSatisfied c = negated := by
    simp [partySignaturePathSatisfied, hNotSigned, hNoNote, FactStatus.or]
  have hsig : FactStatus.all [c.officialsSignedRecord, partySignaturePathSatisfied c] = negated :=
    (all_eq_negated_iff _).mpr ⟨partySignaturePathSatisfied c, by simp, hPath⟩
  rw [hsig]
  exact (all_eq_negated_iff _).mpr ⟨negated, by simp, rfl⟩

/-! ## 三、第 65 条第（二）项与第 68 条：不冻结/不划拨的责任落点 -/

/-- 金融机构不作为的事实输入。`causedTransfer` 表示该不作为是否导致存款、汇款转移；
`lossToVictim` 表示是否给当事人造成损失。二者分开核定，不相互替代。 -/
@[legal_model] structure FinancialOmission where
  subjectToImmediateFreeze : FactStatus
  subjectToImmediateTransfer : FactStatus
  failedToFreeze : FactStatus
  failedToTransfer : FactStatus
  causedTransfer : FactStatus
  lossToVictim : FactStatus
  /-- 独立核定的“违反本法规定”事实，不以是否落入第 65 条第（二）项为限。 -/
  violatesLaw : FactStatus
  deriving DecidableEq, Repr

/-- 第 65 条第（二）项的同一路径配对：冻结义务只匹配不冻结，划拨义务只匹配
不划拨，不允许义务与不作为交叉匹配。 -/
@[legal_auxiliary "第65条冻结/划拨义务与对应不作为的配对计算，供字面与修补规则复用"]
def freezeOmissionMatch (f : FinancialOmission) : FactStatus :=
  f.subjectToImmediateFreeze.and f.failedToFreeze

@[legal_auxiliary "第65条划拨义务与对应不作为的配对计算，供字面与修补规则复用"]
def transferOmissionMatch (f : FinancialOmission) : FactStatus :=
  f.subjectToImmediateTransfer.and f.failedToTransfer

/-- 第 65 条第（二）项字面责任：同一路径（应冻结则不冻结，或应划拨则不划拨）
并以“致使存款、汇款转移”为要件。三条路径均成立才落入本项字面范围。 -/
@[legal_model] def article65Item2Literal (f : FinancialOmission) : FactStatus :=
  ((freezeOmissionMatch f).or (transferOmissionMatch f)).and f.causedTransfer

@[legal_model] def article65Item2Model : LegalModel (FinancialOmission → FactStatus) :=
  ⟨{ source := article65Text, methods := [.literal, .systematic]
     supporting := [⟨article30Text, .relatedProvision, "第 30 条要求金融机构接到合法冻结通知书后立即冻结，不得拖延。"⟩,
                    ⟨article47Text, .relatedProvision, "第 47 条要求金融机构接到合法划拨决定后立即划拨。"⟩]
     conclusion := "第 65 条第（二）项按同一路径配对：应冻结而不冻结，或应划拨而不划拨，并致使存款、汇款转移，才落入本项字面范围。"
     scopeNote := "只核第（二）项字面要件；冻结义务与冻结不作为、划拨义务与划拨不作为分别配对，不允许交叉匹配；不判断第（一）、（三）、（四）项或行政处分幅度。"
     assumptions := ["冻结、划拨义务及不作为具有合法依据由外部核定；转移与损失分别认定；第 68 条的违法事实独立于本项。“转移与损失”中的损失仅用于独立赔偿判断，不改变本项字面要件。"]
     externalFacts := ["是否负有立即冻结/划拨义务、是否发生对应的不冻结或不划拨、是否因此致使转移、是否违反本法及是否造成损失。"] },
   article65Item2Literal⟩

/-- 第 68 条赔偿：以违反本法规定并造成损失为要件，未造成损失时无本条赔偿落点。 -/
@[legal_model] def article68Liability (violation loss : FactStatus) : FactStatus :=
  violation.and loss

@[legal_model] def article68Model : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := article68Text, methods := [.literal]
     conclusion := "第 68 条以违反本法规定并给相对人造成损失为赔偿前提，二者均为必要。"
     scopeNote := "仅核赔偿要件，不判断损失数额、因果关系举证或其他救济。"
     externalFacts := ["违反本法规定的行为与给公民、法人或其他组织造成的损失。"] },
   article68Liability⟩

theorem article68Liability_iff (violation loss : FactStatus) :
    article68Liability violation loss = established ↔
      violation = established ∧ loss = established := by
  simp [article68Liability, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
第 68 条赔偿的三态完整刻画：违法成立而损失未核时保留未定，不得折为否定；
违法被否定或损失被否定时否定；两者均成立才成立。 -/
theorem article68Liability_three_state_iff (violation loss : FactStatus) :
    (article68Liability violation loss = .established ↔
        violation = .established ∧ loss = .established) ∧
    (article68Liability violation loss = .negated ↔
        violation = .negated ∨ loss = .negated) ∧
    (article68Liability violation loss = .undetermined ↔
        violation ≠ .negated ∧ loss ≠ .negated ∧
          (violation = .undetermined ∨ loss = .undetermined)) := by
  unfold article68Liability
  cases violation <;> cases loss <;> simp [FactStatus.and] <;> decide

/-- 第 65 条第（二）项字面刻画的完整充要式：同一路径的冻结或划拨义务、对应
不作为与因果转移均成立，覆盖交叉取值与待核状态。 -/
theorem article65Item2_iff (f : FinancialOmission) :
    article65Item2Literal f = established ↔
      (f.subjectToImmediateFreeze = established ∧
        f.failedToFreeze = established ∧ f.causedTransfer = established) ∨
      (f.subjectToImmediateTransfer = established ∧
        f.failedToTransfer = established ∧ f.causedTransfer = established) := by
  simp only [article65Item2Literal, freezeOmissionMatch, transferOmissionMatch,
    FactStatus.and_eq_established_iff, or_eq_established_iff]
  constructor
  · rintro ⟨(hFreeze | hTransfer), hCaused⟩
    · exact Or.inl ⟨hFreeze.1, hFreeze.2, hCaused⟩
    · exact Or.inr ⟨hTransfer.1, hTransfer.2, hCaused⟩
  · rintro (⟨hA, hB, hCaused⟩ | ⟨hC, hD, hCaused⟩)
    · exact ⟨Or.inl ⟨hA, hB⟩, hCaused⟩
    · exact ⟨Or.inr ⟨hC, hD⟩, hCaused⟩

/-- 交叉取值反例：负有冻结义务但不冻结被否定，负有划拨义务被否定而不划拨成立，
即使发生转移也不得把两条路径交叉拼接为第 65 条第（二）项。 -/
theorem article65Item2_cross_path_not_match (f : FinancialOmission)
    (hFreezeDuty : f.subjectToImmediateFreeze = established)
    (hNoFreezeFail : f.failedToFreeze = negated)
    (hNoTransferDuty : f.subjectToImmediateTransfer = negated)
    (hTransferFail : f.failedToTransfer = established)
    (hTransfer : f.causedTransfer = established) :
    article65Item2Literal f = negated := by
  unfold article65Item2Literal freezeOmissionMatch transferOmissionMatch
  rw [hFreezeDuty, hNoFreezeFail, hNoTransferDuty, hTransferFail, hTransfer]
  decide

/-- 核心反例：银行负有立即划拨义务且不划拨，但款项未被转移；字面第 65 条第（二）项
因缺少“致使转移”而不成立。第 68 条以独立核定的违反本法行为与损失判断；即使违法
成立，未造成损失时赔偿仍不成立。 -/
theorem nontransfer_omission_escapes_article65_2 (f : FinancialOmission)
    (_hDuty : f.subjectToImmediateTransfer = established)
    (_hFail : f.failedToTransfer = established)
    (hNoTransfer : f.causedTransfer = negated)
    (hViolation : f.violatesLaw = established)
    (hNoLoss : f.lossToVictim = negated) :
    article65Item2Literal f = negated ∧
      article68Liability f.violatesLaw f.lossToVictim = negated := by
  have h65 : article65Item2Literal f = negated := by
    unfold article65Item2Literal
    rw [hNoTransfer, and_negated_right]
  refine ⟨h65, ?_⟩
  unfold article68Liability
  rw [hViolation, hNoLoss, and_established_left]

/-- 独立违法与损失对照：即使第 47 条义务违反未导致转移、因而不落入第 65 条第（二）项，
独立核定的违反本法行为与因果关系损失仍可进入第 68 条赔偿要件；不靠第 65 条的否定
排除赔偿审查。 -/
theorem loss_without_transfer_independent_violation (f : FinancialOmission)
    (_hDuty : f.subjectToImmediateTransfer = established)
    (_hFail : f.failedToTransfer = established)
    (hNoTransfer : f.causedTransfer = negated)
    (hViolation : f.violatesLaw = established)
    (hLoss : f.lossToVictim = established) :
    article65Item2Literal f = negated ∧
      article68Liability f.violatesLaw f.lossToVictim = established := by
  have h65 : article65Item2Literal f = negated := by
    unfold article65Item2Literal
    rw [hNoTransfer, and_negated_right]
  refine ⟨h65, ?_⟩
  unfold article68Liability
  rw [hViolation, hLoss, and_established_left]

/-- 有转移但无损失时，第 65 条第（二）项字面成立，而第 68 条赔偿因缺少损失不成立：
两项责任要件相互独立，不能以第 68 条补足第 65 条未覆盖的未转移不作为。 -/
theorem transfer_without_loss_separates_remedies (f : FinancialOmission)
    (hDuty : f.subjectToImmediateTransfer = established)
    (hFail : f.failedToTransfer = established)
    (hTransfer : f.causedTransfer = established)
    (hViolation : f.violatesLaw = established)
    (hNoLoss : f.lossToVictim = negated) :
    article65Item2Literal f = established ∧
      article68Liability f.violatesLaw f.lossToVictim = negated := by
  have h65 : article65Item2Literal f = established := by
    unfold article65Item2Literal freezeOmissionMatch transferOmissionMatch
    rw [hTransfer, hDuty, hFail, and_established_left, or_established_right,
      and_established_right]
  refine ⟨h65, ?_⟩
  unfold article68Liability
  rw [hViolation, hNoLoss, and_established_left]

/-- 修法/解释候选：按同一路径将“不冻结或者不划拨”本身列为独立责任要件，
不以转移为限；或将其明列为第 65 条独立项。该规则不是现行第 65 条明文。 -/
@[legal_auxiliary "第 65 条取消转移因果要件或独立列举不作为属于修法/解释候选，不是现行明文"]
def article65Item2Patched (f : FinancialOmission) : FactStatus :=
  (freezeOmissionMatch f).or (transferOmissionMatch f)

/-- 同一“不划拨且未转移”案件上，字面条款不触发而修补候选触发，显式见证两种规则分歧。 -/
theorem patched_article65_resolves_nontransfer (f : FinancialOmission)
    (hDuty : f.subjectToImmediateTransfer = established)
    (hFail : f.failedToTransfer = established)
    (hNoTransfer : f.causedTransfer = negated) :
    article65Item2Literal f = negated ∧ article65Item2Patched f = established := by
  have hTransferMatch : transferOmissionMatch f = established := by
    unfold transferOmissionMatch
    rw [hDuty, hFail]
    rfl
  constructor
  · unfold article65Item2Literal
    rw [hNoTransfer, and_negated_right]
  · unfold article65Item2Patched
    rw [hTransferMatch, or_established_right]

/-- 未核定是否转移时，只要同一路径的义务与不作为成立，第 65 条第（二）项保留
待定而不误判已落入或排除。 -/
theorem article65Item2_unknown_transfer (f : FinancialOmission)
    (hDuty : f.subjectToImmediateTransfer = established)
    (hFail : f.failedToTransfer = established)
    (hUnknown : f.causedTransfer = undetermined) :
    article65Item2Literal f = undetermined := by
  have hTransferMatch : transferOmissionMatch f = established := by
    unfold transferOmissionMatch
    rw [hDuty, hFail]
    rfl
  unfold article65Item2Literal
  rw [hTransferMatch, hUnknown, or_established_right, and_established_left]

/-- 合成取证的边界锚：已到场但拒绝签名且未注明 -> 阻断；缺席见证签名通过第 18 条
但不满足第 24 条字面交付；不划拨未转移不落入第 65 条第（二）项。 -/
theorem boundary_witnesses :
    let presentRefusal : SeizureCase :=
      ⟨.established, .established, .negated, .negated, .negated, .negated, .established,
        .established, .established, .established, .established, .established, .negated, .negated⟩
    let absentWitness : SeizureCase :=
      ⟨.established, .negated, .established, .established, .negated, .negated, .established,
        .established, .established, .negated, .negated, .established, .negated, .negated⟩
    let bankOmission : FinancialOmission :=
      ⟨.negated, .established, .negated, .established, .negated, .negated, .established⟩
    let bankOmissionWithLoss : FinancialOmission :=
      ⟨.negated, .established, .negated, .established, .negated, .established, .established⟩
    article18Record presentRefusal = .negated ∧
    article18Record absentWitness = .established ∧
    article24DeliveryLiteral absentWitness = .negated ∧
    article65Item2Literal bankOmission = .negated ∧
    article68Liability bankOmission.violatesLaw bankOmission.lossToVictim = .negated ∧
    article68Liability bankOmissionWithLoss.violatesLaw bankOmissionWithLoss.lossToVictim = .established := by
  decide

end CnLaw.Semantics.SeizureAndFreeze
