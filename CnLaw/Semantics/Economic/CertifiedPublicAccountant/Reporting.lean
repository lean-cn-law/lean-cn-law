import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国注册会计师法》执业报告应当知道条款与事务所备案纠错期限

2014年8月31日修正施行文本（全国骨架 `cn_05_017`，施行日期 2014-08-31）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。
经济法法学复核认领 #445。

本模块依次核对：
- 第14条第2款：依法执行审计业务出具报告的证明效力；
- 第21条第1、2、3款：工作程序、报告禁止行为清单与“应当知道”适用前款的指代候选；
- 第23条：合伙设立及合伙人责任；
- 第25条：省级财政部门设立批准；
- 第26条：三十日审批、备案与备案后发现批准不当的通知、重新审查期限及效力候选；
- 第27条：分支机构所在地省级财政部门批准；
- 第39条：会计师事务所、注册会计师行政及刑事责任与一倍至五倍罚款；
- 第40条：未经批准承办第14条业务的处罚。

金额以非负整数“分”计；日数以起算日为第0日，距离不超过30日含第30日，第31日越界。
第14条第1款、第21条第2款、第25条第2款的官方完整列举项文已纳入法源引文与显式模型；
未建模的第20、22条等不编造项文。
既有 `CnLaw/Semantics/Economic/MarketDuties/Organizations.lean` 覆盖第24条第1款，本模块不重复。
所有候选解释均标记 `unverified`，仅显性证明同案分歧，不认定立法缺陷。
-/

namespace CnLaw.Semantics.Economic.CertifiedPublicAccountant
open CnLaw CnLaw.Organization CnLaw.Interpretation

/-! ## 公共三值逻辑辅助引理 -/

@[legal_auxiliary "三值否定成立的充要条件，供第21、39条证明复用"]
theorem factStatus_not_eq_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值析取成立的充要条件，供禁止行为清单与候选范围证明复用"]
theorem factStatus_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取的三态完整刻画，供逐分量证明和防止分量漂移复用"]
theorem factStatus_and_three_state_iff (a b : FactStatus) :
    (a.and b = .established ↔ a = .established ∧ b = .established) ∧
    (a.and b = .negated ↔ a = .negated ∨ b = .negated) ∧
    (a.and b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined)) := by
  cases a <;> cases b <;> decide

/-! ## 第14条：审计业务与报告证明效力 -/

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "1"⟩
  quotation := "注册会计师承办下列审计业务： （一）审查企业会计报表，出具审计报告； （二）验证企业资本，出具验资报告； （三）办理企业合并、分立、清算事宜中的审计业务，出具有关的报告； （四）法律、行政法规规定的其他审计业务。"

@[legal_source] def art14p1Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "1.1"⟩
  quotation := "（一）审查企业会计报表，出具审计报告；"

@[legal_source] def art14p1Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "1.2"⟩
  quotation := "（二）验证企业资本，出具验资报告；"

@[legal_source] def art14p1Item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "1.3"⟩
  quotation := "（三）办理企业合并、分立、清算事宜中的审计业务，出具有关的报告；"

@[legal_source] def art14p1Item4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "1.4"⟩
  quotation := "（四）法律、行政法规规定的其他审计业务。"

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 14, "2"⟩
  quotation := "注册会计师依法执行审计业务出具的报告，具有证明效力。"

/-- 第14条第1款四项审计业务逐项事实。 -/
@[legal_model] structure AuditBusinessFacts where
  /-- 第（一）项：审查企业会计报表，出具审计报告。 -/
  item1 : FactStatus
  /-- 第（二）项：验证企业资本，出具验资报告。 -/
  item2 : FactStatus
  /-- 第（三）项：办理企业合并、分立、清算事宜中的审计业务，出具有关的报告。 -/
  item3 : FactStatus
  /-- 第（四）项：法律、行政法规规定的其他审计业务。 -/
  item4 : FactStatus

/-- 第14条第1款四项审计业务择一成立。 -/
@[legal_model] def auditBusinessWithinScope (f : AuditBusinessFacts) : FactStatus :=
  f.item1.or (f.item2.or (f.item3.or f.item4))

@[legal_model] def auditBusinessBinding : LegalModel (AuditBusinessFacts → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal]
     supporting := [⟨art14p1Item1, .relatedProvision, "第（一）项审查企业会计报表并出具审计报告。"⟩,
       ⟨art14p1Item2, .relatedProvision, "第（二）项验证企业资本并出具验资报告。"⟩,
       ⟨art14p1Item3, .relatedProvision, "第（三）项办理合并、分立、清算审计业务并出具有关报告。"⟩,
       ⟨art14p1Item4, .relatedProvision, "第（四）项法律、行政法规规定的其他审计业务。"⟩]
     conclusion := "注册会计师承办第14条第1款列明的四类审计业务：企业会计报表审计、企业资本验证、合并分立清算审计及法律行政法规规定的其他审计业务。"
     scopeNote := "仅核对四类审计业务的法定范围；具体项目是否属于第（四）项其他审计业务由外部依据核定。"
     externalFacts := ["四类审计业务是否分别实际承办及第（四）项依据。"] },
   auditBusinessWithinScope⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem audit_business_iff (f : AuditBusinessFacts) :
    auditBusinessWithinScope f = .established ↔
      f.item1 = .established ∨ f.item2 = .established ∨
      f.item3 = .established ∨ f.item4 = .established := by
  unfold auditBusinessWithinScope
  simp [factStatus_or_eq_established_iff]

/-- 三项前提分别核定：注册会计师身份、执行审计业务、依法出具报告。 -/
@[legal_model] def probativeValue (cpa executingAudit lawfulReport : FactStatus) : FactStatus :=
  FactStatus.all [cpa, executingAudit, lawfulReport]

@[legal_model] def art14Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p2
     methods := [.literal]
     supporting := [⟨art14p1, .relatedProvision, "第1款界定注册会计师承办的四类审计业务。"⟩]
     conclusion := "注册会计师依法执行审计业务出具的报告具有证明效力；三项前提须同时成立。"
     scopeNote := "仅核验证明效力条件；不把报告证明力等同于内容真实，第1款四类业务范围另由 auditBusinessBinding 显式核验。"
     assumptions := ["执行审计业务身份作为外部事实核定，并与第14条第1款范围模型衔接。"]
     externalFacts := ["注册会计师身份、是否执行审计业务、报告出具是否依法。"] },
   probativeValue⟩

/-- 证明效力三项前提的充要条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem probative_value_iff (c e l : FactStatus) :
    art14Binding.expected c e l = .established ↔
      c = .established ∧ e = .established ∧ l = .established := by
  simp [art14Binding, probativeValue, FactStatus.all_eq_established_iff]

/-! ## 第21条：工作程序、报告禁止行为清单与“应当知道”指代候选 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "1"⟩
  quotation := "注册会计师执行审计业务，必须按照执业准则、规则确定的工作程序出具报告。"

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "2"⟩
  quotation := "注册会计师执行审计业务出具报告时，不得有下列行为： （一）明知委托人对重要事项的财务会计处理与国家有关规定相抵触，而不予指明； （二）明知委托人的财务会计处理会直接损害报告使用人或者其他利害关系人的利益，而予以隐瞒或者作不实的报告； （三）明知委托人的财务会计处理会导致报告使用人或者其他利害关系人产生重大误解，而不予指明； （四）明知委托人的会计报表的重要事项有其他不实的内容，而不予指明。"

@[legal_source] def art21p2Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "2.1"⟩
  quotation := "（一）明知委托人对重要事项的财务会计处理与国家有关规定相抵触，而不予指明；"

@[legal_source] def art21p2Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "2.2"⟩
  quotation := "（二）明知委托人的财务会计处理会直接损害报告使用人或者其他利害关系人的利益，而予以隐瞒或者作不实的报告；"

@[legal_source] def art21p2Item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "2.3"⟩
  quotation := "（三）明知委托人的财务会计处理会导致报告使用人或者其他利害关系人产生重大误解，而不予指明；"

@[legal_source] def art21p2Item4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "2.4"⟩
  quotation := "（四）明知委托人的会计报表的重要事项有其他不实的内容，而不予指明。"

@[legal_source] def art21p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 21, "3"⟩
  quotation := "对委托人有前款所列行为，注册会计师按照执业准则、规则应当知道的，适用前款规定。"

/-- 第1款：执行审计业务且未按执业准则、规则确定的工作程序出具报告，即构成违反。 -/
@[legal_model] def p1Violation (executingAudit followedWorkProcedure : FactStatus) : FactStatus :=
  executingAudit.and followedWorkProcedure.not

@[legal_model] def art21p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art21p1
     methods := [.literal]
     conclusion := "执行审计业务时，按执业准则、规则确定的工作程序出具报告为必须；未遵守即构成本款要求落空。"
     scopeNote := "不判断具体执业准则条文、重要性水平或补充审计程序是否充分。"
     externalFacts := ["是否执行审计业务、是否按执业准则规则确定的工作程序出具报告。"] },
   p1Violation⟩

/-- 三值析取折叠，逐项检验外部提供的禁止行为状态。防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "第21条第2款禁止行为清单逐项核验的三值析取折叠，不编造项文"]
def anyEstablished : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyEstablished xs)

@[legal_auxiliary "逐项析取成立的充要条件，供第21条第2款禁止清单证明复用"]
theorem anyEstablished_eq_established_iff (xs : List FactStatus) :
    anyEstablished xs = .established ↔ ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [anyEstablished]
  | cons x xs ih =>
    rw [anyEstablished, factStatus_or_eq_established_iff, ih]
    constructor
    · rintro (hx | ⟨y, hy, hye⟩)
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp [hy], hye⟩
    · rintro ⟨y, hy, hye⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl hye
      · exact Or.inr ⟨y, hy', hye⟩

/-- 第2款：注册会计师执行审计业务出具报告时，任一清单项成立即落入禁止。 -/
@[legal_model] def reportProhibition (issuingReport : FactStatus) (items : List FactStatus) : FactStatus :=
  issuingReport.and (anyEstablished items)

@[legal_model] def art21p2Binding : LegalModel (FactStatus → List FactStatus → FactStatus) :=
  ⟨{ source := art21p2
     methods := [.literal]
     conclusion := "执行审计业务并出具报告时，任一报告禁止行为项成立即违反第2款；官方四项清单逐项输入，另见 reportProhibitedFour 显式模型。"
     scopeNote := "通用列表接口保留供外部逐项输入；四项列明行为文字已由 art21p2Item1 至 art21p2Item4 及显式模型核对。"
     assumptions := ["外部以 FactStatus 列表逐项提供第2款各项是否成立；显式四项模型使用 ReportProhibitionFacts。"]
     externalFacts := ["是否执行审计业务并出具报告，以及第2款各项禁止行为事实。"] },
   reportProhibition⟩

/-- 第21条第2款四项报告禁止行为逐项事实。 -/
@[legal_model] structure ReportProhibitionFacts where
  /-- 注册会计师正执行审计业务并出具报告。 -/
  issuingReport : FactStatus
  /-- 第（一）项：明知重要事项财务会计处理与国家规定相抵触而不予指明。 -/
  item1 : FactStatus
  /-- 第（二）项：明知财务会计处理直接损害报告使用人或其他利害关系人利益而隐瞒或作不实报告。 -/
  item2 : FactStatus
  /-- 第（三）项：明知财务会计处理会导致报告使用人或其他利害关系人重大误解而不予指明。 -/
  item3 : FactStatus
  /-- 第（四）项：明知会计报表重要事项有其他不实内容而不予指明。 -/
  item4 : FactStatus

/-- 第21条第2款四项禁止行为择一成立且系出具报告时实施。 -/
@[legal_model] def reportProhibitedFour (f : ReportProhibitionFacts) : FactStatus :=
  FactStatus.all
    [f.issuingReport, f.item1.or (f.item2.or (f.item3.or f.item4))]

@[legal_model] def art21p2ExplicitBinding :
    LegalModel (ReportProhibitionFacts → FactStatus) :=
  ⟨{ source := art21p2
     methods := [.literal]
     supporting := [⟨art21p2Item1, .relatedProvision, "第（一）项不予指明重要事项抵触国家规定。"⟩,
       ⟨art21p2Item2, .relatedProvision, "第（二）项隐瞒或作不实报告。"⟩,
       ⟨art21p2Item3, .relatedProvision, "第（三）项导致报告使用人或利害关系人重大误解而不予指明。"⟩,
       ⟨art21p2Item4, .relatedProvision, "第（四）项未指明会计报表重要事项其他不实内容。"⟩]
     conclusion := "第21条第2款逐项列举四项报告禁止行为：明知重要事项抵触国家规定而不予指明、明知直接损害报告使用人或利害关系人利益而隐瞒或不实报告、明知将导致重大误解而不予指明、明知会计报表重要事项有其他不实内容而不予指明。"
     scopeNote := "仅核对四项列明行为与出具报告时状态；不判断明知要件程度、重要性水平或个案责任。"
     externalFacts := ["是否执行审计业务并出具报告，以及四项列明行为是否分别成立。"] },
   reportProhibitedFour⟩

/-- 第21条第2款四项禁止行为逐项核验的充要条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem report_prohibition_four_iff (f : ReportProhibitionFacts) :
    reportProhibitedFour f = .established ↔
      f.issuingReport = .established ∧
        (f.item1 = .established ∨ f.item2 = .established ∨
         f.item3 = .established ∨ f.item4 = .established) := by
  simp [reportProhibitedFour, FactStatus.all, FactStatus.and_eq_established_iff,
    factStatus_or_eq_established_iff]

/-- 第21条第3款的同案事实输入；“应当知道”按执业准则、规则由外部核定。 -/
@[legal_model] structure ClientActCase where
  /-- 候选人将“前款所列行为”限于第1款相关事项时的外部范围事实。 -/
  firstParagraphMatter : FactStatus
  /-- 委托人的财务会计处理等第2款各项所指向的基础行为事实。 -/
  clientUnderlyingAct : FactStatus
  /-- 委托人按字面实施第2款注册会计师报告禁止行为的假设事实。 -/
  clientLiteralP2Act : FactStatus
  /-- 注册会计师按照执业准则、规则应当知道。 -/
  standardShouldKnow : FactStatus

/-- 字面指代说：紧邻前款即第2款列注册会计师行为，要求委托人实施该等行为。 -/
@[legal_model] def article21LiteralCandidate : Candidate ClientActCase where
  id := "cpa-21p3-literal-second-paragraph"
  provisionId := "cn_05_017:2014-08-31:21.3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《注册会计师法》第21条第3款“前款所列行为”紧邻第2款的字面读法"
             effectiveDate := some 20140831
             scopeNote := "字面指代第2款注册会计师报告行为；委托人与行为主体错配。待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => FactStatus.all [c.clientLiteralP2Act, c.standardShouldKnow] = .established

/-- 体系指代说：指第2款各项所指向的委托人财务会计处理等基础行为。 -/
@[legal_model] def article21UnderlyingCandidate : Candidate ClientActCase where
  id := "cpa-21p3-underlying-client-conduct"
  provisionId := "cn_05_017:2014-08-31:21.3"
  methods := [.literal, .systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《注册会计师法》第21条第3款体系解释：第2款各项所指向的委托人基础行为"
             effectiveDate := some 20140831
             scopeNote := "将前款所列行为理解为委托人财务会计处理等基础情形；非正式有权解释。待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => FactStatus.all [c.clientUnderlyingAct, c.standardShouldKnow] = .established

/-- 第1款范围说：仅指第1款相关工作程序所涉情形。 -/
@[legal_model] def article21FirstParagraphCandidate : Candidate ClientActCase where
  id := "cpa-21p3-first-paragraph-only"
  provisionId := "cn_05_017:2014-08-31:21.3"
  methods := [.literal, .systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《注册会计师法》第21条第3款“前款”仅指第1款相关事项的候选假设"
             effectiveDate := some 20140831
             scopeNote := "以第1款规定的工作程序相关事项限定应知推定范围；待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => FactStatus.all [c.firstParagraphMatter, c.standardShouldKnow] = .established

/-- 全部前款说：包括第1款与第2款所列全部前沿范围的合并。 -/
@[legal_model] def article21AllPriorCandidate : Candidate ClientActCase where
  id := "cpa-21p3-all-prior-paragraphs"
  provisionId := "cn_05_017:2014-08-31:21.3"
  methods := [.literal, .systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《注册会计师法》第21条第3款涵盖第1、2款全部前款行为的候选解释"
             effectiveDate := some 20140831
             scopeNote := "不区分指代层次，合并全部前款情形并适用应知推定；待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c =>
    (c.firstParagraphMatter.or (c.clientUnderlyingAct.or c.clientLiteralP2Act)).and
      c.standardShouldKnow = .established

@[legal_model] def article21Candidates (_ : ClientActCase) : List (Candidate ClientActCase) :=
  [article21LiteralCandidate, article21UnderlyingCandidate,
   article21FirstParagraphCandidate, article21AllPriorCandidate]

@[legal_model] def article21Binding :
    LegalModel (ClientActCase → List (Candidate ClientActCase)) :=
  ⟨{ source := art21p3
     methods := [.literal, .systematic]
     supporting := [⟨art21p1, .relatedProvision, "第1款工作程序要求，可作为“前款”范围候选之一。"⟩,
                    ⟨art21p2, .relatedProvision, "第2款报告禁止行为清单，是紧邻前款字面指代对象。"⟩]
     conclusion := "第3款“前款所列行为”与“前款规定”存在指代分歧：字面紧邻第2款列注册会计师报告行为，委托人与行为主体错配；体系解释可指第2款各项所指向的委托人基础财务会计行为；另有仅指第1款相关事项或包括全部前款行为的候选。"
     scopeNote := "并列保留四种候选，不选任一作为现行有效解释，不认定立法缺陷，不判断个案责任。"
     assumptions := ["第2款禁止行为清单以外部逐项状态列表核验，本模块不虚构缺失项文。", "“应当知道”依执业准则、规则判断，作为外部事实输入。"]
     externalFacts := ["执行审计业务情况、工作程序遵守情况、委托人的基础行为与字面第2款行为、执业准则下应当知道与否。"] },
   article21Candidates⟩

/-- 第1款违反条件的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem work_procedure_violation_iff (e f : FactStatus) :
    art21p1Binding.expected e f = .established ↔
      e = .established ∧ f = .negated := by
  simp [art21p1Binding, p1Violation, FactStatus.and_eq_established_iff,
    factStatus_not_eq_established_iff]

/-- 第2款禁止清单逐项成立与否的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem report_prohibition_iff (issuing : FactStatus) (items : List FactStatus) :
    art21p2Binding.expected issuing items = .established ↔
      issuing = .established ∧ ∃ x ∈ items, x = .established := by
  simp [art21p2Binding, reportProhibition, FactStatus.and_eq_established_iff,
    anyEstablished_eq_established_iff]

/-- 空清单不触发第2款禁止结果，即使出具报告事实成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem report_prohibition_empty (issuing : FactStatus) :
    art21p2Binding.expected issuing [] = .negated := by
  cases issuing <;> simp [art21p2Binding, reportProhibition, anyEstablished, FactStatus.and]

/-- 四种第3款候选均未核验且不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem article21_candidates_unverified :
    (article21Binding.expected ⟨.established, .established, .negated, .established⟩).map
        (·.status) = [.unverified, .unverified, .unverified, .unverified] ∧
    (article21Binding.expected ⟨.established, .established, .negated, .established⟩).all
        (fun c => !c.isCurrent) = true := by
  simp [article21Binding, article21Candidates, article21LiteralCandidate,
    article21UnderlyingCandidate, article21FirstParagraphCandidate,
    article21AllPriorCandidate, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

/-- 体系指代说的充要条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem article21_underlying_iff (c : ClientActCase) :
    article21UnderlyingCandidate.holds c ↔
      c.clientUnderlyingAct = .established ∧ c.standardShouldKnow = .established := by
  simp [article21UnderlyingCandidate, FactStatus.all_eq_established_iff]

/-- 全部前款说的充要条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem article21_all_prior_iff (c : ClientActCase) :
    article21AllPriorCandidate.holds c ↔
      (c.firstParagraphMatter = .established ∨
        c.clientUnderlyingAct = .established ∨ c.clientLiteralP2Act = .established) ∧
      c.standardShouldKnow = .established := by
  simp [article21AllPriorCandidate, FactStatus.and_eq_established_iff,
    factStatus_or_eq_established_iff]

/-- 同一事实下四种候选两两分歧：字面说不能适用于委托人只实施基础行为的情形，第1款说与全部前款说亦各有相反结果。防误报；不作为缺陷入库；待法学复核。 -/
theorem article21_candidate_splits :
    DisagreeOn (fun _ : ClientActCase => True)
      article21LiteralCandidate.holds article21UnderlyingCandidate.holds ∧
    DisagreeOn (fun _ : ClientActCase => True)
      article21FirstParagraphCandidate.holds article21UnderlyingCandidate.holds ∧
    DisagreeOn (fun _ : ClientActCase => True)
      article21UnderlyingCandidate.holds article21AllPriorCandidate.holds := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨.negated, .established, .negated, .established⟩, trivial, Or.inr ⟨?_, ?_⟩⟩
    · simp [article21UnderlyingCandidate, FactStatus.all, FactStatus.and]
    · simp [article21LiteralCandidate, FactStatus.all, FactStatus.and]
  · refine ⟨⟨.established, .negated, .negated, .established⟩, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simp [article21FirstParagraphCandidate, FactStatus.all, FactStatus.and]
    · simp [article21UnderlyingCandidate, FactStatus.all, FactStatus.and]
  · refine ⟨⟨.established, .negated, .negated, .established⟩, trivial, Or.inr ⟨?_, ?_⟩⟩
    · simp [article21AllPriorCandidate, FactStatus.and, FactStatus.or]
    · simp [article21UnderlyingCandidate, FactStatus.all, FactStatus.and]

/-! ## 第23条：合伙设立与合伙人责任 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 23, "1"⟩
  quotation := "会计师事务所可以由注册会计师合伙设立。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 23, "2"⟩
  quotation := "合伙设立的会计师事务所的债务，由合伙人按照出资比例或者协议的约定，以各自的财产承担责任。合伙人对会计师事务所的债务承担连带责任。"

/-- 第一分量为合伙人以各自财产按约定或比例承担责任，第二分量为合伙人连带责任；两项均以合伙设立与合伙人身份为前提。 -/
@[legal_model] def partnershipLiability
    (partnership partner personalShare joint : FactStatus) : FactStatus × FactStatus :=
  (FactStatus.all [partnership, partner, personalShare],
   FactStatus.all [partnership, partner, joint])

@[legal_model] def art23Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art23p2
     methods := [.literal]
     supporting := [⟨art23p1, .relatedProvision, "第1款规定会计师事务所可以由注册会计师合伙设立。"⟩]
     conclusion := "注册会计师可以合伙设立会计师事务所；合伙债务先按出资比例或协议约定以合伙人各自财产承担，合伙人另负连带责任。"
     scopeNote := "第23条两款分别核对：第1款合伙设立方式，第2款债务承担与连带责任。不计算具体出资比例、清偿顺序或协议效力；亦不涉及第24条有限责任法人条件。"
     assumptions := ["出资比例或协议约定作为外部已核定事实，不自行推导份额。"]
     externalFacts := ["会计师事务所是否合伙设立、合伙人身份、出资比例或协议约定、是否以各自财产承担及连带责任事实。"] },
   partnershipLiability⟩

/-- 合伙人责任两项结果的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem partnership_liability_iff (p m s j : FactStatus) :
    ((art23Binding.expected p m s j).1 = .established ↔
      p = .established ∧ m = .established ∧ s = .established) ∧
    ((art23Binding.expected p m s j).2 = .established ↔
      p = .established ∧ m = .established ∧ j = .established) := by
  simp [art23Binding, partnershipLiability, FactStatus.all_eq_established_iff]

/-! ## 第25条：设立审批机关 -/

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "1"⟩
  quotation := "设立会计师事务所，由省、自治区、直辖市人民政府财政部门批准。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2"⟩
  quotation := "申请设立会计师事务所，申请者应当向审批机关报送下列文件： （一）申请书； （二）会计师事务所的名称、组织机构和业务场所； （三）会计师事务所章程，有合伙协议的并应报送合伙协议； （四）注册会计师名单、简历及有关证明文件； （五）会计师事务所主要负责人、合伙人的姓名、简历及有关证明文件； （六）负有限责任的会计师事务所的出资证明； （七）审批机关要求的其他文件。"

@[legal_source] def art25p2Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.1"⟩
  quotation := "（一）申请书；"

@[legal_source] def art25p2Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.2"⟩
  quotation := "（二）会计师事务所的名称、组织机构和业务场所；"

@[legal_source] def art25p2Item3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.3"⟩
  quotation := "（三）会计师事务所章程，有合伙协议的并应报送合伙协议；"

@[legal_source] def art25p2Item4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.4"⟩
  quotation := "（四）注册会计师名单、简历及有关证明文件；"

@[legal_source] def art25p2Item5 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.5"⟩
  quotation := "（五）会计师事务所主要负责人、合伙人的姓名、简历及有关证明文件；"

@[legal_source] def art25p2Item6 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.6"⟩
  quotation := "（六）负有限责任的会计师事务所的出资证明；"

@[legal_source] def art25p2Item7 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 25, "2.7"⟩
  quotation := "（七）审批机关要求的其他文件。"

@[legal_model] def establishmentApproval
    (provincialFinanceDept approval : FactStatus) : FactStatus :=
  provincialFinanceDept.and approval

@[legal_model] def art25Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25
     methods := [.literal]
     conclusion := "设立会计师事务所须由省级人民政府财政部门批准；机关类别与批准事实须分别核定。"
     scopeNote := "不判断第25条第2款报送文件是否齐备（由 filingDocumentsBinding 显式核验），不判断实际是否批准。"
     externalFacts := ["审批机关是否为省、自治区、直辖市人民政府财政部门，以及是否作出批准。"] },
   establishmentApproval⟩

/-- 设立批准条件的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem establishment_approval_iff (a p : FactStatus) :
    art25Binding.expected a p = .established ↔
      a = .established ∧ p = .established := by
  simp [art25Binding, establishmentApproval, FactStatus.and_eq_established_iff]

/-- 第25条第2款申请设立会计师事务所应报送的七项文件材料逐项事实。 -/
@[legal_model] structure FilingDocumentsFacts where
  /-- 第（一）项：申请书。 -/
  document1 : FactStatus
  /-- 第（二）项：名称、组织机构和业务场所。 -/
  document2 : FactStatus
  /-- 第（三）项：章程，有合伙协议的并应报送合伙协议。 -/
  document3 : FactStatus
  /-- 第（四）项：注册会计师名单、简历及有关证明文件。 -/
  document4 : FactStatus
  /-- 第（五）项：主要负责人、合伙人姓名、简历及有关证明文件。 -/
  document5 : FactStatus
  /-- 第（六）项：负有限责任的会计师事务所出资证明；仅对有限责任会计师事务所要求。 -/
  document6 : FactStatus
  /-- 第（七）项：审批机关要求的其他文件。 -/
  document7 : FactStatus
  /-- 申请设立的会计师事务所是否属负有限责任的会计师事务所，决定第（六）项是否适用。 -/
  limitedLiability : FactStatus

/-- 第（六）项出资证明的条件化要求：仅当属有限责任会计师事务所时要求提交；
    非有限责任所（合伙所）不因未提交第（六）项而材料不全。 -/
@[legal_model] def filingItem6Requirement (f : FilingDocumentsFacts) : FactStatus :=
  f.limitedLiability.not.or f.document6

/-- 第25条第2款申请文件齐备：第（一）至（五）、（七）项无条件要求，
    第（六）项按负有限责任会计师事务所条件适用。 -/
@[legal_model] def filingDocumentsComplete (f : FilingDocumentsFacts) : FactStatus :=
  FactStatus.all
    [f.document1, f.document2, f.document3, f.document4,
     f.document5, filingItem6Requirement f, f.document7]

@[legal_model] def filingDocumentsBinding :
    LegalModel (FilingDocumentsFacts → FactStatus) :=
  ⟨{ source := art25p2
     methods := [.literal]
     supporting := [⟨art25p2Item1, .relatedProvision, "第（一）项申请书。"⟩,
       ⟨art25p2Item2, .relatedProvision, "第（二）项名称、组织机构和业务场所。"⟩,
       ⟨art25p2Item3, .relatedProvision, "第（三）项章程及有合伙协议时的合伙协议。"⟩,
       ⟨art25p2Item4, .relatedProvision, "第（四）项注册会计师名单、简历及证明文件。"⟩,
       ⟨art25p2Item5, .relatedProvision, "第（五）项主要负责人、合伙人姓名简历及证明文件。"⟩,
       ⟨art25p2Item6, .relatedProvision, "第（六）项负有限责任的会计师事务所出资证明，仅对有限责任所适用。"⟩,
       ⟨art25p2Item7, .relatedProvision, "第（七）项审批机关要求的其他文件。"⟩]
     conclusion := "申请设立会计师事务所须向审批机关报送列明文件材料；第（一）至（五）、（七）项无条件要求，第（六）项出资证明仅适用于负有限责任的会计师事务所，合伙所不因未提交第（六）项而材料不全。"
     scopeNote := "仅核对列明文件材料是否齐备；第（六）项按事务所责任形式条件适用，具体材料形式、内容真实性及审批机关其他要求由外部核定。"
     assumptions := ["事务所是否属负有限责任的会计师事务所作为外部事实核定；责任形式未定时第（六）项要求保留未定，不强行要求合伙所提交出资证明。"]
     externalFacts := ["申请者是否报送列明文件材料及各项是否齐备、事务所是否属负有限责任的会计师事务所。"] },
   filingDocumentsComplete⟩

/-- 第25条第2款申请文件齐备的充要条件；第（六）项仅在有限责任会计师事务所时要求。防误报；不作为缺陷入库；待法学复核。 -/
theorem filing_documents_iff (f : FilingDocumentsFacts) :
    filingDocumentsComplete f = .established ↔
      f.document1 = .established ∧ f.document2 = .established ∧
      f.document3 = .established ∧ f.document4 = .established ∧
      f.document5 = .established ∧ f.document7 = .established ∧
      (f.limitedLiability = .negated ∨ f.document6 = .established) := by
  unfold filingDocumentsComplete filingItem6Requirement
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    factStatus_or_eq_established_iff, factStatus_not_eq_established_iff]
  grind

/-! ## 第26条：三十日审批、备案与重新审查程序候选 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 26, "1"⟩
  quotation := "审批机关应当自收到申请文件之日起三十日内决定批准或者不批准。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 26, "2"⟩
  quotation := "省、自治区、直辖市人民政府财政部门批准的会计师事务所，应当报国务院财政部门备案。国务院财政部门发现批准不当的，应当自收到备案报告之日起三十日内通知原审批机关重新审查。"

@[legal_source] def art26p2s2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 26, "2"⟩
  quotation := "国务院财政部门发现批准不当的，应当自收到备案报告之日起三十日内通知原审批机关重新审查。"

@[legal_source] def art41p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 41, "2"⟩
  quotation := "复议机关应当在接到复议申请之日起六十日内作出复议决定。"

/-- 自收到申请文件之日起三十日内决定；起算日为第0日，第30日含本数。 -/
@[legal_model] def decisionTimely (received decided : Nat) : Prop :=
  received ≤ decided ∧ decided ≤ received + 30

@[legal_model] def decisionBinding : LegalModel (Nat → Nat → Prop) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "审批机关自收到申请文件之日起三十日内作出批准或不批准决定；第30日为末日。"
     scopeNote := "仅判断决定日是否在三十日窗口内，不判断批准与否的实体条件或送达日期。"
     assumptions := ["以收到申请文件之日为第0日；三十日含第30日，第31日越界；不涉及工作日与顺延。"]
     externalFacts := ["收到申请文件日期、作出决定日期及实际决定内容。"] },
   decisionTimely⟩

/-- 第26条第2款：省级批准后的备案义务与向国务院财政部门履行。 -/
@[legal_model] def filingDutyDischarged (approved filedStateCouncil : FactStatus) : FactStatus :=
  FactStatus.all [approved, filedStateCouncil]

@[legal_model] def art26p2Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p2
     methods := [.literal]
     conclusion := "省级财政部门批准的会计师事务所应当报国务院财政部门备案；备案义务以批准为触发。"
     scopeNote := "仅核验备案义务履行条件，不判断备案审查结果或未备案后果。"
     externalFacts := ["会计师事务所是否经省级财政部门批准、是否向国务院财政部门报送备案。"] },
   filingDutyDischarged⟩

/-- 发现批准不当后，自收到备案报告起三十日内通知原审批机关。 -/
@[legal_model] def notificationTimely
    (improper : FactStatus) (received notified : Nat) : FactStatus :=
  improper.and (FactStatus.ofBool (decide (received ≤ notified ∧ notified ≤ received + 30)))

@[legal_model] def notificationBinding : LegalModel (FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := art26p2s2
     methods := [.literal]
     conclusion := "国务院财政部门发现批准不当的，应自收到备案报告之日起三十日内通知原审批机关重新审查；期限不因发现日另行起算。"
     scopeNote := "仅核验批准不当事实与三十日通知期限；不判断重新审查期限、审查期间原批准效力或逾期后果。"
     assumptions := ["以收到备案报告之日为第0日；三十日含第30日，第31日越界。", "发现日期与通知日期分别核定，发现不重置起算日。"]
     externalFacts := ["是否发现批准不当、收到备案报告日期、通知原审批机关日期及是否发出通知。"] },
   notificationTimely⟩

/-- 第26条第1款决定期限边界。防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_deadline_boundaries (r : Nat) :
    decisionBinding.expected r (r + 30) ∧
    ¬ decisionBinding.expected r (r + 31) := by
  constructor
  · simp [decisionBinding, decisionTimely]
  · simp [decisionBinding, decisionTimely]

/-- 决定不得早于收到申请文件之日。防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_not_before_receipt (r d : Nat) (h : d < r) :
    ¬ decisionBinding.expected r d := by
  simp [decisionBinding, decisionTimely]
  omega

/-- 第26条第1款决定期限对任意收件日、决定日的完整充要判定：两端均在闭区间内才成立，否定即任一端越界。防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_timely_iff (received decided : Nat) :
    (decisionBinding.expected received decided ↔
      received ≤ decided ∧ decided ≤ received + 30) ∧
    (¬ decisionBinding.expected received decided ↔
      ¬ (received ≤ decided ∧ decided ≤ received + 30)) := by
  constructor
  · simp [decisionBinding, decisionTimely]
  · simp [decisionBinding, decisionTimely]

/-- 第26条第2款备案义务履行的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem filing_duty_iff (a f : FactStatus) :
    art26p2Binding.expected a f = .established ↔
      a = .established ∧ f = .established := by
  simp [art26p2Binding, filingDutyDischarged, FactStatus.all_eq_established_iff]

/-- 第26条第2款第二句通知期限边界。防误报；不作为缺陷入库；待法学复核。 -/
theorem notification_deadline_boundaries (r : Nat) :
    notificationBinding.expected .established r (r + 30) = .established ∧
    notificationBinding.expected .established r (r + 31) = .negated := by
  change FactStatus.established.and
      (FactStatus.ofBool (decide (r ≤ r + 30 ∧ r + 30 ≤ r + 30))) = .established ∧
    FactStatus.established.and
      (FactStatus.ofBool (decide (r ≤ r + 31 ∧ r + 31 ≤ r + 30))) = .negated
  have h1 : decide (r ≤ r + 30 ∧ r + 30 ≤ r + 30) = true := by
    simp
  have h2 : decide (r ≤ r + 31 ∧ r + 31 ≤ r + 30) = false := by
    apply decide_eq_false
    omega
  rw [h1, h2]
  simp [FactStatus.ofBool, FactStatus.and]

/-- 批准不当事实未定或否定时，通知结果不确认。防误报；不作为缺陷入库；待法学复核。 -/
theorem notification_requires_improper (r n : Nat) (h : r ≤ n ∧ n ≤ r + 30) :
    notificationBinding.expected .undetermined r n = .undetermined ∧
    notificationBinding.expected .negated r n = .negated := by
  have hof : FactStatus.ofBool (decide (r ≤ n) && decide (n ≤ r + 30)) = .established := by
    have h1 : decide (r ≤ n) = true := decide_eq_true h.1
    have h2 : decide (n ≤ r + 30) = true := decide_eq_true h.2
    simp [h1, h2, FactStatus.ofBool]
  constructor <;> simp [notificationBinding, notificationTimely, hof, FactStatus.and]

/-- 第26条第2款第二句通知期限对任意收件日、通知日及批准不当三态的完整三态判定：确证须批准不当确证且通知日在三十日闭区间内；否定为批准不当被否定或任一端越界；未定仅在批准不当未定且通知日在区间内。防误报；不作为缺陷入库；待法学复核。 -/
theorem notification_timely_three_iff (improper : FactStatus)
    (received notified : Nat) :
    (notificationBinding.expected improper received notified = .established ↔
      improper = .established ∧ received ≤ notified ∧
        notified ≤ received + 30) ∧
    (notificationBinding.expected improper received notified = .negated ↔
      improper = .negated ∨
        ¬ (received ≤ notified ∧ notified ≤ received + 30)) ∧
    (notificationBinding.expected improper received notified = .undetermined ↔
      improper = .undetermined ∧ received ≤ notified ∧
        notified ≤ received + 30) := by
  cases improper <;>
    by_cases h : received ≤ notified ∧ notified ≤ received + 30 <;>
    simp [notificationBinding, notificationTimely, FactStatus.and, FactStatus.ofBool, h]

/-! ### 第26条第2款第二句重新审查期限候选 -/

@[legal_model] structure RereviewTiming where
  notifiedDay : Nat
  completedDay : Nat

/-- 候选一：条文未设重新审查期限，只要求通知后完成审查，无完成上限。 -/
@[legal_model] def rereviewNoDeadlineCandidate : Candidate RereviewTiming where
  id := "cpa-26p2s2-rereview-no-deadline"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《注册会计师法》第26条第2款第二句未规定重新审查期限的文本状态"
             effectiveDate := some 20140831
             scopeNote := "按条文仅规定通知义务、未规定重审期限理解；并非认定立法缺陷。待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun t => t.notifiedDay ≤ t.completedDay

/-- 候选二：参照初次审批和通知的三十日期间，重审应自通知起三十日内完成。 -/
@[legal_model] def rereviewCapThirtyCandidate : Candidate RereviewTiming where
  id := "cpa-26p2s2-rereview-thirty-days"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《注册会计师法》第26条第1款、第2款第二句三十日期间的同条类推假设"
             effectiveDate := some 20140831
             scopeNote := "以初次审批、通知均为三十日为由类推重审三十日；条文未明定。待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun t => t.notifiedDay ≤ t.completedDay ∧ t.completedDay ≤ t.notifiedDay + 30

/-- 候选三：参照本法第四十一条第二款六十日复议决定期限，重审六十日内完成。 -/
@[legal_model] def rereviewCapSixtyCandidate : Candidate RereviewTiming where
  id := "cpa-26p2s2-rereview-sixty-days"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.systematic, .custom "参照同法复议期限"]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《注册会计师法》第41条第2款六十日期限的参照假设"
             effectiveDate := some 20140831
             scopeNote := "仅系参照同法复议期限的候选假设，并非第26条明文或有权解释。待法学复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun t => t.notifiedDay ≤ t.completedDay ∧ t.completedDay ≤ t.notifiedDay + 60

@[legal_model] def rereviewTimingCandidates (_ : RereviewTiming) : List (Candidate RereviewTiming) :=
  [rereviewNoDeadlineCandidate, rereviewCapThirtyCandidate, rereviewCapSixtyCandidate]

@[legal_model] def rereviewTimingBinding :
    LegalModel (RereviewTiming → List (Candidate RereviewTiming)) :=
  ⟨{ source := art26p2s2
     methods := [.literal, .systematic]
     supporting := [⟨art26p1, .relatedProvision, "初审三十日决定期限；仅作类推候选参照，不当然适用于重审。"⟩,
                    ⟨art41p2, .relatedProvision, "复议六十日期限；仅作参照候选，并非第26条重审期限。"⟩]
     conclusion := "第26条第2款第二句只规定三十日内通知原审批机关重新审查，未规定重新审查完成期限；文本沉默、类推三十日、参照六十日三种候选在通知后第31至60日之间及第60日之后产生不同结果。"
     scopeNote := "仅比较重审完成时间，不把候选解释当作现行规则；重新审查是否必须完成、逾期的实体后果及规章补充另待法学复核。"
     assumptions := ["通知日为第0日；候选期限含末日本数。"]
     externalFacts := ["通知原审批机关日期、重新审查完成日期及是否存在配套规章补充。"] },
   rereviewTimingCandidates⟩

/-- 三种重新审查期限候选均未核验且不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem rereview_candidates_unverified :
    (rereviewTimingBinding.expected ⟨0, 0⟩).map (·.status) =
        [.unverified, .unverified, .unverified] ∧
    (rereviewTimingBinding.expected ⟨0, 0⟩).all (fun c => !c.isCurrent) = true := by
  simp [rereviewTimingBinding, rereviewTimingCandidates, rereviewNoDeadlineCandidate,
    rereviewCapThirtyCandidate, rereviewCapSixtyCandidate, Candidate.isCurrent,
    CandidateStatus.inCurrentRuleSet]

/-- 在无期限候选下，通知后任意迟延完成均可；这显性呈现条文未设重审上限，而非认定缺陷。防误报；不作为缺陷入库；待法学复核。 -/
theorem rereview_no_cap_arbitrary (notified extra : Nat) :
    rereviewNoDeadlineCandidate.holds ⟨notified, notified + extra⟩ := by
  simp [rereviewNoDeadlineCandidate]

/-- 三十日与六十日候选的端点边界。防误报；不作为缺陷入库；待法学复核。 -/
theorem rereview_cap_boundaries (n : Nat) :
    rereviewCapThirtyCandidate.holds ⟨n, n + 30⟩ ∧
    ¬ rereviewCapThirtyCandidate.holds ⟨n, n + 31⟩ ∧
    rereviewCapSixtyCandidate.holds ⟨n, n + 60⟩ ∧
    ¬ rereviewCapSixtyCandidate.holds ⟨n, n + 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rereviewCapThirtyCandidate]
  · simp [rereviewCapThirtyCandidate]
  · simp [rereviewCapSixtyCandidate]
  · simp [rereviewCapSixtyCandidate]

/-- 同一通知日下，第100日完成在无期限候选通过而在三十日候选不通过；第40日完成在三十日候选不通过而在六十日候选通过。防误报；不作为缺陷入库；待法学复核。 -/
theorem rereview_timing_split :
    DisagreeOn (fun _ : RereviewTiming => True)
      rereviewNoDeadlineCandidate.holds rereviewCapThirtyCandidate.holds ∧
    DisagreeOn (fun _ : RereviewTiming => True)
      rereviewCapThirtyCandidate.holds rereviewCapSixtyCandidate.holds := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨0, 100⟩, trivial, Or.inl ⟨?_, ?_⟩⟩
    · simp [rereviewNoDeadlineCandidate]
    · simp [rereviewCapThirtyCandidate]
  · refine ⟨⟨0, 40⟩, trivial, Or.inr ⟨?_, ?_⟩⟩
    · simp [rereviewCapSixtyCandidate]
    · simp [rereviewCapThirtyCandidate]

/-! ### 第26条第2款第二句重新审查期间原批准效力候选 -/

@[legal_model] structure ReviewEffectCase where
  approvalGranted : FactStatus
  reviewPending : FactStatus
  revoked : FactStatus

/-- 候选：重新审查期间不当然停止原批准效力，除已撤销外仍有效。 -/
@[legal_model] def approvalContinuesCandidate : Candidate ReviewEffectCase where
  id := "cpa-26p2s2-approval-continues-pending"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.literal, .systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第26条第2款第二句未规定重新审查期间原批准停止效力的候选理解"
             effectiveDate := some 20140831
             scopeNote := "无停止效力明文时不推定停止；非有权解释，待法学复核候选。" }
  status := .unverified
  applies := fun c => c.reviewPending = .established
  holds := fun c => c.approvalGranted = .established ∧ c.revoked = .negated

/-- 候选：通知重新审查即暂停原批准效力，待重审结论再定。 -/
@[legal_model] def approvalSuspendedCandidate : Candidate ReviewEffectCase where
  id := "cpa-26p2s2-approval-suspended-pending"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "备案纠错期间暂停原批准效力的候选假设"
             effectiveDate := some 20140831
             scopeNote := "基于纠错目的推定重审期间暂停效力；条文未明定，待法学复核候选。" }
  status := .unverified
  applies := fun c => c.reviewPending = .established
  holds := fun c =>
    c.approvalGranted = .established ∧ c.reviewPending = .negated ∧ c.revoked = .negated

@[legal_model] def reviewEffectCandidates (_ : ReviewEffectCase) : List (Candidate ReviewEffectCase) :=
  [approvalContinuesCandidate, approvalSuspendedCandidate]

@[legal_model] def reviewEffectBinding :
    LegalModel (ReviewEffectCase → List (Candidate ReviewEffectCase)) :=
  ⟨{ source := art26p2s2
     methods := [.literal, .systematic]
     supporting := [⟨art25, .relatedProvision, "第25条规定设立批准；第26条未规定重审期间原批准效力。"⟩]
     conclusion := "第26条第2款第二句未规定通知重新审查后、重审完成前原批准是否继续有效；继续有效与暂停效力两种候选对同一待审案件给出相反结果。"
     scopeNote := "仅并列呈现效力候选，不推断自动撤销、临时执业许可或对第三人效力。"
     assumptions := ["是否批准、是否处于重新审查、是否已被有权机关撤销均作为外部事实核定。"]
     externalFacts := ["原批准事实、重新审查是否尚在进行、是否另有撤销或暂停决定。"] },
   reviewEffectCandidates⟩

/-- 两种审查期间效力候选均未核验且不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem review_effect_unverified :
    (reviewEffectBinding.expected ⟨.established, .established, .negated⟩).map (·.status) =
        [.unverified, .unverified] ∧
    (reviewEffectBinding.expected ⟨.established, .established, .negated⟩).all
        (fun c => !c.isCurrent) = true := by
  simp [reviewEffectBinding, reviewEffectCandidates, approvalContinuesCandidate,
    approvalSuspendedCandidate, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

/-- 同一已批准且重审待决、未撤销事实下，继续有效候选成立而暂停候选不成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem review_effect_split :
    DisagreeOn (fun c : ReviewEffectCase => c.reviewPending = .established)
      approvalContinuesCandidate.holds approvalSuspendedCandidate.holds := by
  refine ⟨⟨.established, .established, .negated⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [approvalContinuesCandidate]
  · simp [approvalSuspendedCandidate]

/-! ### 第26条第2款第二句逾期通知后果候选 -/

@[legal_model] structure LateNoticeCase where
  approvalGranted : FactStatus
  noticeSent : FactStatus
  noticeLate : FactStatus

/-- 候选：逾期通知不使通知失效，原批准仍进入重新审查。 -/
@[legal_model] def lateNoticeStillRequiresCandidate : Candidate LateNoticeCase where
  id := "cpa-26p2s2-late-notice-still-requires"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "第26条第2款第二句未规定逾期通知无效后果的文本候选"
             effectiveDate := some 20140831
             scopeNote := "仅规定应当三十日内通知，未明定逾期通知无效；此读法不当然排除逾期违法评价。待法学复核候选。" }
  status := .unverified
  applies := fun c => c.noticeSent = .established
  holds := fun c => FactStatus.all [c.approvalGranted, c.noticeSent] = .established

/-- 候选：通知超过三十日的，原批准不再进入重新审查，纠错程序终止。 -/
@[legal_model] def lateNoticeEndsDutyCandidate : Candidate LateNoticeCase where
  id := "cpa-26p2s2-late-notice-ends-duty"
  provisionId := "cn_05_017:2014-08-31:26.2"
  methods := [.systematic, .custom "期限失权假设"]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以三十日期限届满产生失权效果的候选假设"
             effectiveDate := some 20140831
             scopeNote := "条文未明定逾期后果；本候选仅为待核证假设，非现行规则。待法学复核。" }
  status := .unverified
  applies := fun c => c.noticeSent = .established
  holds := fun c =>
    FactStatus.all [c.approvalGranted, c.noticeSent, c.noticeLate.not] = .established

@[legal_model] def lateNoticeCandidates (_ : LateNoticeCase) : List (Candidate LateNoticeCase) :=
  [lateNoticeStillRequiresCandidate, lateNoticeEndsDutyCandidate]

@[legal_model] def lateNoticeBinding :
    LegalModel (LateNoticeCase → List (Candidate LateNoticeCase)) :=
  ⟨{ source := art26p2s2
     methods := [.literal, .systematic]
     supporting := [⟨art26p1, .relatedProvision, "初审三十日决定期限；不当然提供逾期通知的失权规则。"⟩]
     conclusion := "第26条第2款第二句未规定国务院财政部门超过三十日通知的后果；逾期通知是否仍触发重新审查，两种候选在同一逾期通知事实下相反。"
     scopeNote := "仅并列逾期通知后果候选；不判断逾期通知的行政责任、补正、撤销或第三人信赖保护。"
     assumptions := ["通知已实际发出但超过三十日；批准有效及逾期事实均为外部核定。"]
     externalFacts := ["原批准事实、通知是否发出、通知是否超过收到备案报告后三十日。"] },
   lateNoticeCandidates⟩

/-- 逾期通知两种后果候选均未核验且不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem late_notice_candidates_unverified :
    (lateNoticeBinding.expected ⟨.established, .established, .established⟩).map (·.status) =
        [.unverified, .unverified] ∧
    (lateNoticeBinding.expected ⟨.established, .established, .established⟩).all
        (fun c => !c.isCurrent) = true := by
  simp [lateNoticeBinding, lateNoticeCandidates, lateNoticeStillRequiresCandidate,
    lateNoticeEndsDutyCandidate, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

/-- 同一已批准且逾期通知事实下，两候选对是否仍需重新审查给出相反结果。防误报；不作为缺陷入库；待法学复核。 -/
theorem late_notice_split :
    DisagreeOn (fun c : LateNoticeCase => c.noticeSent = .established)
      lateNoticeStillRequiresCandidate.holds lateNoticeEndsDutyCandidate.holds := by
  refine ⟨⟨.established, .established, .established⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [lateNoticeStillRequiresCandidate, FactStatus.all, FactStatus.and]
  · simp [lateNoticeEndsDutyCandidate, FactStatus.all, FactStatus.and, FactStatus.not]

/-- 及时通知时两种候选均认为应继续重新审查，只在逾期事实上有别。防误报；不作为缺陷入库；待法学复核。 -/
theorem late_notice_timely_agree :
    lateNoticeStillRequiresCandidate.holds ⟨.established, .established, .negated⟩ ∧
    lateNoticeEndsDutyCandidate.holds ⟨.established, .established, .negated⟩ := by
  simp [lateNoticeStillRequiresCandidate, lateNoticeEndsDutyCandidate,
    FactStatus.all, FactStatus.and, FactStatus.not]

/-! ## 第27条：分支机构批准 -/

@[legal_source] def art27 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 27, "1"⟩
  quotation := "会计师事务所设立分支机构，须经分支机构所在地的省、自治区、直辖市人民政府财政部门批准。"

@[legal_model] def branchApproval (isBranch localProvincialApproval : FactStatus) : FactStatus :=
  isBranch.and localProvincialApproval

@[legal_model] def art27Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27
     methods := [.literal]
     conclusion := "设立分支机构须经分支机构所在地省级人民政府财政部门批准；所在地与机关层级分别核定。"
     scopeNote := "不判断分支机构实体条件、跨地审批冲突或未批准设立后果。"
     externalFacts := ["是否设立分支机构、批准机关是否为分支机构所在地省级人民政府财政部门。"] },
   branchApproval⟩

/-- 分支机构批准条件的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem branch_approval_iff (b a : FactStatus) :
    art27Binding.expected b a = .established ↔
      b = .established ∧ a = .established := by
  simp [art27Binding, branchApproval, FactStatus.and_eq_established_iff]

/-! ## 第39、40条：一倍至五倍罚款与行政、刑事责任 -/

@[legal_source] def art39p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 39, "1"⟩
  quotation := "会计师事务所违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款；情节严重的，并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。"

@[legal_source] def art39p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 39, "2"⟩
  quotation := "注册会计师违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告；情节严重的，可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。"

@[legal_source] def art39p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 39, "3"⟩
  quotation := "会计师事务所、注册会计师违反本法第二十条、第二十一条的规定，故意出具虚假的审计报告、验资报告，构成犯罪的，依法追究刑事责任。"

@[legal_source] def art40 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_017", "2014-08-31", 40, "1"⟩
  quotation := "对未经批准承办本法第十四条规定的注册会计师业务的单位，由省级以上人民政府财政部门责令其停止违法活动，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款。"

/-- 违法所得一倍以上五倍以下，以非负整数分精确核验；一倍和五倍均含本数。 -/
@[legal_model] def fineBand (gains amount : Nat) : FactStatus :=
  FactStatus.ofBool (decide (gains ≤ amount ∧ amount ≤ 5 * gains))

@[legal_model] def fineBandBinding : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art39p1
     methods := [.literal]
     conclusion := "以违法所得为基数，一倍以上五倍以下；一倍和五倍均含本数，零基数仅零额落入区间。"
     scopeNote := "仅核验拟罚款额与已核定违法所得的倍数区间，不判断是否并处罚款、违法所得范围或情节严重的停业吊销。"
     assumptions := ["违法所得和拟罚款额均以非负整数分计。", "“可以并处”表示罚款为裁量项，不把未处罚款编码为零元罚款。"]
     externalFacts := ["经核定的违法所得金额及是否决定并处罚款。"] },
   fineBand⟩

/-- 第39条第1款：违法行为触发警告、没收违法所得；情节严重是暂停业务或撤销的附加条件。 -/
@[legal_model] def firmSanction (violated serious : FactStatus) : FactStatus × FactStatus :=
  (violated, violated.and serious)

@[legal_model] def art39p1Binding :
    LegalModel (FactStatus → FactStatus → Nat → Nat → (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := art39p1
     methods := [.literal, .systematic]
     conclusion := "会计师事务所违反第20、21条，由省级以上财政部门给予警告、没收违法所得，并可处违法所得一倍以上五倍以下罚款；情节严重另可暂停经营业务或撤销。"
     scopeNote := "仅核对处罚触发条件与倍数区间；不判断机关级别事实、并罚裁量、违法所得计算及停业吊销期限。"
     assumptions := ["罚款金额以非负整数分计；“可以并处”不强制罚款。"]
     externalFacts := ["是否违反第20或21条、情节是否严重、违法所得金额、拟罚款额及机关是否省级以上财政部门。"] },
   fun violated serious gains amount => (firmSanction violated serious, fineBand gains amount)⟩

/-- 第39条第2款：注册会计师违反第20、21条给予警告，情节严重可暂停执业或吊销证书。 -/
@[legal_model] def cpaSanction (violated serious : FactStatus) : FactStatus × FactStatus :=
  (violated, violated.and serious)

@[legal_model] def art39p2Binding : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art39p2
     methods := [.literal, .systematic]
     supporting := [⟨art21p3, .relatedProvision, "第21条应知条款候选影响第39条违反前提，候选分歧不改写处罚阈值。"⟩]
     conclusion := "注册会计师违反第20、21条由省级以上财政部门警告；情节严重可暂停执业或吊销证书。"
     scopeNote := "仅核对警告与严重情节附加措施的触发条件；不判断处罚裁量、程序及机关层级。"
     externalFacts := ["注册会计师是否违反第20或21条、情节是否严重。"] },
   cpaSanction⟩

/-- 第39条第3款：违反第20、21条且故意出具虚假报告并构成犯罪才转致刑事责任。 -/
@[legal_model] def criminalReference
    (violated intentionalFalse crime : FactStatus) : FactStatus :=
  FactStatus.all [violated, intentionalFalse, crime]

@[legal_model] def art39p3Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art39p3
     methods := [.literal]
     conclusion := "会计师事务所或注册会计师违反第20、21条，故意出具虚假审计报告或验资报告且构成犯罪的，依法追究刑事责任；三项条件须同时成立。"
     scopeNote := "不判断罪名、故意内容或刑事程序，不把一般过失不实报告等同于故意虚假。"
     externalFacts := ["违反第20或21条、故意出具虚假报告、构成犯罪。"] },
   criminalReference⟩

/-- 第40条：未经批准承办第14条注册会计师业务的单位，责令停止、没收违法所得并可处倍数罚款。 -/
@[legal_model] def unapprovedUnitViolation
    (unit unapproved engagedArt14 : FactStatus) : FactStatus :=
  FactStatus.all [unit, unapproved, engagedArt14]

@[legal_model] def art40Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := art40
     methods := [.literal, .systematic]
     supporting := [⟨art14p1, .relatedProvision, "第14条第1款列明四类审计业务，本模块已完整引用并逐项建模。"⟩]
     conclusion := "单位未经批准承办第14条规定注册会计师业务的，由省级以上财政部门责令停止违法活动、没收违法所得，并可处违法所得一倍以上五倍以下罚款。"
     scopeNote := "仅核对单位身份、未经批准、承办第14条业务三项前提及罚款倍数；不判断违法所得计算、机关级别事实与裁量。"
     assumptions := ["罚款金额以非负整数分计；第14条第1款业务逐项范围作为外部事实核定。"]
     externalFacts := ["单位身份、是否未经批准、是否承办第14条规定业务、违法所得及拟罚款额。"] },
   fun unit unapproved engaged gains amount =>
     (unapprovedUnitViolation unit unapproved engaged, fineBand gains amount)⟩

/-- 罚款倍数区间的充要刻画。防误报；不作为缺陷入库；待法学复核。 -/
theorem fineBand_iff (g n : Nat) :
    fineBandBinding.expected g n = .established ↔ g ≤ n ∧ n ≤ 5 * g := by
  change fineBand g n = .established ↔ g ≤ n ∧ n ≤ 5 * g
  unfold fineBand
  by_cases h : g ≤ n ∧ n ≤ 5 * g
  · simp [h, FactStatus.ofBool]
  · simp [h, FactStatus.ofBool]

/-- 一倍、五倍含本数；五倍加一分越界；正基数下少一分越界；零基数仅零额落入区间。防误报；不作为缺陷入库；待法学复核。 -/
theorem fineBand_boundaries (g : Nat) :
    fineBandBinding.expected g g = .established ∧
    fineBandBinding.expected g (5 * g) = .established ∧
    fineBandBinding.expected g (5 * g + 1) = .negated ∧
    (0 < g → fineBandBinding.expected g (g - 1) = .negated) ∧
    (fineBandBinding.expected 0 g = .established ↔ g = 0) := by
  change fineBand g g = .established ∧
    fineBand g (5 * g) = .established ∧
    fineBand g (5 * g + 1) = .negated ∧
    (0 < g → fineBand g (g - 1) = .negated) ∧
    (fineBand 0 g = .established ↔ g = 0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (fineBand_iff g g).mpr (by omega)
  · exact (fineBand_iff g (5 * g)).mpr (by omega)
  · have hnot : ¬ (g ≤ 5 * g + 1 ∧ 5 * g + 1 ≤ 5 * g) := by omega
    unfold fineBand
    have hdec : decide (g ≤ 5 * g + 1 ∧ 5 * g + 1 ≤ 5 * g) = false :=
      decide_eq_false hnot
    rw [hdec]
    rfl
  · intro _hpos
    have hnot : ¬ (g ≤ g - 1 ∧ g - 1 ≤ 5 * g) := by omega
    unfold fineBand
    have hdec : decide (g ≤ g - 1 ∧ g - 1 ≤ 5 * g) = false :=
      decide_eq_false hnot
    rw [hdec]
    rfl
  · constructor
    · intro h
      by_cases hg : g = 0
      · exact hg
      · exfalso
        have _hgpos : 0 < g := Nat.pos_of_ne_zero hg
        have hnot : ¬ (0 ≤ g ∧ g ≤ 5 * 0) := by omega
        have hdec : decide (0 ≤ g ∧ g ≤ 5 * 0) = false := decide_eq_false hnot
        unfold fineBand at h
        rw [hdec] at h
        simp [FactStatus.ofBool] at h
    · intro hg
      rw [hg]
      unfold fineBand
      decide

/-- 第39条第1款行政责任与罚款区间。防误报；不作为缺陷入库；待法学复核。 -/
theorem firm_sanction_iff (v s : FactStatus) (g n : Nat) :
    ((art39p1Binding.expected v s g n).1.1 = .established ↔ v = .established) ∧
    ((art39p1Binding.expected v s g n).1.2 = .established ↔
      v = .established ∧ s = .established) ∧
    ((art39p1Binding.expected v s g n).2 = .established ↔ g ≤ n ∧ n ≤ 5 * g) := by
  change (v = .established ↔ v = .established) ∧
    ((v.and s) = .established ↔ v = .established ∧ s = .established) ∧
    (fineBand g n = .established ↔ g ≤ n ∧ n ≤ 5 * g)
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [FactStatus.and_eq_established_iff]
  · exact fineBand_iff g n

/-- 第39条第2款注册会计师责任条件。防误报；不作为缺陷入库；待法学复核。 -/
theorem cpa_sanction_iff (v s : FactStatus) :
    ((art39p2Binding.expected v s).1 = .established ↔ v = .established) ∧
    ((art39p2Binding.expected v s).2 = .established ↔
      v = .established ∧ s = .established) := by
  change (v = .established ↔ v = .established) ∧
    ((v.and s) = .established ↔ v = .established ∧ s = .established)
  constructor
  · simp
  · simp [FactStatus.and_eq_established_iff]

/-- 第39条第3款刑事责任转致三要件。防误报；不作为缺陷入库；待法学复核。 -/
theorem criminal_reference_iff (v i c : FactStatus) :
    art39p3Binding.expected v i c = .established ↔
      v = .established ∧ i = .established ∧ c = .established := by
  simp [art39p3Binding, criminalReference, FactStatus.all_eq_established_iff]

/-- 第40条违法前提与罚款区间。防误报；不作为缺陷入库；待法学复核。 -/
theorem unapproved_unit_iff (u a e : FactStatus) (g n : Nat) :
    ((art40Binding.expected u a e g n).1 = .established ↔
      u = .established ∧ a = .established ∧ e = .established) ∧
    ((art40Binding.expected u a e g n).2 = .established ↔ g ≤ n ∧ n ≤ 5 * g) := by
  change (FactStatus.all [u, a, e] = .established ↔
      u = .established ∧ a = .established ∧ e = .established) ∧
    (fineBand g n = .established ↔ g ≤ n ∧ n ≤ 5 * g)
  refine ⟨?_, ?_⟩
  · simp [FactStatus.all_eq_established_iff]
  · exact fineBand_iff g n

/-! ## 合成回归 -/

/-- 合成对照：第21条字面说、体系说、第1款说与全部前款说在不同事实上分别翻转。 -/
example :
    let c1 : ClientActCase := ⟨.negated, .established, .negated, .established⟩
    let c2 : ClientActCase := ⟨.established, .negated, .negated, .established⟩
    article21LiteralCandidate.holds c1 = False ∧
    article21UnderlyingCandidate.holds c1 = True ∧
    article21FirstParagraphCandidate.holds c1 = False ∧
    article21AllPriorCandidate.holds c1 = True ∧
    article21FirstParagraphCandidate.holds c2 = True ∧
    article21UnderlyingCandidate.holds c2 = False ∧
    article21AllPriorCandidate.holds c2 = True := by
  simp [article21LiteralCandidate, article21UnderlyingCandidate,
    article21FirstParagraphCandidate, article21AllPriorCandidate, FactStatus.all,
    FactStatus.and, FactStatus.or]

/-- 合成对照：通知后第30日、第31日及第100日完成重审在三种候选下的结果。 -/
example :
    rereviewCapThirtyCandidate.holds ⟨0, 30⟩ ∧
    ¬ rereviewCapThirtyCandidate.holds ⟨0, 31⟩ ∧
    rereviewCapSixtyCandidate.holds ⟨0, 60⟩ ∧
    ¬ rereviewCapSixtyCandidate.holds ⟨0, 61⟩ ∧
    rereviewNoDeadlineCandidate.holds ⟨0, 100⟩ := by
  simp [rereviewNoDeadlineCandidate, rereviewCapThirtyCandidate, rereviewCapSixtyCandidate]

/-- 合成复验：第26条第1款取收件日10与20两个不同起点，期内点落入闭区间，收件前及第31日越界。 -/
example :
    decisionBinding.expected 10 11 ∧
    decisionBinding.expected 10 40 ∧
    ¬ decisionBinding.expected 10 41 ∧
    ¬ decisionBinding.expected 10 9 ∧
    decisionBinding.expected 20 25 ∧
    ¬ decisionBinding.expected 20 51 := by
  simp [decisionBinding, decisionTimely]

/-- 合成复验：第26条第2款第二句按批准不当三态分列，取不同起点的期内点与越界点复验。 -/
example :
    notificationBinding.expected .established 10 11 = .established ∧
    notificationBinding.expected .established 10 40 = .established ∧
    notificationBinding.expected .established 10 41 = .negated ∧
    notificationBinding.expected .negated 10 11 = .negated ∧
    notificationBinding.expected .negated 10 41 = .negated ∧
    notificationBinding.expected .undetermined 10 11 = .undetermined ∧
    notificationBinding.expected .undetermined 10 41 = .negated ∧
    notificationBinding.expected .established 20 25 = .established := by
  simp [notificationBinding, notificationTimely, FactStatus.and, FactStatus.ofBool]

/-- 合成对照：违法所得100分时，100分、500分可罚，501分及99分越界；零违法所得仅零额在区间内。 -/
example :
    fineBand 100 100 = .established ∧
    fineBand 100 500 = .established ∧
    fineBand 100 501 = .negated ∧
    fineBand 100 99 = .negated ∧
    fineBand 0 0 = .established ∧
    fineBand 0 1 = .negated := by decide

/-- 合成对照：未批准承办案件与情节严重、故意虚假、犯罪分别独立核验。 -/
example :
    (art40Binding.expected .established .established .established 100 500).2 = .established ∧
    (art40Binding.expected .established .established .established 100 501).2 = .negated ∧
    art39p3Binding.expected .established .established .undetermined = .undetermined ∧
    (art39p2Binding.expected .established .negated).2 = .negated := by decide

/-- 合成对照：合伙所未提交第（六）项出资证明仍材料齐备；有限责任所同样材料则不齐备。 -/
example :
    filingDocumentsComplete
      { document1 := .established, document2 := .established, document3 := .established,
        document4 := .established, document5 := .established, document6 := .negated,
        document7 := .established, limitedLiability := .negated } = .established ∧
    filingDocumentsComplete
      { document1 := .established, document2 := .established, document3 := .established,
        document4 := .established, document5 := .established, document6 := .negated,
        document7 := .established, limitedLiability := .established } = .negated ∧
    filingDocumentsComplete
      { document1 := .established, document2 := .established, document3 := .established,
        document4 := .established, document5 := .established, document6 := .negated,
        document7 := .established, limitedLiability := .undetermined } = .undetermined := by decide

end CnLaw.Semantics.Economic.CertifiedPublicAccountant
