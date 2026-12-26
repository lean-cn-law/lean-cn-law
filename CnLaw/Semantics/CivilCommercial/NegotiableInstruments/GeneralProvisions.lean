import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国票据法》第2—16条 · 票据总则
1995-05-10 通过，2004-08-28 修正并施行，主席令第二十二号，共110条。
官方全文与仓库固定镜像 CnLawNational.N.CivilCommercial.S009（s_2—s_16）逐字核对。

本模块按同一境内普通纸质票据的单次行为或单次争议取证，覆盖第2条至第16条。
第1条立法目的、第3条原则性宣示、第4条第4款与第5款及第13条第3款的术语定义
不作独立语义模型，仅在相关模型的 scopeNote 中限定含义；第17条时效与第18条
利益返还请求权已由 BillDates 模块覆盖。所有未核实事实用 FactStatus 三值表示，
「不得」类禁止规范以被禁止事实成立为触发，不用 .not 倒置；范围外保持未定。
-/

namespace CnLaw.Semantics.NegotiableInstruments.GeneralProvisions
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的确证条件，无部门法含义"]
private theorem or_established_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "只展开三值合取的确证条件，无部门法含义"]
private theorem and_established_iff (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "只展开三值合取的否定条件，无部门法含义"]
private theorem and_negated_iff (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

/-- 先核地域连接点，再确认本法适用；境内范围外保留未定，不编码排除。 -/
@[legal_model] def art2Scope : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 2) "1"
       "在中华人民共和国境内的票据活动，适用本法。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内的票据活动适用本法；是否境内未核实则保留待核。"
     scopeNote := "仅判断本法的地域适用门槛。境外行为是否适用涉外章第94条以下另核，不由此推定排除。"
     externalFacts := ["本次票据活动是否发生在中华人民共和国境内。"] },
   fun inChina => if inChina = .established then .established else .undetermined⟩

theorem art2_scope_established : art2Scope.expected .established = .established := by decide
theorem art2_scope_outside_undetermined (x : FactStatus) (h : x ≠ .established) :
    art2Scope.expected x = .undetermined := by
  simp [art2Scope, h]

/-- 本法所称票据的三类法定列举，逐类独立核实。 -/
@[legal_model] def art2Kinds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 2) "2"
       "本法所称票据，是指汇票、本票和支票。"
     methods := [.literal]
     conclusion := "汇票、本票、支票任一成立即属本法所称票据；三类均否定时不属该定义范围。"
     scopeNote := "只核第2条第2款的封闭定义，不处理电子商业汇票等具体凭证资格或域外票据定性。"
     externalFacts := ["涉案凭证是否为汇票、本票或支票及其法定记载是否齐备。"] },
   fun draft note cheque => (draft.or note).or cheque⟩

theorem art2_kinds_iff (d n c : FactStatus) :
    art2Kinds.expected d n c = .established ↔
      d = .established ∨ n = .established ∨ c = .established := by
  cases d <;> cases n <;> cases c <;> decide

theorem art2_kinds_none (d n c : FactStatus) :
    art2Kinds.expected d n c = .negated ↔
      d = .negated ∧ n = .negated ∧ c = .negated := by
  cases d <;> cases n <;> cases c <;> decide

/-- 出票人签章与按记载承担责任，两项法定要件合取锁死。 -/
@[legal_model] def art4Issuer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 4) "1"
       "票据出票人制作票据，应当按照法定条件在票据上签章，并按照所记载的事项承担票据责任。"
     methods := [.literal, .systematic]
     conclusion := "出票人按法定条件签章且按票据记载承担票据责任；任一要件否定则本款责任不成立。"
     scopeNote := "仅核出票人的签章条件与记载责任，不替代第22条出票绝对应记载事项或其他票据债务人责任。"
     externalFacts := ["出票人是否按法定条件签章、票据记载内容及其真实有效性。"] },
   fun lawfulSign recorded => lawfulSign.and recorded⟩

theorem art4_issuer_iff (s r : FactStatus) :
    art4Issuer.expected s r = .established ↔ s = .established ∧ r = .established :=
  and_established_iff _ _

theorem art4_issuer_negated_iff (s r : FactStatus) :
    art4Issuer.expected s r = .negated ↔ s = .negated ∨ r = .negated :=
  and_negated_iff _ _

/-- 持票人行使权利须按法定程序签章并出示票据。 -/
@[legal_model] def art4Holder : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 4) "2"
       "持票人行使票据权利，应当按照法定程序在票据上签章，并出示票据。"
     methods := [.literal]
     conclusion := "按法定程序签章并出示票据两项齐备，持票人本款形式要件成立。"
     scopeNote := "仅核行使权利时的形式要件；付款请求权与追索权的实体成立另查第53条以下与第61条以下。"
     externalFacts := ["持票人是否按法定程序签章、是否向债务人出示票据。"] },
   fun procedureSign presented => procedureSign.and presented⟩

theorem art4_holder_iff (s p : FactStatus) :
    art4Holder.expected s p = .established ↔ s = .established ∧ p = .established :=
  and_established_iff _ _

/-- 第5条第1款：委托代理的裁量授权与表明代理关系的羁束义务分列。 -/
@[legal_model] def art5Delegation :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 5) "1"
       "票据当事人可以委托其代理人在票据上签章，并应当在票据上表明其代理关系。"
     methods := [.literal, .systematic]
     conclusion := "委托代理属裁量授权；已委托时必须在票据上表明代理关系，两项分别取证。"
     scopeNote := "第一分量为是否成立委托授权，第二分量为委托成立后的表明义务；未委托时第二分量保持未定，不编码禁止。"
     externalFacts := ["票据当事人是否委托代理人在票据上签章、票据上是否表明代理关系。"] },
   fun entrusted shown =>
     (if entrusted = .established then .established else .undetermined,
      if entrusted = .established then shown else .undetermined)⟩

theorem art5_delegation_discretion (e s : FactStatus) :
    (art5Delegation.expected e s).1 = .established ↔ e = .established := by
  cases e <;> cases s <;> decide

theorem art5_delegation_pending (e s : FactStatus) (h : e ≠ .established) :
    (art5Delegation.expected e s).1 = .undetermined := by
  simp [art5Delegation, h]

theorem art5_indication_gate (e s : FactStatus) (h : e ≠ .established) :
    (art5Delegation.expected e s).2 = .undetermined := by
  simp [art5Delegation, h]

theorem art5_indication_duty (s : FactStatus) :
    (art5Delegation.expected .established s).2 = s := by
  cases s <;> decide

/-- 第5条第2款：无权代理与越权代理各自的责任主体与责任范围分列。 -/
@[legal_model] def art5Unauthorized :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 5) "2"
       "没有代理权而以代理人名义在票据上签章的，应当由签章人承担票据责任；代理人超越代理权限的，应当就其超越权限的部分承担票据责任。"
     methods := [.literal, .systematic]
     conclusion := "无代理权而以代理人名义签章时由签章人承担票据责任；越权时仅就超越权限部分负责。"
     scopeNote := "第一分量限完全无代理权情形，第二分量限有代理权但超越权限情形；责任范围与代理权边界由外部核定，不互推。"
     externalFacts := ["是否无代理权、是否以代理人名义签章、签章人身份、代理权限范围与超越部分。"] },
   fun noPower signedAsAgent =>
     (noPower.and signedAsAgent,
      if signedAsAgent = .established then noPower else .undetermined)⟩

theorem art5_unauthorized_iff (p s : FactStatus) :
    (art5Unauthorized.expected p s).1 = .established ↔ p = .established ∧ s = .established :=
  and_established_iff _ _

theorem art5_excess_gate (p s : FactStatus) (h : s ≠ .established) :
    (art5Unauthorized.expected p s).2 = .undetermined := by
  simp [art5Unauthorized, h]

/-- 第6条：无或限制民事行为能力人签章无效，其他签章效力独立核定。 -/
@[legal_model] def art6Incapacity :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 6) "1"
       "无民事行为能力人或者限制民事行为能力人在票据上签章的，其签章无效，但是不影响其他签章的效力。"
     methods := [.literal, .systematic]
     conclusion := "无或限制民事行为能力人本人签章无效；其他签章的效力不受该无效当然否定。"
     scopeNote := "第一分量只评价该行为能力欠缺者的签章；第二分量为其他签章的独立效力判断，不因第一分量成立而自动否定。"
     externalFacts := ["签章人民事行为能力状态、是否本人签章、其他签章人及其签章效力。"] },
   fun incapacity limited signed otherValid =>
     ((incapacity.or limited).and signed, otherValid)⟩

theorem art6_own_invalid_iff (i l s v : FactStatus) :
    (art6Incapacity.expected i l s v).1 = .established ↔
      (i = .established ∨ l = .established) ∧ s = .established := by
  simp only [art6Incapacity, and_established_iff, or_established_iff]

theorem art6_other_independent (i l s v : FactStatus) :
    (art6Incapacity.expected i l s v).2 = v := by
  simp [art6Incapacity]

/-- 第7条第1款：签名、盖章或签名加盖章的自然人签章形式。 -/
@[legal_model] def art7NaturalForm : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 7) "1"
       "票据上的签章，为签名、盖章或者签名加盖章。"
     methods := [.literal]
     conclusion := "签名或盖章至少具备其一即符合本款签章形式；签名加盖章为两者兼备。"
     scopeNote := "只核第7条第1款的签章形式，不代替第7条第2款单位签章与本名要求。"
     externalFacts := ["票据上是否有签名、是否有盖章。"] },
   fun sign stamp => sign.or stamp⟩

theorem art7_natural_iff (s g : FactStatus) :
    art7NaturalForm.expected s g = .established ↔ s = .established ∨ g = .established :=
  or_established_iff _ _

/-- 第7条第2款：法人及其他单位的双重签章要求。 -/
@[legal_model] def art7EntityForm :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 7) "2"
       "法人和其他使用票据的单位在票据上的签章，为该法人或者该单位的盖章加其法定代表人或者其授权的代理人的签章。"
     methods := [.literal, .systematic]
     conclusion := "单位盖章与法定代表人或授权代理人签章两项合取，缺一不符合单位签章要求。"
     scopeNote := "仅核单位签章组合；法定代表人身份与授权代理权限由外部核定。"
     externalFacts := ["单位是否盖章、法定代表人是否签章、是否有授权代理人及其签章。"] },
   fun entitySeal legalRep authorizedAgent =>
     entitySeal.and (legalRep.or authorizedAgent)⟩

theorem art7_entity_iff (e r a : FactStatus) :
    art7EntityForm.expected e r a = .established ↔
      e = .established ∧ (r = .established ∨ a = .established) := by
  simp only [art7EntityForm, and_established_iff, or_established_iff]

/-- 第7条第3款：签名须为当事人本名，由外部核实且范围外保持未定。 -/
@[legal_model] def art7RealName : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 7) "3"
       "在票据上的签名，应当为该当事人的本名。"
     methods := [.literal]
     conclusion := "签名是否符合当事人本名要求，须经外部核实后确定。"
     scopeNote := "本名与笔名、代签的认定不在模型内臆断；未核实时保持未定，不因第7条第1款形式成立而自动成立。"
     externalFacts := ["票据签名是否为该当事人的本名。"] },
   fun ownName => if ownName = .established then .established else .undetermined⟩

theorem art7_real_name_established : art7RealName.expected .established = .established := by decide
theorem art7_real_name_pending (x : FactStatus) (h : x ≠ .established) :
    art7RealName.expected x = .undetermined := by
  simp [art7RealName, h]

/-- 第8条：中文大写与数码同时记载且一致。 -/
@[legal_model] def art8Amount :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 8) "1"
       "票据金额以中文大写和数码同时记载，二者必须一致，二者不一致的，票据无效。"
     methods := [.literal, .systematic]
     conclusion := "大小写同时记载且一致时第8条效力条件成立；二者不一致时票据无效；记载或一致性未核实则待核。"
     scopeNote := "第一分量核记载齐备，第二分量仅就第8条核票据效力；其他无效事由另查第9条等条款。"
     externalFacts := ["中文大写金额记载、数码金额记载、二者金额是否一致。"] },
   fun upper numeric same =>
     (upper.and numeric,
      if (upper.and numeric) = .established then same else .undetermined)⟩

theorem art8_amount_complete_iff (u n s : FactStatus) :
    (art8Amount.expected u n s).1 = .established ↔ u = .established ∧ n = .established :=
  and_established_iff _ _

theorem art8_invalid_on_mismatch (s : FactStatus) :
    (art8Amount.expected .established .established s).2 = s := by
  cases s <;> decide

theorem art8_pending_when_incomplete (u n s : FactStatus) (h : u.and n ≠ .established) :
    (art8Amount.expected u n s).2 = .undetermined := by
  simp [art8Amount, h]

/-- 第9条第1款：记载事项须符合本法规定。 -/
@[legal_model] def art9Compliance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 9) "1"
       "票据上的记载事项必须符合本法的规定。"
     methods := [.literal]
     conclusion := "经核实各项记载符合本法规定时本款合规条件成立，其余状态保持待核。"
     scopeNote := "仅作合规门槛；具体绝对应记载事项与相对应记载事项的效力另查第22、23、75、84条。"
     externalFacts := ["票据各记载事项是否符合本法规定。"] },
   fun lawful => if lawful = .established then .established else .undetermined⟩

theorem art9_compliance_gate (x : FactStatus) (h : x ≠ .established) :
    art9Compliance.expected x = .undetermined := by
  simp [art9Compliance, h]

/-- 第9条第2款：三项核心记载不得更改，禁止成立恒等映射与票据效力分列。 -/
@[legal_model] def art9CoreAlteration :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 9) "2"
       "票据金额、日期、收款人名称不得更改，更改的票据无效。"
     methods := [.literal, .systematic]
     conclusion := "金额、日期、收款人名称任一被更改时，禁改规范触发且票据无效；未更改时本款效力否定不成立。"
     scopeNote := "第一分量为禁止规范触发（恒等传播，不误用 .not 倒置），第二分量为仅就本款而言的票据有效性。"
     externalFacts := ["票据金额、日期或收款人名称是否被更改。"] },
   fun altered => (altered, altered.not)⟩

theorem art9_prohibition_identity (a : FactStatus) :
    (art9CoreAlteration.expected a).1 = a := by
  cases a <;> decide

theorem art9_core_invalid_iff (a : FactStatus) :
    (art9CoreAlteration.expected a).2 = .negated ↔ a = .established := by
  cases a <;> decide

theorem art9_core_pending (a : FactStatus) (h : a = .undetermined) :
    (art9CoreAlteration.expected a).2 = .undetermined := by
  subst a
  decide

/-- 第9条第3款：其他记载事项由原记载人裁量更改，更改须签章证明。 -/
@[legal_model] def art9OtherAlteration :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 9) "3"
       "对票据上的其他记载事项，原记载人可以更改，更改时应当由原记载人签章证明。"
     methods := [.literal, .systematic]
     conclusion := "非核心记载事项由原记载人裁量更改；实际更改时须由原记载人签章证明。"
     scopeNote := "第一分量为授权条件（可以，非义务），第二分量为发生更改后的证明义务；未更改时第二分量保持未定。"
     externalFacts := ["是否属其他记载事项、是否原记载人、是否实际更改、原记载人是否签章证明。"] },
   fun otherItem orig altered proof =>
     (otherItem.and orig,
      if (otherItem.and orig).and altered = .established then proof else .undetermined)⟩

theorem art9_other_authorized_iff (o r a p : FactStatus) :
    (art9OtherAlteration.expected o r a p).1 = .established ↔
      o = .established ∧ r = .established :=
  and_established_iff _ _

theorem art9_other_proof_gate (o r a p : FactStatus) (h : (o.and r).and a ≠ .established) :
    (art9OtherAlteration.expected o r a p).2 = .undetermined := by
  simp [art9OtherAlteration, h]

theorem art9_other_proof_duty (p : FactStatus) :
    (art9OtherAlteration.expected .established .established .established p).2 = p := by
  cases p <;> decide

/-- 第10条第1款：诚实信用、真实交易关系与债权债务关系。 -/
@[legal_model] def art10GoodFaith :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 10) "1"
       "票据的签发、取得和转让，应当遵循诚实信用的原则，具有真实的交易关系和债权债务关系。"
     methods := [.literal, .systematic]
     conclusion := "诚实信用、真实交易关系与债权债务关系三项合取成立时本款基础关系要件满足。"
     scopeNote := "按条文「和」作合取建模；基础关系欠缺对票据权利的影响须结合第13条抗辩切断与相关司法解释另核，不由此直接推定票据无效。"
     externalFacts := ["是否遵循诚实信用、是否有真实交易关系、是否有债权债务关系。"] },
   fun goodFaith transaction debt => goodFaith.and (transaction.and debt)⟩

theorem art10_good_faith_iff (g t d : FactStatus) :
    art10GoodFaith.expected g t d = .established ↔
      g = .established ∧ t = .established ∧ d = .established := by
  simp only [art10GoodFaith, and_established_iff]

/-- 第10条第2款：取得票据须给付双方认可的对价。 -/
@[legal_model] def art10Consideration :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 10) "2"
       "票据的取得，必须给付对价，即应当给付票据双方当事人认可的相对应的代价。"
     methods := [.literal]
     conclusion := "双方认可与代价相对应两项合取成立时本款对价要件满足。"
     scopeNote := "第11条法定无偿取得为例外；对价是否相当及票据无因性抗辩另核。"
     externalFacts := ["票据双方当事人是否认可该代价、代价是否与票据权利相对应。"] },
   fun mutuallyAgreed corresponding => mutuallyAgreed.and corresponding⟩

theorem art10_consideration_iff (m c : FactStatus) :
    art10Consideration.expected m c = .established ↔ m = .established ∧ c = .established :=
  and_established_iff _ _

/-- 第11条第1款：法定无偿取得豁免对价，权利不得优于前手。 -/
@[legal_model] def art11Gratuitous :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 11) "1"
       "因税收、继承、赠与可以依法无偿取得票据的，不受给付对价的限制。但是，所享有的票据权利不得优于其前手的权利。"
     methods := [.literal, .systematic]
     conclusion := "依法因税收、继承、赠与取得时豁免对价限制；所享票据权利不得优于前手权利。"
     scopeNote := "第一分量仅在法定原因成立时确认豁免，原因外保持未定而不编码禁止取得；第二分量为外部核定的前手权利上限。"
     externalFacts := ["是否依法因税收、继承或赠与取得、前手实际享有的票据权利状况。"] },
   fun lawfulCause priorRight =>
     (if lawfulCause = .established then .established else .undetermined, priorRight)⟩

theorem art11_waiver_gate (c r : FactStatus) :
    (art11Gratuitous.expected c r).1 = .established ↔ c = .established := by
  cases c <;> cases r <;> decide

theorem art11_waiver_pending (c r : FactStatus) (h : c ≠ .established) :
    (art11Gratuitous.expected c r).1 = .undetermined := by
  simp [art11Gratuitous, h]

theorem art11_right_cap_independent (c r : FactStatus) :
    (art11Gratuitous.expected c r).2 = r := by
  simp [art11Gratuitous]

/-- 第11条第2款：前手定义的两种签章顺序。 -/
@[legal_model] def art11Prior : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 11) "2"
       "前手是指在票据签章人或者持票人之前签章的其他票据债务人。"
     methods := [.literal]
     conclusion := "在票据签章人之前签章或在持票人之前签章的其他票据债务人，任一成立即属前手。"
     scopeNote := "仅核顺序关系；该主体是否仍负票据责任另查。"
     externalFacts := ["其他票据债务人是否在特定签章人或持票人之前签章。"] },
   fun beforeSigner beforeHolder => beforeSigner.or beforeHolder⟩

theorem art11_prior_iff (b h : FactStatus) :
    art11Prior.expected b h = .established ↔ b = .established ∨ h = .established :=
  or_established_iff _ _

/-- 第12条第1款：以不正当手段或恶意取得票据不得享有票据权利。 -/
@[legal_model] def art12BadFaith : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 12) "1"
       "以欺诈、偷盗或者胁迫等手段取得票据的，或者明知有前列情形，出于恶意取得票据的，不得享有票据权利。"
     methods := [.literal, .systematic]
     conclusion := "以欺诈、偷盗、胁迫等手段或明知前述情形而出于恶意取得票据时，不得享有票据权利。"
     scopeNote := "「等手段」为开放列举，具体手段是否落入同类由外部核定；本模型以被禁止取得事实成立为触发，不倒置。"
     externalFacts := ["是否以欺诈、偷盗、胁迫等不正当手段取得、是否明知前列情形且出于恶意。"] },
   fun improperMeans maliciousKnown => improperMeans.or maliciousKnown⟩

theorem art12_bad_faith_iff (m k : FactStatus) :
    art12BadFaith.expected m k = .established ↔ m = .established ∨ k = .established :=
  or_established_iff _ _

/-- 第12条第2款：重大过失取得不符合本法规定的票据。 -/
@[legal_model] def art12GrossNegligence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 12) "2"
       "持票人因重大过失取得不符合本法规定的票据的，也不得享有票据权利。"
     methods := [.literal, .systematic]
     conclusion := "重大过失与票据不符合本法规定两项合取成立时不得享有票据权利。"
     scopeNote := "重大过失与不符合本法规定各自独立取证；一般过失或票据合规时不触发本款。"
     externalFacts := ["持票人是否有重大过失、票据是否符合本法规定。"] },
   fun grossNegligence nonCompliant => grossNegligence.and nonCompliant⟩

theorem art12_gross_iff (g n : FactStatus) :
    art12GrossNegligence.expected g n = .established ↔ g = .established ∧ n = .established :=
  and_established_iff _ _

/-- 第13条第1款：抗辩切断与持票人明知例外分列，知识待核不误判。 -/
@[legal_model] def art13Cutoff :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 13) "1"
       "票据债务人不得以自己与出票人或者与持票人的前手之间的抗辩事由，对抗持票人。但是，持票人明知存在抗辩事由而取得票据的除外。"
     methods := [.literal, .systematic]
     conclusion := "存在与出票人或前手间的抗辩事由且持票人非明知时，抗辩切断成立；持票人明知时例外允许该抗辩。"
     scopeNote := "第一分量以被禁止的抗辩主张事实（有前手抗辩且持票人不知）成立为触发，不用 .not 倒置禁止规范；第二分量为但书例外。明知待核时两分量均待核。"
     externalFacts := ["是否存在与出票人或持票人前手之间的抗辩事由、持票人取得票据时是否明知该事由。"] },
   fun priorDefense holderKnew =>
     (priorDefense.and holderKnew.not, priorDefense.and holderKnew)⟩

theorem art13_cutoff_iff (d k : FactStatus) :
    (art13Cutoff.expected d k).1 = .established ↔
      d = .established ∧ k = .negated := by
  cases d <;> cases k <;> decide

theorem art13_exception_iff (d k : FactStatus) :
    (art13Cutoff.expected d k).2 = .established ↔
      d = .established ∧ k = .established :=
  and_established_iff _ _

theorem art13_knowledge_pending_established :
    (art13Cutoff.expected .established .undetermined).1 = .undetermined ∧
    (art13Cutoff.expected .established .undetermined).2 = .undetermined := by decide

theorem art13_no_defense_negated (k : FactStatus) :
    (art13Cutoff.expected .negated k).1 = .negated ∧
    (art13Cutoff.expected .negated k).2 = .negated := by
  cases k <;> decide

/-- 第13条第2款：直接债权债务关系中的不履行约定义务抗辩。 -/
@[legal_model] def art13DirectDefense : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 13) "2"
       "票据债务人可以对不履行约定义务的与自己有直接债权债务关系的持票人，进行抗辩。"
     methods := [.literal]
     conclusion := "债务人与持票人有直接债权债务关系且持票人不履行约定义务时，本款抗辩事由成立。"
     scopeNote := "「可以」为裁量授权而非羁束义务；直接关系与不履行两项须分别核实。"
     externalFacts := ["票据债务人与持票人是否有直接债权债务关系、持票人是否不履行约定义务。"] },
   fun directDebt nonPerformance => directDebt.and nonPerformance⟩

theorem art13_direct_iff (d n : FactStatus) :
    art13DirectDefense.expected d n = .established ↔ d = .established ∧ n = .established :=
  and_established_iff _ _

/-- 第14条第1款：伪造变造法律责任以被禁止事实触发。 -/
@[legal_model] def art14FalsificationLiability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 14) "1"
       "票据上的记载事项应当真实，不得伪造、变造。伪造、变造票据上的签章和其他记载事项的，应当承担法律责任。"
     methods := [.literal, .systematic]
     conclusion := "伪造或变造票据签章及其他记载事实时，本款法律责任触发成立。"
     scopeNote := "恒等映射被禁止事实，不误用 .not 倒置；具体刑事、行政或民事责任另查第102条以下及其他法律。"
     externalFacts := ["是否存在伪造或变造票据签章或其他记载事项的行为。"] },
   fun forged altered => forged.or altered⟩

theorem art14_liability_iff (f a : FactStatus) :
    art14FalsificationLiability.expected f a = .established ↔
      f = .established ∨ a = .established :=
  or_established_iff _ _

/-- 第14条第2款：伪造变造签章不影响其他真实签章的独立效力。 -/
@[legal_model] def art14OtherSignature :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 14) "2"
       "票据上有伪造、变造的签章的，不影响票据上其他真实签章的效力。"
     methods := [.literal, .systematic]
     conclusion := "对于其他真实签章，其效力独立取证，不因存在伪造或变造签章而被当然否定；签章真实性未核实时保持待核。"
     scopeNote := "「其他真实签章」的真实性为适用前提，须外部核定；伪造或变造签章存在与否不自动改变该其他签章的效力。"
     externalFacts := ["是否存在伪造或变造签章、其他签章是否真实、该其他签章的效力状态。"] },
   fun _forgedSig otherReal otherValid =>
     if otherReal = .established then otherValid
     else if otherReal = .negated then .negated
     else .undetermined⟩

theorem art14_other_signature_independent (f v : FactStatus) :
    art14OtherSignature.expected f .established v = v := by
  cases f <;> cases v <;> decide

theorem art14_other_signature_not_real (f v : FactStatus) :
    art14OtherSignature.expected f .negated v = .negated := by
  cases f <;> cases v <;> decide

theorem art14_other_signature_pending (f v : FactStatus) :
    art14OtherSignature.expected f .undetermined v = .undetermined := by
  cases f <;> cases v <;> decide

/-- 第14条第3款：变造前后签章责任与不能辨别时视同变造前的顺位门控。 -/
@[legal_model] def art14AlterationTiming :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 14) "3"
       "在变造之前签章的人，对原记载事项负责；在变造之后签章的人，对变造之后的记载事项负责；不能辨别是在票据被变造之前或者之后签章的，视同在变造之前签章。"
     methods := [.literal, .systematic]
     conclusion := "发生变造时，变造前签章对原记载负责，变造后签章对变造后记载负责；不能辨别前后时视同变造前签章。"
     scopeNote := "「不能辨别」为独立取证事实，不由前后签章否定推出；不能辨别待核且前后不一致时两分量均待核，不越级定责。"
     externalFacts := ["票据其他记载事项是否被变造、签章在变造前或变造后、是否不能辨别先后。"] },
   fun altered beforeSign afterSign cannotTell =>
     let beforeTiming := match cannotTell with
       | .established => .established
       | .negated => beforeSign
       | .undetermined => if beforeSign = afterSign then beforeSign else .undetermined
     let afterTiming := match cannotTell with
       | .established => .negated
       | .negated => afterSign
       | .undetermined => if beforeSign = afterSign then afterSign else .undetermined
     if altered = .established then (beforeTiming, afterTiming)
     else (.undetermined, .undetermined)⟩

theorem art14_before_default (b a : FactStatus) :
    (art14AlterationTiming.expected .established b a .established).1 = .established ∧
    (art14AlterationTiming.expected .established b a .established).2 = .negated := by
  cases b <;> cases a <;> decide

theorem art14_timing_resolved (b a : FactStatus) :
    (art14AlterationTiming.expected .established b a .negated).1 = b ∧
    (art14AlterationTiming.expected .established b a .negated).2 = a := by
  cases b <;> cases a <;> decide

theorem art14_timing_pending_fail_closed :
    (art14AlterationTiming.expected .established .established .negated .undetermined).1 =
      .undetermined ∧
    (art14AlterationTiming.expected .established .established .negated .undetermined).2 =
      .undetermined := by decide

theorem art14_no_alteration_pending (b a c : FactStatus) :
    (art14AlterationTiming.expected .undetermined b a c).1 = .undetermined ∧
    (art14AlterationTiming.expected .undetermined b a c).2 = .undetermined := by
  cases b <;> cases a <;> cases c <;> decide

/-- 第15条第1款：挂失止付的裁量许可与付款人可确定门控。 -/
@[legal_model] def art15StopPayment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 15) "1"
       "票据丧失，失票人可以及时通知票据的付款人挂失止付，但是，未记载付款人或者无法确定付款人及其代理付款人的票据除外。"
     methods := [.literal, .systematic]
     conclusion := "票据丧失且付款人已记载并可确定时，失票人可及时通知挂失止付；除外情形不触发本款通道。"
     scopeNote := "「可以」为裁量授权；除外情形仅排除本款挂失止付通道，不排除第15条第3款公示催告或诉讼。"
     externalFacts := ["票据是否丧失、是否记载付款人、付款人及其代理付款人是否可确定。"] },
   fun lost payerRecorded payerDeterminable =>
     lost.and (payerRecorded.and payerDeterminable)⟩

theorem art15_stop_iff (l r d : FactStatus) :
    art15StopPayment.expected l r d = .established ↔
      l = .established ∧ r = .established ∧ d = .established := by
  simp only [art15StopPayment, and_established_iff]

/-- 第15条第2款：收到挂失止付通知后付款人暂停支付义务。 -/
@[legal_model] def art15Suspend : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 15) "2"
       "收到挂失止付通知的付款人，应当暂停支付。"
     methods := [.literal]
     conclusion := "付款人收到挂失止付通知后应当暂停支付。"
     scopeNote := "仅核本款暂停支付义务；恢复支付条件与付款人过错责任另核。"
     externalFacts := ["付款人是否收到挂失止付通知、是否已暂停支付。"] },
   fun received suspended => received.and suspended⟩

theorem art15_suspend_iff (r s : FactStatus) :
    art15Suspend.expected r s = .established ↔ r = .established ∧ s = .established :=
  and_established_iff _ _

/-- 第15条第3款：三日内申请通道与票据丧失后裁量通道分别锁死。 -/
@[legal_model] def art15JudicialPaths :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 15) "3"
       "失票人应当在通知挂失止付后三日内，也可以在票据丧失后，依法向人民法院申请公示催告，或者向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     conclusion := "通知挂失止付后三日内依法申请为羁束期限通道；票据丧失后依法申请为另一裁量通道。"
     scopeNote := "第一分量刻画三日期限通道，第二分量刻画票据丧失后通道；三日期限届满由外部按公历日核实，两分量不互相推定。"
     externalFacts := ["是否已通知挂失止付、是否在通知后三日内、票据是否丧失、是否依法申请公示催告或提起诉讼。"] },
   fun stopNotified withinThree lost applied =>
     ((stopNotified.and withinThree).and applied, lost.and applied)⟩

theorem art15_mandatory_iff (n t l a : FactStatus) :
    (art15JudicialPaths.expected n t l a).1 = .established ↔
      n = .established ∧ t = .established ∧ a = .established := by
  cases n <;> cases t <;> cases l <;> cases a <;> decide

theorem art15_discretionary_iff (n t l a : FactStatus) :
    (art15JudicialPaths.expected n t l a).2 = .established ↔
      l = .established ∧ a = .established :=
  and_established_iff _ _

theorem art15_paths_independent (n t l a : FactStatus) (h : l = .established ∧ a = .established) :
    (art15JudicialPaths.expected n t l a).2 = .established := by
  rcases h with ⟨hl, ha⟩
  subst l
  subst a
  cases n <;> cases t <;> decide

/-- 第16条：营业场所与住所的择一顺位及营业时间独立分量。 -/
@[legal_model] def art16PlaceAndTime :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 16) "1"
       "持票人对票据债务人行使票据权利，或者保全票据权利，应当在票据当事人的营业场所和营业时间内进行，票据当事人无营业场所的，应当在其住所进行。"
     methods := [.literal, .systematic]
     conclusion := "有营业场所时须在营业场所进行，无营业场所时须在住所进行；营业时间另须满足。"
     scopeNote := "第一分量为场所顺位（无营业场所经外部核定，不由营业场所否定自动推出），第二分量为营业时间；有营业场所但不在营业时间仍不满足全要件。"
     externalFacts := ["票据当事人是否有营业场所、是否在营业场所或住所进行、是否在营业时间内。"] },
   fun hasBiz atBiz inHours atHome =>
     let place := match hasBiz with
       | .established => atBiz
       | .negated => atHome
       | .undetermined => if atBiz = atHome then atBiz else .undetermined
     (place, inHours)⟩

theorem art16_biz_place (b t h : FactStatus) :
    (art16PlaceAndTime.expected .established b t h).1 = b := by
  cases b <;> cases t <;> cases h <;> decide

theorem art16_domicile_fallback (b t h : FactStatus) :
    (art16PlaceAndTime.expected .negated b t h).1 = h := by
  cases b <;> cases t <;> cases h <;> decide

theorem art16_hours_independent (p b t h : FactStatus) :
    (art16PlaceAndTime.expected p b t h).2 = t := by
  cases p <;> cases b <;> cases t <;> cases h <;> decide

theorem art16_pending_fail_closed :
    (art16PlaceAndTime.expected .undetermined .established .established .negated).1 =
      .undetermined := by decide

theorem art2_scope_provision_article : art2Scope.provision.article = .ordinary 2 := by decide
theorem art2_kinds_provision_article : art2Kinds.provision.article = .ordinary 2 := by decide
theorem art4_issuer_provision_article : art4Issuer.provision.article = .ordinary 4 := by decide
theorem art4_holder_provision_article : art4Holder.provision.article = .ordinary 4 := by decide
theorem art5_delegation_provision_article : art5Delegation.provision.article = .ordinary 5 := by decide
theorem art5_unauthorized_provision_article : art5Unauthorized.provision.article = .ordinary 5 := by decide
theorem art6_incapacity_provision_article : art6Incapacity.provision.article = .ordinary 6 := by decide
theorem art7_natural_form_provision_article : art7NaturalForm.provision.article = .ordinary 7 := by decide
theorem art7_entity_form_provision_article : art7EntityForm.provision.article = .ordinary 7 := by decide
theorem art7_real_name_provision_article : art7RealName.provision.article = .ordinary 7 := by decide
theorem art8_amount_provision_article : art8Amount.provision.article = .ordinary 8 := by decide
theorem art9_compliance_provision_article : art9Compliance.provision.article = .ordinary 9 := by decide
theorem art9_core_alteration_provision_article : art9CoreAlteration.provision.article = .ordinary 9 := by decide
theorem art9_other_alteration_provision_article : art9OtherAlteration.provision.article = .ordinary 9 := by decide
theorem art10_good_faith_provision_article : art10GoodFaith.provision.article = .ordinary 10 := by decide
theorem art10_consideration_provision_article : art10Consideration.provision.article = .ordinary 10 := by decide
theorem art11_gratuitous_provision_article : art11Gratuitous.provision.article = .ordinary 11 := by decide
theorem art11_prior_provision_article : art11Prior.provision.article = .ordinary 11 := by decide
theorem art12_bad_faith_provision_article : art12BadFaith.provision.article = .ordinary 12 := by decide
theorem art12_gross_negligence_provision_article : art12GrossNegligence.provision.article = .ordinary 12 := by decide
theorem art13_cutoff_provision_article : art13Cutoff.provision.article = .ordinary 13 := by decide
theorem art13_direct_defense_provision_article : art13DirectDefense.provision.article = .ordinary 13 := by decide
theorem art14_falsification_liability_provision_article : art14FalsificationLiability.provision.article = .ordinary 14 := by decide
theorem art14_other_signature_provision_article : art14OtherSignature.provision.article = .ordinary 14 := by decide
theorem art14_alteration_timing_provision_article : art14AlterationTiming.provision.article = .ordinary 14 := by decide
theorem art15_stop_payment_provision_article : art15StopPayment.provision.article = .ordinary 15 := by decide
theorem art15_suspend_provision_article : art15Suspend.provision.article = .ordinary 15 := by decide
theorem art15_judicial_paths_provision_article : art15JudicialPaths.provision.article = .ordinary 15 := by decide
theorem art16_place_and_time_provision_article : art16PlaceAndTime.provision.article = .ordinary 16 := by decide
end CnLaw.Semantics.NegotiableInstruments.GeneralProvisions
