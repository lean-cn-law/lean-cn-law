import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Economic.MarketDuties.Supervision

/-!
# 《中华人民共和国中国人民银行法》决定程序、人民币管理与检查权限
2003年修正，2004-02-01施行。第5、18、20、26、30、32至34条选段。
先查决定与公告，再查流通和业务限制，最后区分按行为检查、建议检查和风险检查。
同一次判断只查同一事项。事实未核用未定，否定某条依据不排除其他依据。
-/

namespace CnLaw.Semantics.CentralBank.PolicyAndInspection
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw.Semantics.MarketDuties.CentralBank

/-- 年度供应量、利率、汇率和另经国务院规定的重要事项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | annualSupply | interest | exchange | designated
  deriving DecidableEq

@[legal_model] def priorMatters : LegalModel (List Matter) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 5, "1"⟩,
       "年度货币供应量、利率、汇率和国务院规定的其他重要事项"⟩
     methods := [.literal]
     conclusion := "前三类直接列明。其他事项须查国务院规定，不能自行认定重要即可纳入。"
     scopeNote := "只列须报批的事项类别，不列国务院历次规定。" },
   [.annualSupply, .interest, .exchange, .designated]⟩

@[legal_model] def priorMapping : LegalModel.EnumerationMapping priorMatters :=
  { entries := [("年度货币供应量", [.annualSupply]), ("利率", [.interest]),
                ("汇率", [.exchange]), ("国务院规定的其他重要事项", [.designated])] }

@[legal_model, legal_organization_use] def designatingAuthority :
    OrganizationReferences priorMapping :=
  ⟨fun m => match m with
    | .designated => some (.organization stateCouncilOrgId)
    | _ => none⟩

/-- 对人民银行已作的货币政策决定，分别查报批范围和执行前批准条件是否满足。 -/
@[legal_model] def prior :
    LegalModel ((Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 5, "1"⟩,
       "中国人民银行就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行。"⟩
     methods := [.literal]
     conclusion := "任一类别命中即须报批。仅在属于本款且执行前已获国务院批准时确认本款执行依据。"
     scopeNote := "只查第一款路径，事后批准不能充作事前批准。"
     externalFacts := ["各类事项的归属、执行前报国务院获准的事实。"] },
   fun covers approved =>
     let required := (priorMatters.expected.map covers).foldr FactStatus.or .negated
     (required, required.and approved)⟩

/-- 剩余事项的即予执行义务与仍须备案的状态。 -/
@[legal_model] def immediate :
    LegalModel ((Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 5, "2"⟩,
       "中国人民银行就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨prior.reading.source, .relatedProvision, "先排除第一款事项。"⟩]
     conclusion := "作出决定即予执行，备案另查，未备案不阻断即予执行义务。"
     scopeNote := "限人民银行已作的货币政策决定，不认定实际执行是否及时。"
     externalFacts := ["各类事项的归属、是否已报国务院备案。"] },
   fun covers filed =>
     let duty := (prior.expected covers .undetermined).1.not
     (duty, duty.and filed.not)⟩

/-- 排除四类报批事项后即予执行，未备案另行判断。 -/
theorem immediate_status (c : Matter → FactStatus) (filed : FactStatus) :
    immediate.expected c filed =
      let duty := (FactStatus.any [c .annualSupply, c .interest, c .exchange, c .designated]).not
      (duty, (duty.not.or filed).not) := by
  have missing (d : FactStatus) : d.and filed.not = (d.not.or filed).not := by
    cases d <;> cases filed <;> rfl
  simp only [immediate, prior, priorMatters, List.map, List.foldr, FactStatus.any, missing]

theorem approval_iff (c : Matter → FactStatus) (a : FactStatus) :
    (prior.expected c a).2 = .established ↔
      (c .annualSupply = .established ∨ c .interest = .established ∨
       c .exchange = .established ∨ c .designated = .established) ∧ a = .established := by
  have disj (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [prior, priorMatters, FactStatus.and_eq_established_iff, disj]

theorem immediate_iff (c : Matter → FactStatus) (f : FactStatus) :
    (immediate.expected c f).1 = .established ↔ ∀ m, c m = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp [immediate, prior, priorMatters, neg, FactStatus.or_eq_negated_iff]
  constructor
  · rintro ⟨h,i,e,d⟩ m
    cases m <;> assumption
  · exact fun h => ⟨h _, h _, h _, h _⟩

theorem residual_filing (d : FactStatus) :
    immediate.expected (fun m => if m = .designated then d else .negated) .negated =
      (d.not, d.not) := by cases d <;> decide

/-- 分别核对印制和发行是否归于人民银行统一管理下的法定行为。 -/
@[legal_model] def unified : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 18, "1"⟩,
        "人民币由中国人民银行统一印制、发行。"⟩
     methods := [.literal]
     conclusion := "同一批人民币须同时符合人民银行统一印制与统一发行的要求。"
     scopeNote := "查两环节的法定归属，不以实际承印单位的名称判定。"
     externalFacts := ["是否由人民银行统一印制、是否由人民银行统一发行。"] },
   fun printed issued => printed.and issued⟩

theorem unified_iff (p i : FactStatus) :
    unified.expected p i = .established ↔ p = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff p i

/-- 新版人民币的发行时间、面额、图案、式样和规格须分别核对。 -/
@[legal_model, legal_non_action] inductive Detail where
  | issueTime | denomination | pattern | style | specification
  deriving DecidableEq

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 18, "2"⟩,
        "发行时间、面额、图案、式样、规格"⟩
     methods := [.literal]
     conclusion := "图案与式样分列，不能互代。"
     scopeNote := "仅列本款公告内容。" },
   [.issueTime, .denomination, .pattern, .style, .specification]⟩

@[legal_model] def detailMapping : LegalModel.EnumerationMapping details :=
  { entries := [("发行时间", [.issueTime]), ("面额", [.denomination]), ("图案", [.pattern]),
                ("式样", [.style]), ("规格", [.specification])] }

@[legal_model] def disclosure :
    LegalModel (FactStatus → (Detail → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 18, "2"⟩,
        "中国人民银行发行新版人民币，应当将发行时间、面额、图案、式样、规格予以公告。"⟩
     methods := [.literal]
     conclusion := "查人民银行发行新版人民币且公告缺项，已知一项遗漏即可确认缺项。"
     scopeNote := "不推定普通增印构成新版，不评判公告时间。"
     externalFacts := ["是否发行新版、逐项公告情况。"] },
   fun fresh announced => fresh.and (FactStatus.all (details.expected.map announced)).not⟩

theorem missing_detail (fresh : FactStatus) (a : Detail → FactStatus) :
    disclosure.expected fresh a = .established ↔
      fresh = .established ∧ ∃ d, a d = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have miss (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp [disclosure, details, FactStatus.and_eq_established_iff, neg, FactStatus.all, miss]
  intro _
  constructor
  · rintro (h | h | h | h | h)
    all_goals exact ⟨_, h⟩
  · rintro ⟨d,h⟩
    cases d <;> simp [h]

/-- 第20条对代币票券的印制和发售分别取证。 -/
@[legal_model, legal_action] inductive VoucherAct where
  | print | sell
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List VoucherAct) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 20, "1"⟩, "印制、发售代币票券"⟩
     methods := [.literal]
     conclusion := "印制和发售分别列举，可由不同主体实施。"
     scopeNote := "仅指代币票券。" }, [.print, .sell]⟩

@[legal_model] def actMapping : LegalModel.EnumerationMapping acts :=
  { entries := [("印制", [.print]), ("发售", [.sell])] }

@[legal_model] def voucherActions : LegalModel (VoucherAct → List Action) :=
  ⟨{ acts.reading with
     conclusion := "印制对应制备，发售对应分发。具体印制与销售事实仍按本条核实。"
     scopeNote := "只对齐抽象动作，不把一般准备和分发纳入禁止。" },
   fun | .print => [.prepare] | .sell => [.distribute]⟩

@[legal_model] def substitute :
    LegalModel ((VoucherAct → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 20, "1"⟩,
        "任何单位和个人不得印制、发售代币票券，以代替人民币在市场上流通。"⟩
     methods := [.literal]
     conclusion := "同一单位或个人实施任一行为且具备市场流通替代目的，命中禁止。"
     scopeNote := "不要求已经成功替代，不处理第45条处罚。"
     externalFacts := ["该主体对同一代币票券的行为及其替代目的。"] },
   fun did purpose => purpose.and ((acts.expected.map did).foldr FactStatus.or .negated)⟩

theorem substitution_iff (did : VoucherAct → FactStatus) (p : FactStatus) :
    substitute.expected did p = .established ↔ p = .established ∧
      (did .print = .established ∨ did .sell = .established) := by
  simp only [substitute, acts, List.map, List.foldr, FactStatus.and_eq_established_iff]
  cases did .print <;> cases did .sell <;> simp [FactStatus.or]

/-- 第52条适用资格与开户需要。输出开户依据、账户透支禁令的适用状态。 -/
@[legal_model] def account :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 26, "1"⟩,
        "中国人民银行可以根据需要，为银行业金融机构开立账户，但不得对银行业金融机构的账户透支。"⟩
     methods := [.literal]
     conclusion := "需要只限制开户权限。对适格机构的账户，透支始终受禁。"
     scopeNote := "不判断账户实际存在或是否透支。对象不符时不判断其他业务权限。"
     externalFacts := ["按第52条核定适用资格，包括第二款适用情形。", "开户需要。"] },
   fun covered need =>
     match covered with
     | .established => (need, .established)
     | _ => (.undetermined, .undetermined)⟩

theorem account_limits (c n : FactStatus) :
    ((account.expected c n).1 = .established ↔ c = .established ∧ n = .established) ∧
    ((account.expected c n).2 = .established ↔ c = .established) := by
  cases c <;> cases n <;> decide

/-- 旧模型已区分整月商业贷款、财政透支及地方政府贷款。此处只作衔接回归。 -/
example : assess (.commercialLoan 11 true) = .discretionary ∧
    assess (.commercialLoan 12 true) = .discretionary ∧
    assess (.commercialLoan 13 true) = .barred ∧
    assess .fiscalOverdraft = .barred ∧ assess .localGovernmentOrDepartmentLoan = .barred := by
  decide

/-- 对已核为非银行金融机构的借款人，分别检查国务院决定指定的对象和许可范围。 -/
@[legal_model] def exceptionApplies : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 30, "1"⟩,
        "不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外。"⟩
     methods := [.literal]
     conclusion := "同一国务院决定须指定该机构，且允许人民银行提供所查贷款。欠缺任一要件不能援引该决定。"
     scopeNote := "逐份决定查本款例外，不判断其他决定、担保或特种贷款资格。"
     externalFacts := ["决定是否指向该非银行金融机构、其许可的贷款范围是否覆盖本笔业务。"] },
   fun designated covered => match designated.and covered with
     | .undetermined => .undetermined
     | status => FactStatus.ofBool (decide
         (assess (.nonbankLoan (decide (status = .established))) = .specificException))⟩

theorem exception_iff (named covered : FactStatus) :
    exceptionApplies.expected named covered = .established ↔
      named = .established ∧ covered = .established := by
  cases named <;> cases covered <;> decide

/-- 特种贷款定义中的决定、贷款人及借款人、特定目的分别取证。 -/
@[legal_model] def special :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 32, "2"⟩,
        "前款所称中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款。"⟩
     methods := [.literal]
     conclusion := "国务院决定、人民银行向金融机构发放及特定用途缺一不可。"
     scopeNote := "仅作本条定义判断，不计算贷款期限。"
     externalFacts := ["本笔贷款是否由国务院决定、是否由人民银行向金融机构发放、是否用于特定目的。"] },
   fun decided issued purpose => (decided.and issued).and purpose⟩

@[legal_model] def inspectLoan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 32, "1.2"⟩,
        "（二）与中国人民银行特种贷款有关的行为；"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 32, "1"⟩,
          "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督："⟩,
          .relatedProvision, "行为人不限于借款人。"⟩,
       ⟨special.reading.source, .relatedProvision, "先按第二款识别特种贷款。"⟩]
     conclusion := "贷款符合定义且所查行为与该笔贷款有关，人民银行具有本项检查依据。"
     scopeNote := "只查第二项，不排除其他检查依据。"
     externalFacts := ["特种贷款三项事实及行为与本笔贷款的关联。"] },
   fun decided issued purpose related => (special.expected decided issued purpose).and related⟩

theorem inspection_iff (d i p r : FactStatus) :
    inspectLoan.expected d i p r = .established ↔
      ((d = .established ∧ i = .established) ∧ p = .established) ∧ r = .established := by
  simp only [inspectLoan, special, FactStatus.and_eq_established_iff]

/-- 即使国务院已许可该笔非银行贷款，缺少特定目的也不能依本项检查。 -/
theorem permission_without_purpose (r : FactStatus) :
    exceptionApplies.expected .established .established = .established ∧
    inspectLoan.expected .established .established .negated r = .negated ∧
    inspectLoan.expected .established .established .established r = r := by
  cases r <;> decide

example : exceptionApplies.expected .established .undetermined = .undetermined ∧
    exceptionApplies.expected .negated .established = .negated := by decide

/-- 第33条第一句只判建议权。需要按法条整体核实，不把两个政策目标自行拆为替代条件。 -/
@[legal_model] def recommend : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 33, "1"⟩,
       "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督。"⟩
     methods := [.literal]
     conclusion := "适格对象且有法定需要时，人民银行可向国务院银行业监督管理机构建议检查。"
     scopeNote := "对象不符或未核时不判断。建议不直接授权人民银行自行检查。"
     externalFacts := ["第52条适用资格、执行货币政策和维护金融稳定的需要。"] },
   fun covered need => if covered = .established then need else .undetermined⟩

theorem recommendation_iff (c n : FactStatus) :
    recommend.expected c n = .established ↔ c = .established ∧ n = .established := by
  cases c <;> cases n <;> decide

/-- 已收到本条建议且已回复。日数取依法计入的期间，不以发出建议或完成检查起算。 -/
@[legal_model] def timelyReply : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 33, "1"⟩,
        "国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复。"⟩
     methods := [.literal]
     conclusion := "由适格收件机关自收到建议起计，三十日内包括第三十日。"
     scopeNote := "只核已作回复，不以检查完成替代回复。主体不符或日数未核均未定。"
     externalFacts := ["收件并回复者是否为当时主管机关、依法核定起算及顺延后计至回复的日数。"] },
   fun competent elapsed => match competent, elapsed with
     | .established, some days => FactStatus.ofBool (decide (days ≤ 30))
     | _, _ => .undetermined⟩

theorem reply_iff (c : FactStatus) (n : Nat) :
    timelyReply.expected c (some n) = .established ↔ c = .established ∧ n ≤ 30 := by
  cases c <;> by_cases h : n ≤ 30 <;> simp [timelyReply, h, FactStatus.ofBool] <;> omega

theorem late_iff (c : FactStatus) (n : Nat) :
    timelyReply.expected c (some n) = .negated ↔ c = .established ∧ 30 < n := by
  cases c <;> by_cases h : n ≤ 30 <;> simp [timelyReply, h, FactStatus.ofBool] <;> omega

theorem reply_edges (c : FactStatus) :
    timelyReply.expected c none = .undetermined ∧
    timelyReply.expected c (some 0) = timelyReply.expected c (some 29) ∧
    timelyReply.expected c (some 29) = timelyReply.expected c (some 30) ∧
    timelyReply.expected c (some 30) = (if c = .established then .established else .undetermined) ∧
    timelyReply.expected c (some 31) = (if c = .established then .negated else .undetermined) := by
  cases c <;> decide

/-- 依次核对第52条资格、支付困难、可能引发金融风险、维稳目的、国务院批准。 -/
@[legal_model] def direct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_023", "2003-12-27", .ordinary 34, "1"⟩,
        "当银行业金融机构出现支付困难，可能引发金融风险时，为了维护金融稳定，中国人民银行经国务院批准，有权对银行业金融机构进行检查监督。"⟩
     methods := [.literal]
     conclusion := "对适格机构同时核对困难、风险可能性、维稳目的及国务院批准，不要求风险已发生。"
     scopeNote := "仅查本条直接检查权。对象不符或未核时不判断。"
     externalFacts := ["第52条适用资格、支付困难及其风险、检查目的和事前批准。"] },
   fun covered distress risk stability approval =>
     if covered = .established then ((distress.and risk).and stability).and approval
     else .undetermined⟩

theorem direct_iff (c d r s a : FactStatus) :
    direct.expected c d r s a = .established ↔
      c = .established ∧ ((d = .established ∧ r = .established) ∧ s = .established) ∧
        a = .established := by
  cases c <;> simp [direct, FactStatus.and_eq_established_iff]

theorem outside_scope (c n d r s a : FactStatus) (h : c ≠ .established) :
    account.expected c n = (.undetermined, .undetermined) ∧
    recommend.expected c n = .undetermined ∧ direct.expected c d r s a = .undetermined := by
  cases c <;> simp_all [account, recommend, direct]

theorem recommendation_without_approval (d r s : FactStatus) :
    recommend.expected .established .established = .established ∧
    direct.expected .established d r s .negated = .negated := by
  cases d <;> cases r <;> cases s <;> decide

/-- 核对分款、项号与统领句，避免计算保持不变时引文被错挂到相邻条。 -/
example :
    [priorMatters.reading.source, prior.reading.source, immediate.reading.source,
     unified.reading.source, details.reading.source, disclosure.reading.source,
     acts.reading.source, substitute.reading.source, account.reading.source,
     exceptionApplies.reading.source, special.reading.source, inspectLoan.reading.source,
     recommend.reading.source, timelyReply.reading.source, direct.reading.source].map
       (fun src => (src.provision.article, src.provision.paragraph)) =
      [(5, "1"), (5, "1"), (5, "2"), (18, "1"), (18, "2"), (18, "2"),
       (20, "1"), (20, "1"), (26, "1"), (30, "1"), (32, "2"), (32, "1.2"),
       (33, "1"), (33, "1"), (34, "1")] := by decide

example : inspectLoan.reading.supporting.map (fun s =>
    (s.source.provision.article, s.source.provision.paragraph)) =
    [(32, "1"), (32, "2")] := by decide

example : designatingAuthority.referent .designated = some (.organization stateCouncilOrgId) := by
  decide

/-! ## 逐条机器核验投影（第5、18、20、26、30、32、33、34条） -/

@[legal_model, legal_non_action] inductive PbocPiNormClause where
  | art5p1ApprovalProcedure
  | art5p2ImmediateAndFiling
  | art18p1UnifiedIssuance
  | art18p2NewRmbNotice
  | art20p1TokenVoucherBan
  | art26p1OpenAccountPower
  | art26p1NoOverdraftBan
  | art30p1NoGovLoanBan
  | art30p1NoNonbankLoanBan
  | art30p2NoGuaranteeBan
  | art32p1InspectionLead
  | art32p2SpecialLoanPrefix
  | art32p2SpecialLoanDef
  | art33p1SuggestInspection
  | art33p1ReplyIn30Days
  | art34p1DirectInspection
  deriving DecidableEq, Repr

@[legal_model] def pbocPiArt5p1Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 5) "1"
    "中国人民银行就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行。").literalModel
    "第5条第1款规定重要货币政策决定报国务院批准后执行。"
    "仅核对第5条第1款。"
    [.art5p1ApprovalProcedure]

@[legal_model] def pbocPiArt5p1Mapping : LegalModel.EnumerationMapping pbocPiArt5p1Model :=
  pbocPiArt5p1Model.mapSingleExplicit
    "中国人民银行就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行"
    [.art5p1ApprovalProcedure]

@[norm_projection] def pbocPiArt5p1Projection : LegalModel.EnumerationProjection pbocPiArt5p1Model :=
  pbocPiArt5p1Mapping.statement .procedure "中国人民银行"
    (decode := pbocPiArt5p1Mapping.decodeExact
      "就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行"
      "中国人民银行就年度货币供应量、利率、汇率和国务院规定的其他重要事项作出的决定，报国务院批准后执行")

@[legal_model] def pbocPiArt5p2Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 5) "2"
    "中国人民银行就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案。").literalModel
    "第5条第2款规定其他货币政策事项即予执行并报国务院备案。"
    "仅核对第5条第2款。"
    [.art5p2ImmediateAndFiling]

@[legal_model] def pbocPiArt5p2Mapping : LegalModel.EnumerationMapping pbocPiArt5p2Model :=
  pbocPiArt5p2Model.mapSingleExplicit
    "中国人民银行就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案"
    [.art5p2ImmediateAndFiling]

@[norm_projection] def pbocPiArt5p2Projection : LegalModel.EnumerationProjection pbocPiArt5p2Model :=
  pbocPiArt5p2Mapping.statement .procedure "中国人民银行"
    (decode := pbocPiArt5p2Mapping.decodeExact
      "就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案"
      "中国人民银行就前款规定以外的其他有关货币政策事项作出决定后，即予执行，并报国务院备案")
    (prerequisites := ["前款规定以外的其他有关货币政策事项"])

@[legal_model] def pbocPiArt18p1Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 18) "1"
    "人民币由中国人民银行统一印制、发行。").literalModel
    "第18条第1款规定人民币由中国人民银行统一印制、发行。"
    "仅核对第18条第1款。"
    [.art18p1UnifiedIssuance]

@[legal_model] def pbocPiArt18p1Mapping : LegalModel.EnumerationMapping pbocPiArt18p1Model :=
  pbocPiArt18p1Model.mapSingleExplicit "人民币由中国人民银行统一印制、发行" [.art18p1UnifiedIssuance]

@[norm_projection] def pbocPiArt18p1Projection : LegalModel.EnumerationProjection pbocPiArt18p1Model :=
  pbocPiArt18p1Mapping.statement .authority "中国人民银行"
    (decode := pbocPiArt18p1Mapping.decodeExact
      "统一印制、发行人民币"
      "人民币由中国人民银行统一印制、发行")

@[legal_model] def pbocPiArt18p2Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 18) "2"
    "中国人民银行发行新版人民币，应当将发行时间、面额、图案、式样、规格予以公告。").literalModel
    "第18条第2款规定发行新版人民币公告义务。"
    "仅核对第18条第2款。"
    [.art18p2NewRmbNotice]

@[legal_model] def pbocPiArt18p2Mapping : LegalModel.EnumerationMapping pbocPiArt18p2Model :=
  pbocPiArt18p2Model.mapSingleExplicit
    "中国人民银行发行新版人民币，应当将发行时间、面额、图案、式样、规格予以公告"
    [.art18p2NewRmbNotice]

@[norm_projection] def pbocPiArt18p2Projection : LegalModel.EnumerationProjection pbocPiArt18p2Model :=
  pbocPiArt18p2Mapping.statement .duty "中国人民银行"
    (decode := pbocPiArt18p2Mapping.decodeExact
      "将发行时间、面额、图案、式样、规格予以公告"
      "中国人民银行发行新版人民币，应当将发行时间、面额、图案、式样、规格予以公告")
    (prerequisites := ["发行新版人民币"])

@[legal_model] def pbocPiArt20p1Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 20) "1"
    "任何单位和个人不得印制、发售代币票券，以代替人民币在市场上流通。").literalModel
    "第20条禁止印制、发售代币票券代替人民币在市场上流通。"
    "仅核对第20条第1款。"
    [.art20p1TokenVoucherBan]

@[legal_model] def pbocPiArt20p1Mapping : LegalModel.EnumerationMapping pbocPiArt20p1Model :=
  pbocPiArt20p1Model.mapSingleExplicit
    "任何单位和个人不得印制、发售代币票券，以代替人民币在市场上流通"
    [.art20p1TokenVoucherBan]

@[norm_projection] def pbocPiArt20p1Projection : LegalModel.EnumerationProjection pbocPiArt20p1Model :=
  pbocPiArt20p1Mapping.statement .prohibition "任何单位和个人"
    (decode := pbocPiArt20p1Mapping.decodeExact
      "印制、发售代币票券，以代替人民币在市场上流通"
      "任何单位和个人不得印制、发售代币票券，以代替人民币在市场上流通")

@[legal_model] def pbocPiArt26p1FullModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 26) "1"
    "中国人民银行可以根据需要，为银行业金融机构开立账户，但不得对银行业金融机构的账户透支。").literalModel
    "第26条整款开户权限与禁止透支逐字映射。"
    "覆盖第26条两分句。"
    [.art26p1OpenAccountPower, .art26p1NoOverdraftBan]

@[legal_model] def pbocPiArt26p1FullMapping : LegalModel.EnumerationMapping pbocPiArt26p1FullModel :=
  pbocPiArt26p1FullModel.mapAtoms
    [ ("中国人民银行可以根据需要，为银行业金融机构开立账户，", .art26p1OpenAccountPower)
    , ("但不得对银行业金融机构的账户透支。", .art26p1NoOverdraftBan) ]

@[legal_model] def pbocPiArt26p1OpenModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 26) "1"
    "中国人民银行可以根据需要，为银行业金融机构开立账户").literalModel
    "第26条前半句授权央行根据需要为银行业金融机构开立账户。"
    "仅核对第26条开户权限记录。"
    [.art26p1OpenAccountPower]

@[legal_model] def pbocPiArt26p1OpenMapping : LegalModel.EnumerationMapping pbocPiArt26p1OpenModel :=
  pbocPiArt26p1OpenModel.mapSingleExplicit
    "中国人民银行可以根据需要，为银行业金融机构开立账户"
    [.art26p1OpenAccountPower]

@[norm_projection] def pbocPiArt26p1OpenProjection : LegalModel.EnumerationProjection pbocPiArt26p1OpenModel :=
  pbocPiArt26p1OpenMapping.statement .authority "中国人民银行"
    (decode := pbocPiArt26p1OpenMapping.decodeExact
      "为银行业金融机构开立账户"
      "中国人民银行可以根据需要，为银行业金融机构开立账户")
    (prerequisites := ["根据需要"])

@[legal_model] def pbocPiArt26p1BanModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 26) "1"
    "但不得对银行业金融机构的账户透支。").literalModel
    "第26条后半句禁止对银行业金融机构的账户透支。"
    "仅核对第26条禁止透支记录。"
    [.art26p1NoOverdraftBan]

@[legal_model] def pbocPiArt26p1BanMapping : LegalModel.EnumerationMapping pbocPiArt26p1BanModel :=
  pbocPiArt26p1BanModel.mapSingleExplicit "但不得对银行业金融机构的账户透支" [.art26p1NoOverdraftBan]

@[norm_projection] def pbocPiArt26p1BanProjection : LegalModel.EnumerationProjection pbocPiArt26p1BanModel :=
  pbocPiArt26p1BanMapping.statement .prohibition "中国人民银行"
    (decode := pbocPiArt26p1BanMapping.decodeExact
      "对银行业金融机构的账户透支"
      "但不得对银行业金融机构的账户透支")

@[legal_model] def pbocPiArt30p1FullModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 30) "1"
    "中国人民银行不得向地方政府、各级政府部门提供贷款，不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外。").literalModel
    "第30条第1款整款贷款禁令与国务院决定例外逐字映射。"
    "覆盖第30条第1款两分句。"
    [.art30p1NoGovLoanBan, .art30p1NoNonbankLoanBan]

@[legal_model] def pbocPiArt30p1FullMapping : LegalModel.EnumerationMapping pbocPiArt30p1FullModel :=
  pbocPiArt30p1FullModel.mapAtoms
    [ ("中国人民银行不得向地方政府、各级政府部门提供贷款，", .art30p1NoGovLoanBan)
    , ("不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外。", .art30p1NoNonbankLoanBan) ]

@[legal_model] def pbocPiArt30p1GovModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 30) "1"
    "中国人民银行不得向地方政府、各级政府部门提供贷款").literalModel
    "第30条第1款前半句禁止向地方政府及各级政府部门提供贷款。"
    "仅核对第30条第1款第一分句。"
    [.art30p1NoGovLoanBan]

@[legal_model] def pbocPiArt30p1GovMapping : LegalModel.EnumerationMapping pbocPiArt30p1GovModel :=
  pbocPiArt30p1GovModel.mapSingleExplicit
    "中国人民银行不得向地方政府、各级政府部门提供贷款"
    [.art30p1NoGovLoanBan]

@[norm_projection] def pbocPiArt30p1GovProjection : LegalModel.EnumerationProjection pbocPiArt30p1GovModel :=
  pbocPiArt30p1GovMapping.statement .prohibition "中国人民银行"
    (decode := pbocPiArt30p1GovMapping.decodeExact
      "向地方政府、各级政府部门提供贷款"
      "中国人民银行不得向地方政府、各级政府部门提供贷款")

@[legal_model] def pbocPiArt30p1NonbankModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 30) "1"
    "不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外。").literalModel
    "第30条第1款后半句禁止向非银行金融机构及其他单位和个人提供贷款（国务院决定特定除外）。"
    "仅核对第30条第1款第二分句。"
    [.art30p1NoNonbankLoanBan]

@[legal_model] def pbocPiArt30p1NonbankMapping : LegalModel.EnumerationMapping pbocPiArt30p1NonbankModel :=
  pbocPiArt30p1NonbankModel.mapSingleExplicit
    "不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外"
    [.art30p1NoNonbankLoanBan]

@[norm_projection] def pbocPiArt30p1NonbankProjection : LegalModel.EnumerationProjection pbocPiArt30p1NonbankModel :=
  pbocPiArt30p1NonbankMapping.statement .prohibition "中国人民银行"
    (decode := pbocPiArt30p1NonbankMapping.decodeExact
      "向非银行金融机构以及其他单位和个人提供贷款"
      "不得向非银行金融机构以及其他单位和个人提供贷款，但国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外")
    (exceptions := ["国务院决定中国人民银行可以向特定的非银行金融机构提供贷款的除外"])

@[legal_model] def pbocPiArt30p2Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 30) "2"
    "中国人民银行不得向任何单位和个人提供担保。").literalModel
    "第30条第2款禁止向任何单位和个人提供担保。"
    "仅核对第30条第2款。"
    [.art30p2NoGuaranteeBan]

@[legal_model] def pbocPiArt30p2Mapping : LegalModel.EnumerationMapping pbocPiArt30p2Model :=
  pbocPiArt30p2Model.mapSingleExplicit "中国人民银行不得向任何单位和个人提供担保" [.art30p2NoGuaranteeBan]

@[norm_projection] def pbocPiArt30p2Projection : LegalModel.EnumerationProjection pbocPiArt30p2Model :=
  pbocPiArt30p2Mapping.statement .prohibition "中国人民银行"
    (decode := pbocPiArt30p2Mapping.decodeExact
      "向任何单位和个人提供担保"
      "中国人民银行不得向任何单位和个人提供担保")

-- 第32条第1款：上游 `i_41[0]` 截断分项（一）至（九）原文，仅投影统领句（九项全文映射见 PBOCLiability）。
@[legal_model] def pbocPiArt32p1LeadModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 32) "1"
    "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督：").literalModel
    "第32条第1款统领句规定央行九类检查监督职权。"
    "仅核对第32条第1款上游统领句记录。"
    [.art32p1InspectionLead]

@[legal_model] def pbocPiArt32p1LeadMapping : LegalModel.EnumerationMapping pbocPiArt32p1LeadModel :=
  pbocPiArt32p1LeadModel.mapSingleExplicit
    "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督："
    [.art32p1InspectionLead]

@[norm_projection] def pbocPiArt32p1LeadProjection : LegalModel.EnumerationProjection pbocPiArt32p1LeadModel :=
  pbocPiArt32p1LeadMapping.statement .authority "中国人民银行"
    (decode := pbocPiArt32p1LeadMapping.decodeExact
      "对金融机构以及其他单位和个人的下列行为进行检查监督：（一）执行有关存款准备金管理规定的行为；（二）与中国人民银行特种贷款有关的行为；（三）执行有关人民币管理规定的行为；（四）执行有关银行间同业拆借市场、银行间债券市场管理规定的行为；（五）执行有关外汇管理规定的行为；（六）执行有关黄金管理规定的行为；（七）代理中国人民银行经理国库的行为；（八）执行有关清算管理规定的行为；（九）执行有关反洗钱规定的行为"
      "中国人民银行有权对金融机构以及其他单位和个人的下列行为进行检查监督：")

-- 第32条第2款：上游 `i_42[0]` 结构化字段省略了范围限定前缀“前款所称”，将其保留在未投影映射中。
@[legal_model] def pbocPiArt32p2PrefixModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 32) "2"
    "前款所称中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款。").literalModel
    "第32条第2款“前款所称”范围限定前缀未投影逐字映射。"
    "保持上游结构化字段遗漏的条款作用域前缀可见。"
    [.art32p2SpecialLoanPrefix]

@[legal_model] def pbocPiArt32p2PrefixMapping : LegalModel.EnumerationMapping pbocPiArt32p2PrefixModel :=
  pbocPiArt32p2PrefixModel.mapSingleExplicit "前款所称" [.art32p2SpecialLoanPrefix]

@[legal_model] def pbocPiArt32p2Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 32) "2"
    "前款所称中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款。").literalModel
    "第32条第2款界定中国人民银行特种贷款。"
    "仅投影上游结构化字段覆盖的特种贷款定义主体部分。"
    [.art32p2SpecialLoanDef]

@[legal_model] def pbocPiArt32p2Mapping : LegalModel.EnumerationMapping pbocPiArt32p2Model :=
  pbocPiArt32p2Model.mapSingleExplicit
    "中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款"
    [.art32p2SpecialLoanDef]

@[norm_projection] def pbocPiArt32p2Projection : LegalModel.EnumerationProjection pbocPiArt32p2Model :=
  pbocPiArt32p2Mapping.statement .composition "中国人民银行特种贷款"
    (decode := pbocPiArt32p2Mapping.decodeExact
      "是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款"
      "中国人民银行特种贷款，是指国务院决定的由中国人民银行向金融机构发放的用于特定目的的贷款")

@[legal_model] def pbocPiArt33p1FullModel : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 33) "1"
    "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督。国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复。").literalModel
    "第33条整款检查建议权与三十日回复义务逐字映射。"
    "覆盖第33条两句。"
    [.art33p1SuggestInspection, .art33p1ReplyIn30Days]

@[legal_model] def pbocPiArt33p1FullMapping : LegalModel.EnumerationMapping pbocPiArt33p1FullModel :=
  pbocPiArt33p1FullModel.mapAtoms
    [ ("中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督。", .art33p1SuggestInspection)
    , ("国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复。", .art33p1ReplyIn30Days) ]

@[legal_model] def pbocPiArt33p1Sent1Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 33) "1"
    "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督。").literalModel
    "第33条第1句规定央行建议检查监督权。"
    "仅核对第33条第1句。"
    [.art33p1SuggestInspection]

@[legal_model] def pbocPiArt33p1Sent1Mapping : LegalModel.EnumerationMapping pbocPiArt33p1Sent1Model :=
  pbocPiArt33p1Sent1Model.mapSingleExplicit
    "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督"
    [.art33p1SuggestInspection]

@[norm_projection] def pbocPiArt33p1Sent1Projection : LegalModel.EnumerationProjection pbocPiArt33p1Sent1Model :=
  pbocPiArt33p1Sent1Mapping.statement .authority "中国人民银行"
    (decode := pbocPiArt33p1Sent1Mapping.decodeExact
      "建议国务院银行业监督管理机构对银行业金融机构进行检查监督"
      "中国人民银行根据执行货币政策和维护金融稳定的需要，可以建议国务院银行业监督管理机构对银行业金融机构进行检查监督")
    (prerequisites := ["根据执行货币政策和维护金融稳定的需要"])

@[legal_model] def pbocPiArt33p1Sent2Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 33) "1"
    "国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复。").literalModel
    "第33条第2句规定银行业监督管理机构三十日内回复义务。"
    "仅核对第33条第2句。"
    [.art33p1ReplyIn30Days]

@[legal_model] def pbocPiArt33p1Sent2Mapping : LegalModel.EnumerationMapping pbocPiArt33p1Sent2Model :=
  pbocPiArt33p1Sent2Model.mapSingleExplicit
    "国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复"
    [.art33p1ReplyIn30Days]

@[norm_projection] def pbocPiArt33p1Sent2Projection : LegalModel.EnumerationProjection pbocPiArt33p1Sent2Model :=
  pbocPiArt33p1Sent2Mapping.statement .duty "国务院银行业监督管理机构"
    (decode := pbocPiArt33p1Sent2Mapping.decodeExact
      "自收到建议之日起三十日内予以回复"
      "国务院银行业监督管理机构应当自收到建议之日起三十日内予以回复")
    (proceduralTiming := some "自收到建议之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def pbocPiArt34p1Model : LegalModel (List PbocPiNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_023", "2003-12-27"⟩ (.ordinary 34) "1"
    "当银行业金融机构出现支付困难，可能引发金融风险时，为了维护金融稳定，中国人民银行经国务院批准，有权对银行业金融机构进行检查监督。").literalModel
    "第34条规定支付困难可能引发金融风险时央行经国务院批准的直接检查监督权。"
    "仅核对第34条第1款。"
    [.art34p1DirectInspection]

@[legal_model] def pbocPiArt34p1Mapping : LegalModel.EnumerationMapping pbocPiArt34p1Model :=
  pbocPiArt34p1Model.mapSingleExplicit
    "当银行业金融机构出现支付困难，可能引发金融风险时，为了维护金融稳定，中国人民银行经国务院批准，有权对银行业金融机构进行检查监督"
    [.art34p1DirectInspection]

@[norm_projection] def pbocPiArt34p1Projection : LegalModel.EnumerationProjection pbocPiArt34p1Model :=
  pbocPiArt34p1Mapping.statement .authority "中国人民银行"
    (decode := pbocPiArt34p1Mapping.decodeExact
      "对银行业金融机构进行检查监督"
      "当银行业金融机构出现支付困难，可能引发金融风险时，为了维护金融稳定，中国人民银行经国务院批准，有权对银行业金融机构进行检查监督")
    (prerequisites := ["当银行业金融机构出现支付困难，可能引发金融风险时", "为了维护金融稳定", "经国务院批准"])

end CnLaw.Semantics.CentralBank.PolicyAndInspection
