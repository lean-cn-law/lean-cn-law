import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券交易：交易适格、禁止交易行为与短线交易

2019 年 12 月 28 日第二次修订，2020 年 3 月 1 日施行。原文取自 `corpus/securities_law.md`。
覆盖第 35 至 61 条：交易标的适格、限售与从业人员持股禁令、承销及受托服务禁买期、
短线交易六个月规则与收益归入、内幕交易、利用未公开信息交易、操纵市场八类手段、
虚假信息、损害客户利益、账户出借借用禁令与报告义务。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅标准逻辑公理。
-/

namespace CnLaw.Semantics.SecuritiesTrading

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art35p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 35, "1"⟩
  quotation := "证券交易当事人依法买卖的证券，必须是依法发行并交付的证券。"

@[legal_source] def art35p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 35, "2"⟩
  quotation := "非依法发行的证券，不得买卖。"

@[legal_source] def art36p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 36, "1"⟩
  quotation := "依法发行的证券，《中华人民共和国公司法》和其他法律对其转让期限有限制性规定的，在限定的期限内不得转让。"

@[legal_source] def art36p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 36, "2"⟩
  quotation := "上市公司持有百分之五以上股份的股东、实际控制人、董事、监事、高级管理人员，以及其他持有发行人首次公开发行前发行的股份或者上市公司向特定对象发行的股份的股东，转让其持有的本公司股份的，不得违反法律、行政法规和国务院证券监督管理机构关于持有期限、卖出时间、卖出数量、卖出方式、信息披露等规定，并应当遵守证券交易所的业务规则。"

@[legal_source] def art37p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 37, "1"⟩
  quotation := "公开发行的证券，应当在依法设立的证券交易所上市交易或者在国务院批准的其他全国性证券交易场所交易。"

@[legal_source] def art37p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 37, "2"⟩
  quotation := "非公开发行的证券，可以在证券交易所、国务院批准的其他全国性证券交易场所、按照国务院规定设立的区域性股权市场转让。"

@[legal_source] def art38 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 38, "1"⟩
  quotation := "证券在证券交易所上市交易，应当采用公开的集中交易方式或者国务院证券监督管理机构批准的其他方式。"

@[legal_source] def art39 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 39, "1"⟩
  quotation := "证券交易当事人买卖的证券可以采用纸面形式或者国务院证券监督管理机构规定的其他形式。"

@[legal_source] def art40p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 40, "1"⟩
  quotation := "证券交易场所、证券公司和证券登记结算机构的从业人员，证券监督管理机构的工作人员以及法律、行政法规规定禁止参与股票交易的其他人员，在任期或者法定限期内，不得直接或者以化名、借他人名义持有、买卖股票或者其他具有股权性质的证券，也不得收受他人赠送的股票或者其他具有股权性质的证券。"

@[legal_source] def art40p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 40, "2"⟩
  quotation := "任何人在成为前款所列人员时，其原已持有的股票或者其他具有股权性质的证券，必须依法转让。"

@[legal_source] def art40p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 40, "3"⟩
  quotation := "实施股权激励计划或者员工持股计划的证券公司的从业人员，可以按照国务院证券监督管理机构的规定持有、卖出本公司股票或者其他具有股权性质的证券。"

@[legal_source] def art41p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 41, "1"⟩
  quotation := "证券交易场所、证券公司、证券登记结算机构、证券服务机构及其工作人员应当依法为投资者的信息保密，不得非法买卖、提供或者公开投资者的信息。"

@[legal_source] def art41p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 41, "2"⟩
  quotation := "证券交易场所、证券公司、证券登记结算机构、证券服务机构及其工作人员不得泄露所知悉的商业秘密。"

@[legal_source] def art42p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 42, "1"⟩
  quotation := "为证券发行出具审计报告或者法律意见书等文件的证券服务机构和人员，在该证券承销期内和期满后六个月内，不得买卖该证券。"

@[legal_source] def art42p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 42, "2"⟩
  quotation := "除前款规定外，为发行人及其控股股东、实际控制人，或者收购人、重大资产交易方出具审计报告或者法律意见书等文件的证券服务机构和人员，自接受委托之日起至上述文件公开后五日内，不得买卖该证券。实际开展上述有关工作之日早于接受委托之日的，自实际开展上述有关工作之日起至上述文件公开后五日内，不得买卖该证券。"

@[legal_source] def art43 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 43, "1"⟩
  quotation := "证券交易的收费必须合理，并公开收费项目、收费标准和管理办法。"

@[legal_source] def art44p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 44, "1"⟩
  quotation := "上市公司、股票在国务院批准的其他全国性证券交易场所交易的公司持有百分之五以上股份的股东、董事、监事、高级管理人员，将其持有的该公司的股票或者其他具有股权性质的证券在买入后六个月内卖出，或者在卖出后六个月内又买入，由此所得收益归该公司所有，公司董事会应当收回其所得收益。但是，证券公司因购入包销售后剩余股票而持有百分之五以上股份，以及有国务院证券监督管理机构规定的其他情形的除外。"

@[legal_source] def art44p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 44, "2"⟩
  quotation := "前款所称董事、监事、高级管理人员、自然人股东持有的股票或者其他具有股权性质的证券，包括其配偶、父母、子女持有的及利用他人账户持有的股票或者其他具有股权性质的证券。"

@[legal_source] def art44p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 44, "3"⟩
  quotation := "公司董事会不按照第一款规定执行的，股东有权要求董事会在三十日内执行。公司董事会未在上述期限内执行的，股东有权为了公司的利益以自己的名义直接向人民法院提起诉讼。"

@[legal_source] def art44p4 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 44, "4"⟩
  quotation := "公司董事会不按照第一款的规定执行的，负有责任的董事依法承担连带责任。"

@[legal_source] def art45 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 45, "1"⟩
  quotation := "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院证券监督管理机构的规定，并向证券交易所报告，不得影响证券交易所系统安全或者正常交易秩序。"

@[legal_source] def art46 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 46, "1"⟩
  quotation := "申请证券上市交易，应当向证券交易所提出申请，由证券交易所依法审核同意，并由双方签订上市协议。"

@[legal_source] def art47p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 47, "1"⟩
  quotation := "申请证券上市交易，应当符合证券交易所上市规则规定的上市条件。"

@[legal_source] def art47p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 47, "2"⟩
  quotation := "证券交易所上市规则规定的上市条件，应当对发行人的经营年限、财务状况、最低公开发行比例和公司治理、诚信记录等提出要求。"

@[legal_source] def art48p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 48, "1"⟩
  quotation := "上市交易的证券，有证券交易所规定的终止上市情形的，由证券交易所按照业务规则终止其上市交易。"

@[legal_source] def art48p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 48, "2"⟩
  quotation := "证券交易所决定终止证券上市交易的，应当及时公告，并报国务院证券监督管理机构备案。"

@[legal_source] def art49 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 49, "1"⟩
  quotation := "对证券交易所作出的不予上市交易、终止上市交易决定不服的，可以向证券交易所设立的复核机构申请复核。"

@[legal_source] def art50 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 50, "1"⟩
  quotation := "禁止证券交易内幕信息的知情人和非法获取内幕信息的人利用内幕信息从事证券交易活动。"

@[legal_source] def art51 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 51, "1"⟩
  quotation := "证券交易内幕信息的知情人包括：\n（一）发行人及其董事、监事、高级管理人员；\n（二）持有公司百分之五以上股份的股东及其董事、监事、高级管理人员，公司的实际控制人及其董事、监事、高级管理人员；\n（三）发行人控股或者实际控制的公司及其董事、监事、高级管理人员；\n（四）由于所任公司职务或者因与公司业务往来可以获取公司有关内幕信息的人员；\n（五）上市公司收购人或者重大资产交易方及其控股股东、实际控制人、董事、监事和高级管理人员；\n（六）因职务、工作可以获取内幕信息的证券交易场所、证券公司、证券登记结算机构、证券服务机构的有关人员；\n（七）因职责、工作可以获取内幕信息的证券监督管理机构工作人员；\n（八）因法定职责对证券的发行、交易或者对上市公司及其收购、重大资产交易进行管理可以获取内幕信息的有关主管部门、监管机构的工作人员；\n（九）国务院证券监督管理机构规定的可以获取内幕信息的其他人员。"

@[legal_source] def art52p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 52, "1"⟩
  quotation := "证券交易活动中，涉及发行人的经营、财务或者对该发行人证券的市场价格有重大影响的尚未公开的信息，为内幕信息。"

@[legal_source] def art52p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 52, "2"⟩
  quotation := "本法第八十条第二款、第八十一条第二款所列重大事件属于内幕信息。"

@[legal_source] def art53p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 53, "1"⟩
  quotation := "证券交易内幕信息的知情人和非法获取内幕信息的人，在内幕信息公开前，不得买卖该公司的证券，或者泄露该信息，或者建议他人买卖该证券。"

@[legal_source] def art53p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 53, "2"⟩
  quotation := "持有或者通过协议、其他安排与他人共同持有公司百分之五以上股份的自然人、法人、非法人组织收购上市公司的股份，本法另有规定的，适用其规定。"

@[legal_source] def art53p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 53, "3"⟩
  quotation := "内幕交易行为给投资者造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art54p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 54, "1"⟩
  quotation := "禁止证券交易场所、证券公司、证券登记结算机构、证券服务机构和其他金融机构的从业人员、有关监管部门或者行业协会的工作人员，利用因职务便利获取的内幕信息以外的其他未公开的信息，违反规定，从事与该信息相关的证券交易活动，或者明示、暗示他人从事相关交易活动。"

@[legal_source] def art54p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 54, "2"⟩
  quotation := "利用未公开信息进行交易给投资者造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art55p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 55, "1"⟩
  quotation := "禁止任何人以下列手段操纵证券市场，影响或者意图影响证券交易价格或者证券交易量：\n（一）单独或者通过合谋，集中资金优势、持股优势或者利用信息优势联合或者连续买卖；\n（二）与他人串通，以事先约定的时间、价格和方式相互进行证券交易；\n（三）在自己实际控制的账户之间进行证券交易；\n（四）不以成交为目的，频繁或者大量申报并撤销申报；\n（五）利用虚假或者不确定的重大信息，诱导投资者进行证券交易；\n（六）对证券、发行人公开作出评价、预测或者投资建议，并进行反向证券交易；\n（七）利用在其他相关市场的活动操纵证券市场；\n（八）操纵证券市场的其他手段。"

@[legal_source] def art55p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 55, "2"⟩
  quotation := "操纵证券市场行为给投资者造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art56p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 56, "1"⟩
  quotation := "禁止任何单位和个人编造、传播虚假信息或者误导性信息，扰乱证券市场。"

@[legal_source] def art56p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 56, "2"⟩
  quotation := "禁止证券交易场所、证券公司、证券登记结算机构、证券服务机构及其从业人员，证券业协会、证券监督管理机构及其工作人员，在证券交易活动中作出虚假陈述或者信息误导。"

@[legal_source] def art56p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 56, "3"⟩
  quotation := "各种传播媒介传播证券市场信息必须真实、客观，禁止误导。传播媒介及其从事证券市场信息报道的工作人员不得从事与其工作职责发生利益冲突的证券买卖。"

@[legal_source] def art56p4 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 56, "4"⟩
  quotation := "编造、传播虚假信息或者误导性信息，扰乱证券市场，给投资者造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art57p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 57, "1"⟩
  quotation := "禁止证券公司及其从业人员从事下列损害客户利益的行为：\n（一）违背客户的委托为其买卖证券；\n（二）不在规定时间内向客户提供交易的确认文件；\n（三）未经客户的委托，擅自为客户买卖证券，或者假借客户的名义买卖证券；\n（四）为牟取佣金收入，诱使客户进行不必要的证券买卖；\n（五）其他违背客户真实意思表示，损害客户利益的行为。"

@[legal_source] def art57p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 57, "2"⟩
  quotation := "违反前款规定给客户造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art58 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 58, "1"⟩
  quotation := "任何单位和个人不得违反规定，出借自己的证券账户或者借用他人的证券账户从事证券交易。"

@[legal_source] def art59p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 59, "1"⟩
  quotation := "依法拓宽资金入市渠道，禁止资金违规流入股市。"

@[legal_source] def art59p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 59, "2"⟩
  quotation := "禁止投资者违规利用财政资金、银行信贷资金买卖证券。"

@[legal_source] def art60 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 60, "1"⟩
  quotation := "国有独资企业、国有独资公司、国有资本控股公司买卖上市交易的股票，必须遵守国家有关规定。"

@[legal_source] def art61 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 61, "1"⟩
  quotation := "证券交易场所、证券公司、证券登记结算机构、证券服务机构及其从业人员对证券交易中发现的禁止的交易行为，应当及时向证券监督管理机构报告。"


/-! ## 第 35 条 交易标的适格 -/

/-- 依法发行并交付的证券才可买卖。 -/
@[legal_model] def tradableSecurity (lawfullyIssued delivered : Bool) : Bool :=
  lawfullyIssued && delivered

theorem tradableSecurity_iff (i d : Bool) :
    tradableSecurity i d = true ↔ i = true ∧ d = true := by
  simp [tradableSecurity]

theorem unlawfullyIssued_not_tradable (d : Bool) :
    tradableSecurity false d = false := by
  cases d <;> rfl

/-! ## 第 36 条 转让限制 -/

/-- 法律对转让期限有限制性规定的，在限定期间内不得转让。 -/
@[legal_model] def transferPermitted (statutoryRestriction withinPeriod : Bool) : Bool :=
  !(statutoryRestriction && withinPeriod)

theorem transferPermitted_iff (r w : Bool) :
    transferPermitted r w = true ↔ (r = true → w = false) := by
  cases r <;> cases w <;> simp [transferPermitted]

/-! ## 第 37 条 交易场所 -/

/-- 公开发行证券在证券交易所或国务院批准的其他全国性交易场所交易；
非公开发行证券还可在区域性股权市场转让。 -/
@[legal_model] def tradingVenueAllowed (publicOffering : Bool) (exchange otherNational regional : Bool) : Bool :=
  if publicOffering then exchange || otherNational
  else exchange || otherNational || regional

theorem tradingVenueAllowed_iff (p e n r : Bool) :
    tradingVenueAllowed p e n r = true ↔
      (p = true → e = true ∨ n = true) ∧
      (p = false → e = true ∨ n = true ∨ r = true) := by
  cases p <;> cases e <;> cases n <;> cases r <;> simp [tradingVenueAllowed]

/-! ## 第 38 条 集中交易方式 -/

/-- 上市交易应当采用公开的集中交易方式或证监会批准的其他方式。 -/
@[legal_model] def tradingMethodLawful (centralized approvedOther : Bool) : Bool :=
  centralized || approvedOther

theorem tradingMethodLawful_iff (c a : Bool) :
    tradingMethodLawful c a = true ↔ c = true ∨ a = true := by
  simp [tradingMethodLawful]

/-! ## 第 40 条 特定人员持股禁令 -/

/-- 第 40 条第一款所列五类人员。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive RestrictedPerson where
  | exchangeStaff
  | brokerStaff
  | clearingStaff
  | regulatorStaff
  | otherStatutory
  deriving DecidableEq

/-- 在任期或者法定限期内，不得持有、买卖股票或者其他具有股权性质的证券。 -/
@[legal_model] def holdingProhibited (_ : RestrictedPerson) (duringPeriod : Bool) : Bool :=
  duringPeriod

theorem holdingProhibited_iff (p : RestrictedPerson) (d : Bool) :
    holdingProhibited p d = true ↔ d = true := by
  simp [holdingProhibited]

/-- 第 40 条第二款：任何人成为前款所列人员时，其原已持有的股票或者其他具有股权性质的
证券必须依法转让。`becomesListed` 为成为所列人员的事实，`held` 为成为时原已持有该类证券
的事实；两项同时成立时，强制转让义务被触发（返回 `true`）。 -/
@[legal_model] def mustTransferOnJoining (becomesListed held : Bool) : Bool :=
  becomesListed && held

theorem mustTransferOnJoining_iff (b h : Bool) :
    mustTransferOnJoining b h = true ↔ b = true ∧ h = true := by
  cases b <;> cases h <;> simp [mustTransferOnJoining]

/-- 反向对照：未成为所列人员、或成为时并未持有该类证券的，不触发强制转让义务。 -/
theorem mustTransferOnJoining_false_iff (b h : Bool) :
    mustTransferOnJoining b h = false ↔ b = false ∨ h = false := by
  cases b <;> cases h <;> simp [mustTransferOnJoining]

theorem mustTransferOnJoining_witness :
    mustTransferOnJoining true true = true ∧
    mustTransferOnJoining false false = false := by decide

/-- 第 40 条第三款：股权激励或员工持股计划的证券公司从业人员可依证监会规定持有、卖出本公司股票。 -/
@[legal_model] def esopExemption (brokerEmployee esopPlan compliant : Bool) : Bool :=
  brokerEmployee && esopPlan && compliant

theorem esopExemption_iff (b e c : Bool) :
    esopExemption b e c = true ↔ b = true ∧ e = true ∧ c = true := by
  simp [esopExemption, and_assoc]

/-! ## 第 42 条 证券服务机构及人员的禁买期 -/

/-- 第 42 条第一款：为证券发行出具审计报告、法律意见书等文件的机构和人员，
在承销期内及期满后六个月内不得买卖该证券。 -/
@[legal_model] def issuanceEngagementBlackout (inUnderwriting : Bool)
    (monthsAfterExpiry : Nat) : Bool :=
  inUnderwriting || decide (monthsAfterExpiry ≤ 6)

theorem issuanceEngagementBlackout_iff (w : Bool) (m : Nat) :
    issuanceEngagementBlackout w m = true ↔
      w = true ∨ m ≤ 6 := by
  simp [issuanceEngagementBlackout, decide_eq_true_eq, Bool.or_eq_true]

theorem issuance_blackout_six_months_in (m : Nat) (h : m ≤ 6) :
    issuanceEngagementBlackout false m = true := by
  simp [issuanceEngagementBlackout, h]

theorem issuance_blackout_seven_months_out :
    issuanceEngagementBlackout false 7 = false := by decide

/-- 第 42 条第二款：其他委托业务自接受委托之日起至文件公开后五日内不得买卖；
实际开展工作早于接受委托的，自实际开展工作之日起算。 -/
@[legal_model] def engagementBlackout (startDay publicDay today : Nat) : Bool :=
  decide (startDay ≤ today ∧ today ≤ publicDay + 5)

theorem engagementBlackout_iff (s p t : Nat) :
    engagementBlackout s p t = true ↔ s ≤ t ∧ t ≤ p + 5 := by
  simp [engagementBlackout, decide_eq_true_eq]

theorem engagement_blackout_boundary (s p : Nat) (hs : s ≤ p + 5) :
    engagementBlackout s p (p + 5) = true ∧
    engagementBlackout s p (p + 6) = false := by
  simp [engagementBlackout, hs]

/-! ## 第 44 条 短线交易六个月规则 -/

/-- 两次交易相隔不超过六个月（按月计），构成短线交易窗口。六个月含本数。 -/
@[legal_model] def shortSwingWindow (firstMonth secondMonth : Nat) : Bool :=
  decide (firstMonth ≤ secondMonth ∧ secondMonth ≤ firstMonth + 6)

theorem shortSwingWindow_iff (a b : Nat) :
    shortSwingWindow a b = true ↔ a ≤ b ∧ b ≤ a + 6 := by
  simp [shortSwingWindow, decide_eq_true_eq]

theorem short_swing_six_months_included (a : Nat) :
    shortSwingWindow a (a + 6) = true ∧ shortSwingWindow a (a + 7) = false := by
  simp [shortSwingWindow]

/-- 短线交易的所得收益：卖出价高于买入价的差额部分。 -/
@[legal_model] def shortSwingProfit (buyPrice sellPrice : Nat) : Nat :=
  if buyPrice < sellPrice then sellPrice - buyPrice else 0

theorem shortSwingProfit_positive_iff (b s : Nat) :
    0 < shortSwingProfit b s ↔ b < s := by
  by_cases h : b < s
  · simp [shortSwingProfit, h]
    omega
  · simp [shortSwingProfit, h]

theorem shortSwingProfit_zero_iff (b s : Nat) :
    shortSwingProfit b s = 0 ↔ s ≤ b := by
  by_cases h : b < s <;> simp [shortSwingProfit, h] <;> omega

/-- 第 44 条第一款：买入后六个月内卖出或卖出后六个月内又买入，收益归公司所有。 -/
@[legal_model] def shortSwingDisgorged (coveredPerson : Bool) (boughtThenSold soldThenBought : Bool) : Bool :=
  coveredPerson && (boughtThenSold || soldThenBought)

theorem shortSwingDisgorged_iff (c b s : Bool) :
    shortSwingDisgorged c b s = true ↔
      c = true ∧ (b = true ∨ s = true) := by
  simp [shortSwingDisgorged]

/-- 第 44 条第二款：持股范围包括配偶、父母、子女持有及利用他人账户持有着的证券。 -/
@[legal_model] def relatedHoldings (own spouse parents children viaOtherAccount : Nat) : Nat :=
  own + spouse + parents + children + viaOtherAccount

theorem relatedHoldings_eq_sum (a b c d e : Nat) :
    relatedHoldings a b c d e = a + b + c + d + e := rfl

theorem relatedHoldings_ge_own (a b c d e : Nat) :
    a ≤ relatedHoldings a b c d e := by
  unfold relatedHoldings; omega

/-- 证券公司因包销购入售后剩余股票而持有 5% 以上股份等情形除外。 -/
@[legal_model] def shortSwingExempt (underwriterUnsold : Bool) (otherCsrc : Bool) : Bool :=
  underwriterUnsold || otherCsrc

theorem shortSwingExempt_iff (u o : Bool) :
    shortSwingExempt u o = true ↔ u = true ∨ o = true := by
  simp [shortSwingExempt]

/-- 第 44 条第三款：公司董事会不按第一款规定执行的，股东有权要求董事会在三十日内执行。
`requestDay` 为股东提出请求之日，`boardDay` 为董事会实际执行之日；三十日期限自收到请求之
日起算，故事前执行（`boardDay < requestDay`）不属于按期履行。 -/
@[legal_model] def boardExecutionTimely (requestDay boardDay : Nat) : Bool :=
  decide (requestDay ≤ boardDay ∧ boardDay ≤ requestDay + 30)

theorem boardExecutionTimely_iff (r b : Nat) :
    boardExecutionTimely r b = true ↔ r ≤ b ∧ b ≤ r + 30 := by
  simp [boardExecutionTimely, decide_eq_true_eq]

/-- 起算日下界：在收到请求之日以前发生的“执行”不能算作收到请求后的三十日内执行。 -/
theorem board_execution_before_request_false (r b : Nat) (h : b < r) :
    boardExecutionTimely r b = false := by
  unfold boardExecutionTimely
  have hnot : ¬ (r ≤ b ∧ b ≤ r + 30) := by omega
  simp [hnot]

theorem board_30_day_boundary (r : Nat) :
    boardExecutionTimely r (r + 30) = true ∧
    boardExecutionTimely r (r + 31) = false ∧
    boardExecutionTimely r r = true := by
  simp [boardExecutionTimely]

/-- 第 44 条第三款：股东要求董事会执行，董事会三十日内未执行的，
股东可为公司利益以自己名义直接起诉。 -/
@[legal_model] def shareholderDerivativeSuit (requested executedWithin30 : Bool) : Bool :=
  requested && !executedWithin30

theorem shareholderDerivativeSuit_iff (r e : Bool) :
    shareholderDerivativeSuit r e = true ↔ r = true ∧ e = false := by
  cases r <;> cases e <;> simp [shareholderDerivativeSuit]

/-- 第 44 条第四款：董事会不执行收回义务的，负有责任的董事依法承担连带责任。 -/
@[legal_model] def liableDirector (boardFailed : Bool) : Bool := boardFailed

theorem liableDirector_iff (f : Bool) : liableDirector f = true ↔ f = true := Iff.rfl

/-! ## 第 45 条 程序化交易 -/

/-- 程序化交易须符合证监会规定、向证券交易所报告，且不得影响系统安全或正常交易秩序。 -/
@[legal_model] def programmaticTradingLawful (compliant : Bool) (reported : Bool)
    (affectsSystem : Bool) : Bool :=
  compliant && reported && !affectsSystem

theorem programmaticTradingLawful_iff (c r a : Bool) :
    programmaticTradingLawful c r a = true ↔
      c = true ∧ r = true ∧ a = false := by
  simp [programmaticTradingLawful, and_assoc]

theorem programmatic_trading_affects_system_barred (c r : Bool) :
    programmaticTradingLawful c r true = false := by
  cases c <;> cases r <;> rfl

/-! ## 第 50 至 53 条 内幕交易 -/

/-- 内幕信息的知情人外加大非法获取内幕信息的人。 -/
@[legal_model] def insiderSubject (knowledgeable : Bool) (illegalObtainer : Bool) : Bool :=
  knowledgeable || illegalObtainer

theorem insiderSubject_iff (k i : Bool) :
    insiderSubject k i = true ↔ k = true ∨ i = true := by
  simp [insiderSubject]

/-- 第 50、53 条：知情人或非法获取内幕信息的人，在内幕信息公开前，
不得买卖该公司证券、泄露信息或建议他人买卖。 -/
@[legal_model] def insiderConductLawful (insider disclosed traded leaked advised : Bool) : Bool :=
  !insider || disclosed || !(traded || leaked || advised)

theorem insiderConductLawful_iff (i d t l a : Bool) :
    insiderConductLawful i d t l a = true ↔
      i = false ∨ d = true ∨ (t = false ∧ l = false ∧ a = false) := by
  cases i <;> cases d <;> cases t <;> cases l <;> cases a <;>
    simp [insiderConductLawful]

/-- 第 51 条：九类内幕信息知情人。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive InsiderCategory where
  | issuerAndOfficers
  | majorShareholderAndAffiliates
  | controlledCompany
  | dutyOrBusinessAccess
  | acquirerOrMajorTransactionParty
  | marketInstitutionStaff
  | regulatorStaff
  | authorityStaff
  | otherCsrc
  deriving DecidableEq

/-- 第 51 条列举的九类均属内幕信息知情人。 -/
@[legal_model] def listedInsider : InsiderCategory → Bool
  | _ => true

theorem listedInsider_total (c : InsiderCategory) : listedInsider c = true := by
  cases c <;> rfl

@[legal_auxiliary "第 51 条九类知情人的完整列举，用于计数与成员核验"]
def insiderCategories : List InsiderCategory :=
  [.issuerAndOfficers, .majorShareholderAndAffiliates, .controlledCompany,
   .dutyOrBusinessAccess, .acquirerOrMajorTransactionParty, .marketInstitutionStaff,
   .regulatorStaff, .authorityStaff, .otherCsrc]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem insiderCategories_length : insiderCategories.length = 9 := by decide

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem insiderCategories_complete (c : InsiderCategory) : c ∈ insiderCategories := by
  cases c <;> simp [insiderCategories]

/-- 第 52 条：涉及发行人经营、财务或对其证券市场价格有重大影响、尚未公开的信息为内幕信息。 -/
@[legal_model] def insideInformation (material : Bool) (nonPublic : Bool) : Bool :=
  material && nonPublic

theorem insideInformation_iff (m n : Bool) :
    insideInformation m n = true ↔ m = true ∧ n = true := by
  simp [insideInformation]

/-- 第 52 条第二款：第八十条、第八十一条所列重大事件属于内幕信息。 -/
theorem statutoryMajorEvents_are_inside (majorEvent : Bool) :
    insideInformation majorEvent true = majorEvent := by
  cases majorEvent <;> rfl

@[legal_model] def insiderDamages (loss : Nat) : Nat := loss

theorem insiderDamages_eq (loss : Nat) : insiderDamages loss = loss := rfl

/-! ## 第 54 条 利用未公开信息交易 -/

/-- 特定机构从业人员、监管部门或行业协会工作人员，不得利用职务便利获取的内幕信息以外的
其他未公开信息，从事相关证券交易或明示、暗示他人从事相关交易。 -/
@[legal_model] def undisclosedInfoConductLawful (staff : Bool) (obtainedOther : Bool)
    (traded : Bool) (tipped : Bool) : Bool :=
  !(staff && obtainedOther) || !(traded || tipped)

theorem undisclosedInfoConductLawful_iff (s o t p : Bool) :
    undisclosedInfoConductLawful s o t p = true ↔
      s = false ∨ o = false ∨ (t = false ∧ p = false) := by
  cases s <;> cases o <;> cases t <;> cases p <;> simp [undisclosedInfoConductLawful]

/-! ## 第 55 条 操纵市场八类手段 -/

/-- 第 55 条列举的八类操纵手段。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive ManipulationKind where
  | fundAdvantageConcertedTrading
  | matchedOrders
  | selfControlledAccounts
  | frequentCancellation
  | falseInformationInducement
  | reverseTrading
  | otherMarketManipulation
  | otherMeans
  deriving DecidableEq

@[legal_model] def manipulationForbidden : ManipulationKind → Bool
  | _ => true

theorem manipulationForbidden_total (k : ManipulationKind) :
    manipulationForbidden k = true := by
  cases k <;> rfl

@[legal_auxiliary "第 55 条八类操纵手段的完整列举，用于计数与成员核验"]
def manipulationCategories : List ManipulationKind :=
  [.fundAdvantageConcertedTrading, .matchedOrders, .selfControlledAccounts,
   .frequentCancellation, .falseInformationInducement, .reverseTrading,
   .otherMarketManipulation, .otherMeans]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem manipulationCategories_length : manipulationCategories.length = 8 := by decide

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem manipulationCategories_complete (k : ManipulationKind) : k ∈ manipulationCategories := by
  cases k <;> simp [manipulationCategories]

/-- 影响或者意图影响证券交易价格或者交易量。 -/
@[legal_model] def manipulationPunishable (act : Bool) (affectedOrIntended : Bool) : Bool :=
  act && affectedOrIntended

theorem manipulationPunishable_iff (a e : Bool) :
    manipulationPunishable a e = true ↔ a = true ∧ e = true := by
  simp [manipulationPunishable]

/-! ## 第 56 条 虚假信息与信息误导 -/

/-- 第 56 条第一款、第二款：禁止编造、传播虚假信息或误导性信息扰乱市场；
特定机构及其从业人员不得作出虚假陈述或信息误导。 -/
@[legal_model] def falseInformationLawful (fabricatedSpread : Bool) (disrupted : Bool)
    (staffFalseStatement : Bool) : Bool :=
  !(fabricatedSpread && disrupted) && !staffFalseStatement

theorem falseInformationLawful_iff (f d s : Bool) :
    falseInformationLawful f d s = true ↔
      (f = false ∨ d = false) ∧ s = false := by
  cases f <;> cases d <;> cases s <;> simp [falseInformationLawful]

/-- 第 56 条第三款：传播媒介工作人员不得从事与其工作职责发生利益冲突的证券买卖。 -/
@[legal_model] def mediaConflictTrade (conflict : Bool) : Bool := conflict

theorem mediaConflictTrade_iff (c : Bool) :
    mediaConflictTrade c = true ↔ c = true := Iff.rfl

/-! ## 第 57 条 损害客户利益的五类行为 -/

/-- 第 57 条列举的五类损害客户利益行为。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive ClientHarmKind where
  | betrayalOfEntrustment
  | lateConfirmation
  | unauthorizedOrNominalTrading
  | churningForCommission
  | otherAgainstClientInterest
  deriving DecidableEq

@[legal_model] def clientHarmForbidden : ClientHarmKind → Bool
  | _ => true

theorem clientHarmForbidden_total (k : ClientHarmKind) :
    clientHarmForbidden k = true := by
  cases k <;> rfl

@[legal_auxiliary "第 57 条五类损害客户利益行为的完整列举，用于计数与成员核验"]
def clientHarmCategories : List ClientHarmKind :=
  [.betrayalOfEntrustment, .lateConfirmation, .unauthorizedOrNominalTrading,
   .churningForCommission, .otherAgainstClientInterest]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem clientHarmCategories_length : clientHarmCategories.length = 5 := by decide

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem clientHarmCategories_complete (k : ClientHarmKind) : k ∈ clientHarmCategories := by
  cases k <;> simp [clientHarmCategories]

/-- 第 57 条第二款：证券公司及其从业人员违反前款规定（实施第一款所列五类损害客户利益
行为之一），给客户造成损失的，应当依法承担赔偿责任。`kind` 为所实施的损害行为类型，
`violated` 为违反第一款的违法事实，`loss` 为客户实际损失金额；违法行为与损失同时成立时
赔偿责任被触发（返回 `true`）。 -/
@[legal_model] def clientHarmLiability (kind : ClientHarmKind) (violated : Bool) (loss : Nat) : Bool :=
  violated && clientHarmForbidden kind && decide (0 < loss)

theorem clientHarmLiability_iff (k : ClientHarmKind) (v : Bool) (loss : Nat) :
    clientHarmLiability k v loss = true ↔ v = true ∧ 0 < loss := by
  cases k <;> cases v <;> simp [clientHarmLiability, clientHarmForbidden, decide_eq_true_eq]

/-- 无违法事实即无赔偿责任：未违反第一款的，不承担第二款赔偿责任。 -/
theorem clientHarmLiability_false_of_lawful (k : ClientHarmKind) (loss : Nat) :
    clientHarmLiability k false loss = false := by
  cases k <;> simp [clientHarmLiability]

/-- 无损失即无赔偿责任：虽违反第一款但未给客户造成损失（`loss = 0`）的，不触发赔偿责任。 -/
theorem clientHarmLiability_false_of_no_loss (k : ClientHarmKind) (v : Bool) :
    clientHarmLiability k v 0 = false := by
  cases k <;> cases v <;> simp [clientHarmLiability]

theorem clientHarmLiability_witness :
    clientHarmLiability .betrayalOfEntrustment true 1 = true ∧
    clientHarmLiability .betrayalOfEntrustment false 100 = false ∧
    clientHarmLiability .churningForCommission true 0 = false := by decide

/-! ## 第 58、59、61 条 账户、资金与报告 -/

/-- 第 58 条：不得违反规定出借或借用他人证券账户从事证券交易。 -/
@[legal_model] def accountUseLawful (lending : Bool) (borrowing : Bool) : Bool :=
  !lending && !borrowing

theorem accountUseLawful_iff (l b : Bool) :
    accountUseLawful l b = true ↔ l = false ∧ b = false := by
  cases l <;> cases b <;> simp [accountUseLawful]

/-- 第 59 条第二款：禁止投资者违规利用财政资金、银行信贷资金买卖证券。
`fiscalOrCreditFunds` 为违规利用财政资金或银行信贷资金买卖证券的事实；该事实成立时
行为被禁止（返回 `true`），与同文件 `holdingProhibited` 的“触发即禁止”极性一致。 -/
@[legal_model] def publicFundsTradingProhibited (fiscalOrCreditFunds : Bool) : Bool :=
  fiscalOrCreditFunds

theorem publicFundsTradingProhibited_iff (f : Bool) :
    publicFundsTradingProhibited f = true ↔ f = true := by
  cases f <;> simp [publicFundsTradingProhibited]

/-- 反向对照：未利用财政资金或银行信贷资金买卖证券的，不属于本款禁止情形。 -/
theorem publicFundsTradingProhibited_false_iff (f : Bool) :
    publicFundsTradingProhibited f = false ↔ f = false := by
  cases f <;> simp [publicFundsTradingProhibited]

theorem publicFundsTradingProhibited_witness :
    publicFundsTradingProhibited true = true ∧
    publicFundsTradingProhibited false = false := by decide

/-- 第 61 条：发现禁止的交易行为，应当及时向证券监督管理机构报告。 -/
@[legal_model] def reportDuty (found : Bool) (reported : Bool) : Bool :=
  !found || reported

theorem reportDuty_iff (f r : Bool) :
    reportDuty f r = true ↔ (f = true → r = true) := by
  cases f <;> cases r <;> simp [reportDuty]

/-! ## 法源与模型登记 -/

@[legal_model] def moduleJudgments :=
  (
   tradableSecurity,
   transferPermitted,
   tradingVenueAllowed,
   tradingMethodLawful,
   holdingProhibited,
   mustTransferOnJoining,
   esopExemption,
   issuanceEngagementBlackout,
   engagementBlackout,
   shortSwingWindow,
   shortSwingProfit,
   shortSwingDisgorged,
   relatedHoldings,
   shortSwingExempt,
   boardExecutionTimely,
   shareholderDerivativeSuit,
   liableDirector,
   programmaticTradingLawful,
   insiderSubject,
   insiderConductLawful,
   listedInsider,
   insideInformation,
   insiderDamages,
   undisclosedInfoConductLawful,
   manipulationForbidden,
   manipulationPunishable,
   falseInformationLawful,
   mediaConflictTrade,
   clientHarmForbidden,
   clientHarmLiability,
   accountUseLawful,
   publicFundsTradingProhibited,
   reportDuty)

@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art53p1
      methods := [.literal, .systematic]
      supporting :=
        [⟨art50, .relatedProvision, "第五十条禁止知情人或非法获取内幕信息的人利用内幕信息交易。"⟩,
         ⟨art51, .relatedProvision, "第五十一条列举九类内幕信息知情人。"⟩,
         ⟨art52p1, .relatedProvision, "第五十二条界定内幕信息。"⟩,
         ⟨art54p1, .relatedProvision, "第五十四条禁止利用内幕信息以外的其他未公开信息交易。"⟩]
      conclusion := "内幕信息的知情人和非法获取内幕信息的人，在内幕信息公开前，不得买卖该公司证券，或者泄露该信息，或者建议他人买卖该证券；违反者应依法赔偿投资者损失。"
      scopeNote := "只判定第 53 条第一款的禁止事项组合，不判断内幕信息认定与主观状态。"
      assumptions := ["知情人身份、信息是否公开及交易、泄露、建议行为作为外部事实输入。"]
      externalFacts := ["知情人身份、内幕信息及其公开时点、买卖与泄露行为。"] }
    moduleJudgments
end CnLaw.Semantics.SecuritiesTrading
