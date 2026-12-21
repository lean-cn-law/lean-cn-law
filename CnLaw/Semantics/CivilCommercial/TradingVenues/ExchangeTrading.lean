import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国证券法》交易场所职能与集中交易
2019-12-28 修订，2020-03-01 施行。第 97、98 条及第 106 至 109 条选段。
每次核对同一场所、同一事项，按各段指定角色输入事实。角色或记录归属
不明、矛盾或超出该角色时，将该段的事实全部置为未定。否定仅针对所问条件。
-/

namespace CnLaw.Semantics.TradingVenues.ExchangeTrading
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第97条的两种主体路径。后一类须另查批准事实。 -/
@[legal_model, legal_non_action] inductive Venue where
  | exchange
  | otherNational
  deriving DecidableEq

@[legal_model] def tierVenues : LegalModel (List Venue) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 97 "1"
        "证券交易所、国务院批准的其他全国性证券交易场所"
     methods := [.literal]
     conclusion := "区分交易所与须经国务院批准的其他全国性场所。"
     scopeNote := "后者登记场所类别，批准状态由个案另查。" },
   [.exchange, .otherNational]⟩

@[legal_model] def venueTerms : LegalModel.EnumerationMapping tierVenues :=
  { entries := [("证券交易所", [.exchange]), ("国务院批准的其他全国性证券交易场所", [.otherNational])] }

@[legal_model, legal_organization_use] def venueAuthority : OrganizationReferences venueTerms :=
  ⟨fun v => match v with
    | .exchange => none
    | .otherNational => some (.organization stateCouncilOrgId)⟩

/-- 分层授权的主体条件。场所类型不明或不在两类内均传 none。 -/
@[legal_model] def tierAuthority : LegalModel (Option Venue → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 97 "1"
        "证券交易所、国务院批准的其他全国性证券交易场所可以根据证券品种、行业特点、公司规模等因素设立不同的市场层次。"
     methods := [.literal]
     conclusion := "已确认为交易所即符合主体条件，其他全国性场所另查国务院批准。"
     scopeNote := "仅查分层授权的主体，不判断分层因素是否适当或是否必须分层。" },
   fun venue approved => match venue with
   | none => .undetermined
   | some .exchange => .established
   | some .otherNational => approved⟩

theorem exchange_tier_approval (a : FactStatus) :
    tierAuthority.expected (some .exchange) a = .established ∧
    tierAuthority.expected (some .otherNational) a = a ∧
    tierAuthority.expected none a = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_model] def regionalAuthority : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 98 "1" "按照国务院规定设立的区域性股权市场"
     methods := [.literal]
     conclusion := "设立所依据规定的制定机关为国务院。"
     scopeNote := "不推定国务院逐家批准。" }, [stateCouncilOrgId]⟩

@[legal_model] def regionalTerm : LegalModel.EnumerationMapping regionalAuthority :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def regionalRef : OrganizationReferences regionalTerm :=
  ⟨fun id => some (.organization id)⟩

/-- 区域性股权市场按国务院规定设立且涉及非公开发行证券的发行或转让时，符合场所设施服务范围。 -/
@[legal_model] def regionalScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 98 "1"
        "按照国务院规定设立的区域性股权市场为非公开发行证券的发行、转让提供场所和设施，具体管理办法由国务院规定。"
     methods := [.literal]
     conclusion := "区域性股权市场按国务院规定设立且涉及非公开发行证券的发行或转让时，符合场所设施服务范围。"
     scopeNote := "只核本条列明的服务范围，不判断具体业务获准。" },
   fun formed nonpublic issue transfer => (formed.and nonpublic).and (issue.or transfer)⟩

theorem exchange_regionalScope_criteria (f n i t : FactStatus) :
    (regionalScope.expected f n i t = .established ↔
      f = .established ∧ n = .established ∧ (i = .established ∨ t = .established)) ∧
    (regionalScope.expected f n i t = .negated ↔
      f = .negated ∨ n = .negated ∨ (i = .negated ∧ t = .negated)) := by
  cases f <;> cases n <;> cases i <;> cases t <;> decide

/-- 投资者须与同一证券公司签约、实名开户并委托该公司代买卖。 -/
@[legal_model] def mandate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 106 "1"
        "投资者应当与证券公司签订证券交易委托协议，并在证券公司实名开立账户，以书面、电话、自助终端、网络等方式，委托该证券公司代其买卖证券。"
     methods := [.literal]
     conclusion := "投资者须与同一证券公司签约、实名开户并委托该公司代买卖。"
     scopeNote := "核对委托关系的三项要求。委托方式开放，不据渠道名称拒绝委托。" },
   fun agreement realAccount instruction => (agreement.and realAccount).and instruction⟩

theorem exchange_mandate_criteria (a r i : FactStatus) :
    (mandate.expected a r i = .established ↔
      a = .established ∧ r = .established ∧ i = .established) ∧
    (mandate.expected a r i = .negated ↔
      a = .negated ∨ r = .negated ∨ i = .negated) := by
  cases a <;> cases r <;> cases i <;> decide

/-- 证券公司为投资者开户时未按规定核对身份信息，构成核对义务遗漏。 -/
@[legal_model] def identityOmission :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 107 "1"
        "证券公司为投资者开立账户，应当按照规定对投资者提供的身份信息进行核对。"
     methods := [.literal]
     conclusion := "证券公司为投资者开户时未按规定核对身份信息，构成核对义务遗漏。"
     scopeNote := "核对行为与身份信息客观真伪分开。" },
   fun opening verified => opening.and verified.not⟩

theorem exchange_identityOmission_criteria (o v : FactStatus) :
    (identityOmission.expected o v = .established ↔
      o = .established ∧ v = .negated) ∧
    (identityOmission.expected o v = .negated ↔
      o = .negated ∨ v = .established) := by
  cases o <;> cases v <;> decide

/-- 证券公司将投资者账户提供给他人使用即触及禁令。 -/
@[legal_model] def accountDiversion :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 107 "2"
        "证券公司不得将投资者的账户提供给他人使用。"
     methods := [.literal]
     conclusion := "证券公司将投资者账户提供给他人使用即触及禁令。"
     scopeNote := "分别核实提供账户及供他人使用的用途，不要求他人已交易。" },
   fun provided forOthersUse => provided.and forOthersUse⟩

theorem exchange_accountDiversion_criteria (p f : FactStatus) :
    (accountDiversion.expected p f = .established ↔
      p = .established ∧ f = .established) ∧
    (accountDiversion.expected p f = .negated ↔
      p = .negated ∨ f = .negated) := by
  cases p <;> cases f <;> decide

/-- 投资者交易时未使用实名开立的账户即不符合本款。 -/
@[legal_model] def tradingAccountBreach :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 107 "3"
        "投资者应当使用实名开立的账户进行交易。"
     methods := [.literal]
     conclusion := "投资者交易时未使用实名开立的账户即不符合本款。"
     scopeNote := "核查实际使用的账户，不能从曾经实名开户推定。" },
   fun trading realName => trading.and realName.not⟩

theorem exchange_tradingAccountBreach_criteria (t r : FactStatus) :
    (tradingAccountBreach.expected t r = .established ↔
      t = .established ∧ r = .negated) ∧
    (tradingAccountBreach.expected t r = .negated ↔
      t = .negated ∨ r = .established) := by
  cases t <;> cases r <;> decide

/-- 已办妥委托手续仍可能遗漏开户核对，或交易时另用非实名账户。 -/
theorem exchange_mandate_independence (verified usedReal : FactStatus) :
    mandate.expected .established .established .established = .established ∧
    identityOmission.expected .established verified = verified.not ∧
    tradingAccountBreach.expected .established usedReal = usedReal.not := by
  cases verified <;> cases usedReal <;> decide

/-- 证券公司申报须有相应投资者委托且按交易规则申报。 -/
@[legal_model] def orderSubmission :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 108 "1"
        "证券公司根据投资者的委托，按照证券交易规则提出交易申报，参与证券交易所场内的集中交易，并根据成交结果承担相应的清算交收责任。"
     methods := [.literal]
     conclusion := "证券公司申报须有相应投资者委托且按交易规则申报。"
     scopeNote := "仅核场内集中交易的申报要求，不判断成交效力。" },
   fun instruction compliantFiling => instruction.and compliantFiling⟩

theorem exchange_orderSubmission_criteria (i c : FactStatus) :
    (orderSubmission.expected i c = .established ↔
      i = .established ∧ c = .established) ∧
    (orderSubmission.expected i c = .negated ↔
      i = .negated ∨ c = .negated) := by
  cases i <;> cases c <;> decide

/-- 登记结算机构须按规则与证券公司完成证券和资金交收并为其客户办理登记过户。 -/
@[legal_model] def settlementPerformance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 108 "1"
        "证券登记结算机构根据成交结果，按照清算交收规则，与证券公司进行证券和资金的清算交收，并为证券公司客户办理证券的登记过户手续。"
     methods := [.literal]
     conclusion := "登记结算机构须按规则与证券公司完成证券和资金交收并为其客户办理登记过户。"
     scopeNote := "以已有成交结果为场景。前两项分别核实按成交结果和规则办理的证券、资金清算交收。" },
   fun securities funds transfer => (securities.and funds).and transfer⟩

theorem exchange_settlementPerformance_criteria (s f t : FactStatus) :
    (settlementPerformance.expected s f t = .established ↔
      s = .established ∧ f = .established ∧ t = .established) ∧
    (settlementPerformance.expected s f t = .negated ↔
      s = .negated ∨ f = .negated ∨ t = .negated) := by
  cases s <;> cases f <;> cases t <;> decide

/-- 交易所须实时公布即时行情，并按交易日制作并公布行情表。 -/
@[legal_model] def marketDisclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 109 "1"
        "证券交易所应当为组织公平的集中交易提供保障，实时公布证券交易即时行情，并按交易日制作证券市场行情表，予以公布。"
     methods := [.literal]
     conclusion := "交易所须实时公布即时行情，并按交易日制作并公布行情表。"
     scopeNote := "分别核实即时公布、按交易日制作、行情表公布。已公布的表也可能未按交易日制作。" },
   fun live dailyMade published => (live.and dailyMade).and published⟩

theorem exchange_marketDisclosure_criteria (l d p : FactStatus) :
    (marketDisclosure.expected l d p = .established ↔
      l = .established ∧ d = .established ∧ p = .established) ∧
    (marketDisclosure.expected l d p = .negated ↔
      l = .negated ∨ d = .negated ∨ p = .negated) := by
  cases l <;> cases d <;> cases p <;> decide

/-- 拟发布证券交易即时行情，未经交易所许可即受禁止。 -/
@[legal_model] def quoteBar :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 109 "2"
        "未经证券交易所许可，任何单位和个人不得发布证券交易即时行情。"
     methods := [.literal]
     conclusion := "拟发布证券交易即时行情，未经交易所许可即受禁止。"
     scopeNote := "核对任何单位或个人的发布计划，不把取得许可等同于全面合法。" },
   fun publication licensed => publication.and licensed.not⟩

theorem exchange_quoteBar_criteria (p l : FactStatus) :
    (quoteBar.expected p l = .established ↔
      p = .established ∧ l = .negated) ∧
    (quoteBar.expected p l = .negated ↔
      p = .negated ∨ l = .established) := by
  cases p <;> cases l <;> decide

/-- 同一委托已经发出且已实名开户。签约与按规则申报仍须分别核查。 -/
theorem exchange_instruction_stages (signed filed : FactStatus) :
    (mandate.expected signed .established .established,
     orderSubmission.expected .established filed) = (signed, filed) := by
  cases signed <;> cases filed <;> decide

/-- 交易所履行行情公布义务，不足以确定第三人能否发布。 -/
theorem exchange_redistribution_permission (permission : FactStatus) :
    marketDisclosure.expected .established .established .established = .established ∧
    quoteBar.expected .established permission = permission.not := by
  cases permission <;> decide

example : venueAuthority.referent .exchange = none := rfl
example : venueAuthority.referent .otherNational = some (.organization stateCouncilOrgId) := rfl
example (id : OrgId) : regionalRef.referent id = some (.organization id) := rfl
example : tierVenues.expected = [.exchange, .otherNational] := rfl
example : regionalAuthority.expected = [stateCouncilOrgId] := rfl
example : settlementPerformance.expected .established .negated .established = .negated := rfl
example : quoteBar.expected .established .undetermined = .undetermined := rfl

-- 按原文顺序锁定每个主法源和全部支持法源的位置。
example :
    [tierVenues.reading,
     tierAuthority.reading,
     regionalAuthority.reading,
     regionalScope.reading,
     mandate.reading,
     identityOmission.reading,
     accountDiversion.reading,
     tradingAccountBreach.reading,
     orderSubmission.reading,
     settlementPerformance.reading,
     marketDisclosure.reading,
     quoteBar.reading].map (fun r =>
      ((r.source.provision.article, r.source.provision.paragraph),
       r.supporting.map fun h => (h.source.provision.article, h.source.provision.paragraph))) =
    [((97, "1"), []),
     ((97, "1"), []),
     ((98, "1"), []),
     ((98, "1"), []),
     ((106, "1"), []),
     ((107, "1"), []),
     ((107, "2"), []),
     ((107, "3"), []),
     ((108, "1"), []),
     ((108, "1"), []),
     ((109, "1"), []),
     ((109, "2"), [])] := rfl

-- 任一定位误用修订日都会使本断言失败，包括与实际发布模型共用的第 109 条第 2 款。
-- 版别一致只用于定位，不代表已有唯一经审核的快照。
example : ∀ p ∈ [tierVenues.reading.source.provision, tierAuthority.reading.source.provision,
    regionalAuthority.reading.source.provision, regionalScope.reading.source.provision,
    mandate.reading.source.provision, identityOmission.reading.source.provision,
    accountDiversion.reading.source.provision, tradingAccountBreach.reading.source.provision,
    orderSubmission.reading.source.provision, settlementPerformance.reading.source.provision,
    marketDisclosure.reading.source.provision, quoteBar.reading.source.provision],
    p.law = .registered "cn_03_013" ∧ p.edition = "2020-03-01" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

example : quoteBar.reading.source.provision =
    ⟨.registered "cn_03_013", "2020-03-01", 109, "2"⟩ := rfl

end CnLaw.Semantics.TradingVenues.ExchangeTrading
