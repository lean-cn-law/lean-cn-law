import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券存管、登记与交收保障
2019-12-28 修订，2020-03-01 施行。第150、151、155、157至159条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html

逐笔核查。涉及机构的角色均指证券登记结算机构。主体不符或证据冲突时，
将相应主体或事实记为未定。缺项只指所查要求尚未做到，不裁判责任。
-/
namespace CnLaw.Semantics.SecuritiesSettlement.CustodyAndDelivery
open CnLaw CnLaw.Organization

/-- 外部核定的适用域。只有确定在域内才输出判断。 -/
@[legal_auxiliary "对三值数据按已核实的输入范围屏蔽结果"]
private def scopedFact (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "三值析取的肯定条件"]
private theorem eitherYes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的肯定条件"]
private theorem notYes (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

/-- 两条交易路径。后一类须同时满足全国性和国务院批准。 -/
@[legal_model, legal_non_action] inductive Venue where
  | exchange | otherApprovedNational
  deriving DecidableEq

@[legal_model] def venues : LegalModel (List Venue) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 150 "1"
       "证券交易所或者国务院批准的其他全国性证券交易场所"
     methods := [.literal]
     conclusion := "批准限定其他全国性证券交易场所。"
     scopeNote := "只列触发全部存管的场所。" },
   [.exchange, .otherApprovedNational]⟩

@[legal_model] def venueTerms : LegalModel.EnumerationMapping venues where
  entries := [("证券交易所", [.exchange]), ("国务院批准的其他全国性证券交易场所", [.otherApprovedNational])]

@[legal_model] def custody : LegalModel ((Venue → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 150 "1"
       "在证券交易所或者国务院批准的其他全国性证券交易场所交易的证券，应当全部存管在证券登记结算机构。"
     methods := [.literal]
     conclusion := "任一路径有交易即要求全部存管，另查是否有缺口。"
     scopeNote := "逐只证券，不推断其他场所的规则。"
     externalFacts := ["按场所核定交易，全部存管于证券登记结算机构的事实。"] },
   fun traded full =>
     let duty := venues.expected.foldr (fun v r => (traded v).or r) FactStatus.negated
     (duty, duty.and full.not)⟩

theorem securities_custody_status (t : Venue → FactStatus) (full : FactStatus) :
    custody.expected t full =
      let traded := (t .exchange).or (t .otherApprovedNational)
      (traded, traded.and full.not) := by
  have h (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  simp only [custody, venues, List.foldr, h]

-- 交易已核。存管待核时不能排除缺口，明确未全部存管才确认缺口。
example : custody.expected (fun _ => .established) .undetermined =
    (.established, .undetermined) := rfl

example : custody.expected (fun _ => .established) .negated =
    (.established, .established) := rfl

theorem custody_routes_iff (t : Venue → FactStatus) (f : FactStatus) :
    ((custody.expected t f).1 = .established ↔
      t .exchange = .established ∨ t .otherApprovedNational = .established) ∧
    ((custody.expected t f).2 = .established ↔
      (t .exchange = .established ∨ t .otherApprovedNational = .established) ∧ f = .negated) := by
  simp [custody, venues, eitherYes, FactStatus.and_eq_established_iff, notYes]

theorem custody_unverified_route (f : FactStatus) :
    (custody.expected (fun | .exchange => .negated | .otherApprovedNational => .undetermined) f).1 =
      .undetermined := rfl

@[legal_model] def holderRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 151 "2"
       "证券登记结算机构应当根据证券登记结算的结果，确认证券持有人持有证券的事实，提供证券持有人登记资料。"
     methods := [.literal]
     conclusion := "分别查确认持有事实、提供登记资料是否依据登记结算结果。"
     scopeNote := "两项履行独立核查，不用一项推定另一项。"
     externalFacts := ["机构身份、确认、提供两项行为各自是否发生、各自所据是否为登记结算结果。"] },
   fun agency confirmed basis supplied source =>
     (scopedFact agency (basis.and confirmed), scopedFact agency (source.and supplied))⟩

theorem holder_record_status (agency confirmed basis supplied source : FactStatus) :
    holderRecord.expected agency confirmed basis supplied source =
      if agency = .established then (basis.and confirmed, source.and supplied)
      else (.undetermined, .undetermined) := by
  cases agency <;> rfl

-- 提供资料的依据待核，不影响已核实的确认行为，也不能据此否定提供项。
example : holderRecord.expected .established .established .established .established .undetermined =
    (.established, .undetermined) := rfl

theorem holder_record_checks (c b s t : FactStatus) :
    let r := holderRecord.expected .established c b s t
    (r.1 = .established ↔ b = .established ∧ c = .established) ∧
    (r.2 = .established ↔ t = .established ∧ s = .established) := by
  exact ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem holder_record_scope (a c b s t : FactStatus) (h : a ≠ .established) :
    holderRecord.expected a c b s t = (.undetermined, .undetermined) := by
  simp [holderRecord, scopedFact, h]

@[legal_model] def fundCustody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 155 "1"
       "证券结算风险基金应当存入指定银行的专门账户，实行专项管理。"
     methods := [.literal]
     conclusion := "指定银行与专门账户须同时满足，另查专项管理。"
     scopeNote := "只查证券结算风险基金的实际保管。"
     externalFacts := ["存入的银行是否指定、账户是否专用、是否专项管理。"] },
   fun designated special managed => (designated.and special, managed)⟩

@[legal_model] def fundRecourse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 155 "2"
       "证券登记结算机构以证券结算风险基金赔偿后，应当向有关责任人追偿。"
     methods := [.literal]
     conclusion := "以该基金赔偿后触发追偿义务，另核对有关责任人的追偿是否仍缺。"
     scopeNote := "追偿行为不要求已经追回款项。"
     externalFacts := ["机构身份、已用基金赔偿、赔偿后向有关责任人追偿的事实。"] },
   fun agency paid pursued =>
     if paid = .negated ∧ pursued = .established then (.undetermined, .undetermined)
     else (scopedFact agency paid, scopedFact agency (paid.and pursued.not))⟩

theorem settlement_fund_status (designated special managed : FactStatus) :
    (fundCustody.expected designated special managed).1 = designated.and special ∧
    (fundCustody.expected designated special managed).2 = managed := by
  exact ⟨rfl, rfl⟩

-- 只改变专项管理，指定银行专户存放仍成立。
example : fundCustody.expected .established .established .negated =
    (.established, .negated) := rfl

example : fundCustody.expected .established .established .established =
    (.established, .established) := rfl

theorem settlement_fund_controls (d s m : FactStatus) :
    fundCustody.expected d s m = (.established, .established) ↔
      (d = .established ∧ s = .established) ∧ m = .established := by
  simp [fundCustody, FactStatus.and_eq_established_iff]

theorem settlement_recourse_status (agency paid pursued : FactStatus) :
    fundRecourse.expected agency paid pursued =
      if agency = .established then
        if paid = .negated ∧ pursued = .established then (.undetermined, .undetermined)
        else (paid, paid.and pursued.not)
      else (.undetermined, .undetermined) := by
  cases agency <;> cases paid <;> cases pursued <;> decide

example : fundRecourse.expected .established .negated .negated = (.negated, .negated) := rfl

theorem settlement_recourse_gap (a p r : FactStatus) :
    (fundRecourse.expected a p r).2 = .established ↔
      a = .established ∧ p = .established ∧ r = .negated := by
  cases a <;> cases p <;> cases r <;> decide

-- 否认赔偿却确认在该次赔偿后追偿，两项退回核对。
theorem settlement_recourse_conflict (a : FactStatus) :
    fundRecourse.expected a .negated .established = (.undetermined, .undetermined) := by
  cases a <;> decide

theorem settlement_recourse_after_payment (m r : FactStatus) :
    fundCustody.expected .negated .established m = (.negated, m) ∧
    fundRecourse.expected .established .established r = (.established, r.not) := by
  cases r <;> exact ⟨rfl, rfl⟩

@[legal_model] def brokerRoute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 157 "1"
       "投资者委托证券公司进行证券交易，应当通过证券公司申请在证券登记结算机构开立证券账户。"
     methods := [.literal]
     conclusion := "委托交易触发经证券公司申请的义务，另查是否缺少该申请。"
     scopeNote := "只核投资者申请路径，不判断开户结果。"
     externalFacts := ["投资者身份、委托证券公司交易、经证券公司向登记结算机构申请开户。"] },
   fun investor entrusted applied =>
     (scopedFact investor entrusted, scopedFact investor (entrusted.and applied.not))⟩

/-- 证件证明的身份，限本款所列。 -/
@[legal_model, legal_non_action] inductive Identity where
  | citizen | legalPerson | partnership
  deriving DecidableEq

@[legal_model] def identities : LegalModel (List Identity) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 157 "2"
       "中华人民共和国公民、法人、合伙企业"
     methods := [.literal]
     conclusion := "对申请人本人的身份证明逐类核实。"
     scopeNote := "只列通常证件要求中的身份类别。" },
   [.citizen, .legalPerson, .partnership]⟩

@[legal_model] def identityTerms : LegalModel.EnumerationMapping identities where
  entries := [("中华人民共和国公民", [.citizen]), ("法人", [.legalPerson]), ("合伙企业", [.partnership])]

@[legal_model] def documents :
    LegalModel (FactStatus → FactStatus → (Identity → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 157 "2"
       "投资者申请开立账户，应当持有证明中华人民共和国公民、法人、合伙企业身份的合法证件。国家另有规定的除外。"
     methods := [.literal]
     conclusion := "申请开户且无国家另规例外时适用通常证件要求。各类合法证明均无才确认缺证。"
     scopeNote := "首项为通常要求适用，次项为该要求适用且缺证。例外下另规内容另核。"
     externalFacts := ["申请人系申请开户的投资者、国家另规例外适用、持有证明本人相应身份的合法证件。"] },
   fun applicant exception proof =>
     let hasProof := identities.expected.foldr (fun i r => (proof i).or r) FactStatus.negated
     (scopedFact applicant exception.not, scopedFact applicant (exception.not.and hasProof.not))⟩

theorem broker_application_status (investor entrusted applied : FactStatus) :
    brokerRoute.expected investor entrusted applied =
      if investor = .established then (entrusted, entrusted.and applied.not)
      else (.undetermined, .undetermined) := by
  cases investor <;> rfl

example : brokerRoute.expected .established .negated .negated = (.negated, .negated) := rfl

theorem securities_document_status (applicant exception : FactStatus) (p : Identity → FactStatus) :
    documents.expected applicant exception p =
      if applicant = .established then
        let valid := (p .citizen).or ((p .legalPerson).or (p .partnership))
        (exception.not, exception.not.and valid.not)
      else (.undetermined, .undetermined) := by
  have h (x : FactStatus) : x.or .negated = x := by cases x <;> rfl
  cases applicant <;> simp only [documents, identities, List.foldr, h] <;> rfl

-- 合法证件满足通常要求，要求本身仍适用。
example : documents.expected .established .negated
    (fun | .citizen => .established | _ => .negated) = (.established, .negated) := rfl

theorem broker_application_gap (a e p : FactStatus) :
    (brokerRoute.expected a e p).2 = .established ↔
      a = .established ∧ e = .established ∧ p = .negated := by
  cases a <;> cases e <;> cases p <;> decide

theorem securities_document_gap (x : FactStatus) (p : Identity → FactStatus) :
    (documents.expected .established x p).2 = .established ↔
      x = .negated ∧ p .citizen = .negated ∧ p .legalPerson = .negated ∧
        p .partnership = .negated := by
  simp [documents, identities, scopedFact, FactStatus.and_eq_established_iff,
    notYes, FactStatus.or_eq_negated_iff]

-- 已委托交易却自行申请，证件例外不改变申请路径。
theorem securities_exception_scope (p : Identity → FactStatus) :
    documents.expected .established .established p = (.negated, .negated) ∧
    brokerRoute.expected .established .established .negated = (.established, .established) := by
  exact ⟨rfl, rfl⟩

theorem securities_pending_exception (x : FactStatus) :
    documents.expected .established x (fun _ => .negated) = (x.not, x.not) := by
  cases x <;> decide

/-- 货银对付中须足额交付的两端。 -/
@[legal_model, legal_non_action] inductive Delivery where
  | securities | funds
  deriving DecidableEq

@[legal_model] def legs : LegalModel (List Delivery) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 158 "2"
       "证券和资金"
     methods := [.literal]
     conclusion := "证券与资金均须足额。"
     scopeNote := "仅列交付对象，另查担保。" },
   [.securities, .funds]⟩

@[legal_model] def legTerms : LegalModel.EnumerationMapping legs where
  entries := [("证券", [.securities]), ("资金", [.funds])]

@[legal_model] def netRequirements :
    LegalModel (FactStatus → FactStatus → FactStatus → (Delivery → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 158 "2"
       "证券登记结算机构为证券交易提供净额结算服务时，应当要求结算参与人按照货银对付的原则，足额交付证券和资金，并提供交收担保。"
     methods := [.literal]
     conclusion := "提供净额结算即须向参与人提出要求。缺货银对付、任一端足额交付或担保要求均为缺项。"
     scopeNote := "只查机构提出要求，不判断参与人是否履行。"
     externalFacts := ["机构身份、提供净额结算、要求货银对付、分别要求足额交付、要求提供交收担保。"] },
   fun agency net dvp full guarantee =>
     let complete := dvp.and ((FactStatus.all (legs.expected.map full)).and guarantee)
     (scopedFact agency net, scopedFact agency (net.and complete.not))⟩

theorem net_settlement_status (agency net dvp : FactStatus) (full : Delivery → FactStatus)
    (guarantee : FactStatus) :
    netRequirements.expected agency net dvp full guarantee =
      if agency = .established then
        let both := (full .securities).and (full .funds)
        (net, net.and (dvp.and (both.and guarantee)).not)
      else (.undetermined, .undetermined) := by
  cases agency <;> simp only [netRequirements, legs, List.map, FactStatus.all,
    FactStatus.and_established] <;> rfl

example : netRequirements.expected .established .negated .negated
    (fun _ => .negated) .negated = (.negated, .negated) := rfl

theorem net_settlement_omission (d g : FactStatus) (f : Delivery → FactStatus) :
    (netRequirements.expected .established .established d f g).2 = .established ↔
      d = .negated ∨ (f .securities = .negated ∨ f .funds = .negated) ∨ g = .negated := by
  generalize hs : f .securities = s
  generalize hf : f .funds = c
  have h : f = (fun | .securities => s | .funds => c) := by
    funext i; cases i <;> assumption
  rw [h]
  cases d <;> cases s <;> cases c <;> cases g <;> decide

theorem net_settlement_guarantee (g : FactStatus) :
    netRequirements.expected .established .established .established
      (fun _ => .established) g = (.established, g.not) := by cases g <;> decide

/-- 按业务规则收取的财产，按笔核查。 -/
@[legal_model, legal_non_action] inductive Asset where
  | settlementFunds | securities
  deriving DecidableEq

@[legal_model] def assets : LegalModel (List Asset) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 159 "1"
       "各类结算资金和证券"
     methods := [.literal]
     conclusion := "结算资金和证券分别受保护。"
     scopeNote := "仅列本条财产类别。" },
   [.settlementFunds, .securities]⟩

@[legal_model] def assetTerms : LegalModel.EnumerationMapping assets where
  entries := [("各类结算资金", [.settlementFunds]), ("证券", [.securities])]

/-- 输出强制执行禁令、未入专户、拟议用途超出限制。 -/
@[legal_model] def assetProtection :
    LegalModel (FactStatus → Asset → (Asset → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 159 "1"
       "证券登记结算机构按照业务规则收取的各类结算资金和证券，必须存放于专门的清算交收账户，只能按业务规则用于已成交的证券交易的清算交收，不得被强制执行。"
     methods := [.literal]
     conclusion := "按规则收取即禁止强制执行。专户存放与用途分别检查，用途须同时符合业务规则、已成交和清算交收目的。"
     scopeNote := "只核本条，不据此许可任何执行或处分。"
     externalFacts := ["机构身份、财产种类、各类财产是否按规则收取、存入清算交收专户、拟用符合业务规则、交易已成交、用于该交易清算交收。"] },
   fun agency asset collected separate rules traded clearing =>
     let covered := (collected asset).and (.ofBool (assets.expected.contains asset))
     (scopedFact agency covered, scopedFact agency (covered.and separate.not),
       scopedFact agency (covered.and (rules.and (traded.and clearing)).not))⟩

theorem settlement_execution_by_asset (a : FactStatus) (k : Asset) (c : Asset → FactStatus)
    (s r t l : FactStatus) :
    (assetProtection.expected a k c s r t l).1 =
      if a = .established then c k else .undetermined := by
  have h : FactStatus.ofBool (assets.expected.contains k) = .established := by cases k <;> rfl
  simp only [assetProtection, scopedFact, h, FactStatus.and_established]

-- 即使收取事实成立，主体待核时也不能肯定执行禁令。
example : assetProtection.expected .undetermined .settlementFunds (fun _ => .established)
    .negated .established .negated .established =
    (.undetermined, .undetermined, .undetermined) := rfl

theorem settlement_execution_bar (k : Asset) (c : Asset → FactStatus) (s r t l : FactStatus) :
    (assetProtection.expected .established k c s r t l).1 = c k := by
  cases k <;> exact FactStatus.and_established _

theorem settlement_account_by_asset (a : FactStatus) (k : Asset) (c : Asset → FactStatus)
    (s r t l : FactStatus) :
    (assetProtection.expected a k c s r t l).2.1 =
      if a = .established then (c k).and s.not else .undetermined := by
  have h : FactStatus.ofBool (assets.expected.contains k) = .established := by cases k <;> rfl
  simp only [assetProtection, scopedFact, h, FactStatus.and_established]

theorem settlement_use_by_asset (a : FactStatus) (k : Asset) (c : Asset → FactStatus)
    (s r t l : FactStatus) :
    (assetProtection.expected a k c s r t l).2.2 =
      if a = .established then (c k).and (r.and (t.and l)).not else .undetermined := by
  have h : FactStatus.ofBool (assets.expected.contains k) = .established := by cases k <;> rfl
  simp only [assetProtection, scopedFact, h, FactStatus.and_established]

-- 只收资金或只收证券，未入专户又拟用于未成交交易，三项仍同时成立。
example : assetProtection.expected .established .settlementFunds
    (fun | .settlementFunds => .established | .securities => .negated)
    .negated .established .negated .established = (.established, .established, .established) := rfl

example : assetProtection.expected .established .securities
    (fun | .settlementFunds => .negated | .securities => .established)
    .negated .established .negated .established = (.established, .established, .established) := rfl

theorem settlement_asset_limits (k : Asset) (s r t l : FactStatus) :
    let result := assetProtection.expected .established k (fun _ => .established) s r t l
    result.2.1 = s.not ∧
      (result.2.2 = .established ↔ r = .negated ∨ t = .negated ∨ l = .negated) := by
  cases k <;> refine ⟨FactStatus.established_and _, ?_⟩ <;>
    cases r <;> cases t <;> cases l <;> dsimp only [assetProtection] <;> decide

theorem settlement_misplaced_assets (k : Asset) (r l : FactStatus) :
    assetProtection.expected .established k (fun _ => .established) .negated r .negated l =
      (.established, .established, .established) := by
  cases k <;> cases r <;> cases l <;> decide

theorem settlement_assets_separate (s r t l : FactStatus) :
    let received : Asset → FactStatus := fun | .settlementFunds => .established | .securities => .undetermined
    (assetProtection.expected .established .settlementFunds received s r t l).1 = .established ∧
    (assetProtection.expected .established .securities received s r t l).1 = .undetermined := by
  exact ⟨rfl, rfl⟩

example : documents.expected .established .negated
    (fun | .partnership => .undetermined | _ => .negated) =
      (.established, .undetermined) := rfl

example : holderRecord.expected .established .established .established .established .negated =
    (.established, .negated) := rfl

-- 按条文顺序同时锁定每个模型的主引和全部辅引位置。
example :
    let pos := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
    let refs := fun r : Interpretation.Reading LawSource.SourceText =>
      (pos r.source, r.supporting.map (fun e => pos e.source))
    [refs venues.reading,
     refs custody.reading,
     refs holderRecord.reading,
     refs fundCustody.reading,
     refs fundRecourse.reading,
     refs brokerRoute.reading,
     refs identities.reading,
     refs documents.reading,
     refs legs.reading,
     refs netRequirements.reading,
     refs assets.reading,
     refs assetProtection.reading] =
    [((150, "1"), []),
     ((150, "1"), []),
     ((151, "2"), []),
     ((155, "1"), []),
     ((155, "2"), []),
     ((157, "1"), []),
     ((157, "2"), []),
     ((157, "2"), []),
     ((158, "2"), []),
     ((158, "2"), []),
     ((159, "1"), []),
     ((159, "1"), [])] := rfl

end CnLaw.Semantics.SecuritiesSettlement.CustodyAndDelivery
