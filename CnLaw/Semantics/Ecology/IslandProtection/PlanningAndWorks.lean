import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国海岛保护法》规划报送与工程限制
2009-12-26 通过，2010-03-01 施行。所引条款未受 2026-11-06 修改决定影响。
https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml

第9、10条核编制协作及报送，第24至27条核有居民海岛开发、施工与岸线手续，
再与第16、37条的地域限制对照。每次只核同一规划或同一项目。
三值事实分别表示已证实、已否定、尚待核实。手续结果不裁判项目效力或处罚。
-/

namespace CnLaw.Semantics.IslandProtection.PlanningAndWorks
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

/-! ## 规划编制和报送。报批、备案分别取证。 -/

/-- 规划报送的接收方。地方政府限沿海省、自治区本级。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | council | province
  deriving DecidableEq

@[legal_model] def nationalRecipient : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 9, "1"⟩, "报国务院审批。"⟩
     methods := [.literal]
     conclusion := "全国规划报国务院审批。"
     scopeNote := "只列审批接收方。" }, [.council]⟩

@[legal_model] def nationalTerms : LegalModel.EnumerationMapping nationalRecipient :=
  { entries := [("国务院", [.council])] }

@[legal_model, legal_organization_use] def nationalRefs : OrganizationReferences nationalTerms :=
  ⟨fun | .council => some (.organization stateCouncilOrgId) | .province => none⟩

@[legal_model] def provincialRecipients : LegalModel (List Recipient) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 10, "1"⟩,
        "报省、自治区人民政府审批，并报国务院备案。"⟩
     methods := [.literal]
     conclusion := "省域规划报本省、自治区政府审批，另报国务院备案。"
     scopeNote := "不含沿海直辖市的专项规划。" }, [.province, .council]⟩

@[legal_model] def provincialTerms : LegalModel.EnumerationMapping provincialRecipients :=
  { entries := [("省、自治区人民政府", [.province]), ("国务院", [.council])] }

@[legal_model, legal_organization_use] def provincialRefs : OrganizationReferences provincialTerms :=
  ⟨fun | .province => some (.organizationType localGovernmentType)
       | .council => some (.organization stateCouncilOrgId)⟩

/-- 牵头事实按所核层级认定。两项会同事实分别核实，报送记录按目的和接收方查询。 -/
@[legal_model] structure Plan where
  oceanLead : FactStatus
  peerDepartments : FactStatus
  military : FactStatus
  submitted : Recipient → FactStatus

@[legal_model] def national : LegalModel (Plan → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 9, "1"⟩,
        "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。"⟩
     methods := [.literal]
     conclusion := "国务院海洋主管部门牵头，两类会同主体均参与，并向国务院报批。"
     scopeNote := "仅查编制主体和报批去向，不核编制依据或审批结果。"
     externalFacts := ["国务院海洋主管部门组织编制、本级有关部门和军事机关会同、报批记录。"] },
   fun p => FactStatus.all ([p.oceanLead, p.peerDepartments, p.military] ++
     nationalRecipient.expected.map p.submitted)⟩

@[legal_model] def provincial : LegalModel (Plan → (Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 10, "1"⟩,
        "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。"⟩
     methods := [.literal]
     conclusion := "沿海省、自治区政府海洋主管部门牵头，会同编制后分别查本级报批和国务院备案。"
     scopeNote := "限省域规划的主体与报送，不判断规划依据、实际批准或备案期限。"
     externalFacts := ["本级海洋主管部门组织编制、本级有关部门和军事机关会同、两类报送记录。"] },
   fun p filed => FactStatus.all ([p.oceanLead, p.peerDepartments, p.military] ++
     provincialRecipients.expected.map fun
       | .province => p.submitted .province
       | .council => filed .council)⟩

theorem national_route (p : Plan) :
    national.expected p = .established ↔ p.oceanLead = .established ∧
      p.peerDepartments = .established ∧ p.military = .established ∧
      p.submitted .council = .established := by
  change FactStatus.all [p.oceanLead, p.peerDepartments, p.military, p.submitted .council] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

theorem provincial_route (p : Plan) (filed : Recipient → FactStatus) :
    provincial.expected p filed = .established ↔ p.oceanLead = .established ∧
      p.peerDepartments = .established ∧ p.military = .established ∧
      p.submitted .province = .established ∧ filed .council = .established := by
  change FactStatus.all [p.oceanLead, p.peerDepartments, p.military, p.submitted .province, filed .council] = .established ↔ _
  simp only [FactStatus.all,
    FactStatus.and_eq_established_iff, and_true]

/-- 即使向国务院报批，也不能据此补齐省域规划的备案证据。 -/
example : provincial.expected ⟨.established, .established, .established,
    fun _ => .established⟩ (fun _ => .undetermined) = .undetermined := by decide

@[legal_model] def municipal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 10, "2"⟩,
        "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 10, "3"⟩,
        "省域海岛保护规划和直辖市海岛保护专项规划，应当规定海岛分类保护的具体措施。"⟩, .relatedProvision, "直辖市专项规划须规定分类保护具体措施。"⟩]
     conclusion := "沿海直辖市城市总体规划须纳入本行政区域专项规划，该专项规划还须列具体措施。"
     scopeNote := "只核直辖市两项内容要求。"
     externalFacts := ["纳入专项规划、专项规划规定分类保护具体措施。"] },
   fun included measures => included.and measures⟩

theorem municipal_content (i m : FactStatus) :
    municipal.expected i m = .established ↔ i = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff i m

/-! ## 有居民海岛开发。调查评估、施工顺序与事后拆除各自判断。 -/

/-- 资源状况的调查评估对象。 -/
@[legal_model, legal_non_action] inductive Resource where
  | land | water | energy
  deriving DecidableEq

@[legal_model] def resources : LegalModel (List Resource) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 24, "1"⟩,
        "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估"⟩
     methods := [.literal]
     conclusion := "调查评估逐项覆盖土地资源、水资源和能源状况。"
     scopeNote := "仅列调查评估对象。" }, [.land, .water, .energy]⟩

@[legal_model] def resourceTerms : LegalModel.EnumerationMapping resources :=
  { entries := [("土地资源", [.land]), ("水资源", [.water]), ("能源状况", [.energy])] }

@[legal_model] def assessment :
    LegalModel ((Resource → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 24, "1"⟩,
        "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价。海岛的开发、建设不得超出海岛的环境容量。"⟩
     methods := [.literal]
     conclusion := "完成各项调查评估、依法环评且未超环境容量才能同时满足这三项要求。"
     scopeNote := "限有居民海岛开发建设，未核项目总量控制指标。"
     externalFacts := ["各项调查评估完成情况、依法环评情况及是否超出环境容量。"] },
   fun surveyed eia exceeds =>
     (FactStatus.all (resources.expected.map surveyed)).and (eia.and exceeds.not)⟩

theorem assessment_iff (s : Resource → FactStatus) (e x : FactStatus) :
    assessment.expected s e x = .established ↔
      (s .land = .established ∧ s .water = .established ∧ s .energy = .established) ∧
      e = .established ∧ x = .negated := by
  change (FactStatus.all [s .land, s .water, s .energy]).and (e.and x.not) = .established ↔ _
  have hx : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true, hx]

theorem capacity_pending (s : Resource → FactStatus) (h : ∀ r, s r = .established) :
    assessment.expected s .established .undetermined = .undetermined := by
  rw [show s = fun _ => .established from funext h]
  decide

/-- 两种设施建设安排可以任选，均不能替代先行规划。 -/
@[legal_model] def sequenceCheck : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 25, "1"⟩,
        "在有居民海岛进行工程建设，应当坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则。"⟩
     methods := [.literal]
     conclusion := "先规划后建设与设施建设安排并列，生态保护设施优先或同步建设均符合后者。"
     scopeNote := "限有居民海岛工程，只核顺序原则。"
     externalFacts := ["规划先行、生态保护设施优先建设、同步建设。"] },
   fun planned priority concurrent => planned.and (priority.or concurrent)⟩

/-- 规划先行且生态设施优先或同步才符合顺序要求，任一必要环节明确缺失即不符合。 -/
theorem sequenceCheck_status (p a b : FactStatus) :
    sequenceCheck.expected p a b =
      if p = .established ∧ (a = .established ∨ b = .established) then .established
      else if p = .negated ∨ (a = .negated ∧ b = .negated) then .negated else .undetermined := by
  cases p <;> cases a <;> cases b <;> decide

theorem sequence_iff (p a b : FactStatus) :
    sequenceCheck.expected p a b = .established ↔
      p = .established ∧ (a = .established ∨ b = .established) := by
  cases p <;> cases a <;> cases b <;> decide

theorem simultaneous_still_needs_plan (p : FactStatus) :
    sequenceCheck.expected p .negated .established = p := by cases p <;> rfl

@[legal_model] def demolition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 26, "1"⟩,
        "未经依法批准在有居民海岛沙滩建造的建筑物或者设施，对海岛及其周边海域生态系统造成严重破坏的，应当依法拆除。"⟩
     methods := [.literal]
     conclusion := "有居民海岛沙滩上的建造须同时欠缺依法批准且造成严重生态破坏，才触发本句拆除义务。"
     scopeNote := "限所查建筑物或设施。不推断其他拆除依据或行政处罚。"
     externalFacts := ["是否建于有居民海岛沙滩、是否依法获批、是否造成法定严重破坏。"] },
   fun beach approved severe => beach.and (approved.not.and severe)⟩

theorem demolition_iff (b a s : FactStatus) :
    demolition.expected b a s = .established ↔
      b = .established ∧ a = .negated ∧ s = .established := by
  cases b <;> cases a <;> cases s <;> decide

example : demolition.expected .established .undetermined .established = .undetermined := by decide

/-! ## 同一岸线工程可能同时触及严格限制与保护区禁令。 -/

@[legal_model] def reserveBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 16, "2"⟩,
        "禁止改变自然保护区内海岛的海岸线。"⟩
     methods := [.literal]
     conclusion := "以海岛位于自然保护区内和改变其海岸线为共同条件，不以有无居民分流。"
     scopeNote := "仅核本句禁止范围。"
     externalFacts := ["海岛是否位于自然保护区内、是否改变海岸线。"] },
   fun reserve alters => reserve.and alters⟩

theorem reserve_ban_iff (r a : FactStatus) :
    reserveBan.expected r a = .established ↔ r = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff r a

@[legal_model] def strictRestriction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 27, "1"⟩,
        "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设"⟩
     methods := [.literal]
     conclusion := "改变岸线不限于填海、围海，填海连岛工程也单列受限。"
     scopeNote := "只核有居民海岛上的严格限制范围，不推定绝对禁止。"
     externalFacts := ["改变岸线、填海连岛工程。"] },
   fun alters link => alters.or link⟩

/-- 改变岸线和填海连岛各自触发严格限制，两项均排除才否定。 -/
theorem strictRestriction_status (a b : FactStatus) :
    strictRestriction.expected a b =
      if a = .established ∨ b = .established then .established
      else if a = .negated ∧ b = .negated then .negated else .undetermined := by
  cases a <;> cases b <;> decide

/-- 第一项为明文报批路径的触发，第二项为触发且申请文件、批准均已落实。 -/
@[legal_model] def reclamation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 27, "1"⟩,
        "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设；确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准。"⟩
     methods := [.literal]
     conclusion := "确需填海或围海改变海岸线，或者确需填海连岛，均查论证报告、经批准的环评报告、其他应交文件及用海批准。"
     scopeNote := "限有居民海岛的项目申请人。未命中明示报批条件不解除其他改变岸线行为的严格限制。"
     externalFacts := ["确需、填海或围海、改变岸线、填海连岛、提交两份报告、其他应交文件齐备、依法报经批准。"] },
   fun need fillOrEnclose alters link report approvedEia rest approval =>
     let trigger := need.and ((fillOrEnclose.and alters).or link)
     (trigger, trigger.and (FactStatus.all [report, approvedEia, rest, approval]))⟩

theorem application_iff (n f a l d e o g : FactStatus) :
    (reclamation.expected n f a l d e o g).1 = .established ↔
      n = .established ∧ ((f = .established ∧ a = .established) ∨ l = .established) := by
  change n.and ((f.and a).or l) = .established ↔ _
  cases n <;> cases f <;> cases a <;> cases l <;> decide

theorem other_coast_change (n d e o g : FactStatus) :
    strictRestriction.expected .established .negated = .established ∧
    (reclamation.expected n .negated .established .negated d e o g).1 = .negated := by
  cases n <;> exact ⟨rfl, rfl⟩

theorem paperwork_iff (n f a l d e o g : FactStatus) :
    (reclamation.expected n f a l d e o g).2 = .established ↔
      (reclamation.expected n f a l d e o g).1 = .established ∧
      d = .established ∧ e = .established ∧ o = .established ∧ g = .established := by
  simp only [reclamation, FactStatus.and_eq_established_iff, FactStatus.all, and_true]

/-- 即使记录显示报批手续齐全，也不能从手续推导自然保护区禁令消失。 -/
theorem approval_does_not_displace_ban (r : FactStatus) :
    (reclamation.expected .established .established .established .negated
      .established .established .established .established).2 = .established ∧
    reserveBan.expected r .established = r := by
  cases r <;> decide

/-! ## 领海基点。划界备案不充当工程同意。 -/

@[legal_model] def delineation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 37, "1"⟩,
        "领海基点所在的海岛，应当由海岛所在省、自治区、直辖市人民政府划定保护范围，报国务院海洋主管部门备案。"⟩
     methods := [.literal]
     conclusion := "海岛所在省级政府划定范围，并向国务院海洋主管部门备案，两项分别核实。"
     scopeNote := "限领海基点所在海岛。不从手续反推具体位置是否在保护范围内。"
     externalFacts := ["所在省、自治区、直辖市人民政府划定及向指定部门备案的记录。"] },
   fun drawn filed => drawn.and filed⟩

theorem delineation_iff (d f : FactStatus) :
    delineation.expected d f = .established ↔ d = .established ∧ f = .established :=
  FactStatus.and_eq_established_iff d f

/-- 对同一活动先核一般禁令的覆盖范围，尚未扣除保护工程例外。 -/
@[legal_model] def zoneScope : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 37, "2"⟩,
        "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。"⟩
     methods := [.literal]
     conclusion := "范围内工程无须另证地形地貌风险，非工程活动须查可能改变地形、地貌的风险。"
     scopeNote := "只核第一句，保护工程另查第二句。"
     externalFacts := ["位于保护范围内、属于工程建设、可能改变区域地形地貌。"] },
   fun inside works risk => inside.and (works.or risk)⟩

theorem zone_scope_iff (i w r : FactStatus) :
    zoneScope.expected i w r = .established ↔
      i = .established ∧ (w = .established ∨ r = .established) := by
  cases i <;> cases w <;> cases r <;> decide

/-- 同一工程的科学论证、主管部门同意及依法办理审批的证据。
最后一项核对同意后依法办理审批的记录。若记录肯定此项却否定同意，工程判断待核。 -/
@[legal_model] structure ProtectionWork where
  necessary : FactStatus
  protectivePurpose : FactStatus
  scientificReview : FactStatus
  consent : FactStatus
  lawfulProcedureAfterConsent : FactStatus

/-- 输出保护工程例外条件是否齐备及综合两句后是否仍落入禁止范围。 -/
@[legal_model] def zoneDecision :
    LegalModel (FactStatus → FactStatus → FactStatus → ProtectionWork → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_016", "2009-12-26", .ordinary 37, "2"⟩,
        "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。确需进行以保护领海基点为目的的工程建设的，应当经过科学论证，报国务院海洋主管部门同意后依法办理审批手续。"⟩
     methods := [.literal, .systematic]
     conclusion := "例外仅及确需的保护基点工程，须经科学论证、国务院海洋主管部门同意并在同意后依法办理审批。"
     scopeNote := "首项核工程自身的例外条件，次项再核地域和活动。不能据此推断其他法定许可。"
     externalFacts := ["地点、工程性质、地形地貌风险、必要性、目的、论证、同意及后续手续。"] },
   fun inside works risk p =>
     let exception := FactStatus.all [works, p.necessary, p.protectivePurpose,
       p.scientificReview, p.consent, p.lawfulProcedureAfterConsent]
     let result := (exception, (zoneScope.expected inside works risk).and exception.not)
     match works, p.consent, p.lawfulProcedureAfterConsent with
     | .established, .negated, .established => (.undetermined, .undetermined)
     | _, _, _ => result⟩

theorem exception_iff (i w r : FactStatus) (p : ProtectionWork) :
    (zoneDecision.expected i w r p).1 = .established ↔
      w = .established ∧ p.necessary = .established ∧ p.protectivePurpose = .established ∧
      p.scientificReview = .established ∧ p.consent = .established ∧
      p.lawfulProcedureAfterConsent = .established := by
  obtain ⟨n, purpose, review, consent, later⟩ := p
  cases w <;> cases consent <;> cases later <;>
    simp [zoneDecision, FactStatus.all, FactStatus.and_eq_established_iff]

theorem inconsistent_consent (i r n purpose review : FactStatus) :
    zoneDecision.expected i .established r ⟨n, purpose, review, .negated, .established⟩ =
      (.undetermined, .undetermined) := by rfl

theorem nonwork_risk (i r : FactStatus) (p : ProtectionWork) :
    (zoneDecision.expected i .negated r p).2 = i.and r := by
  cases i <;> cases r <;> rfl

/-- 工程已获主管部门同意，若其他前提成立，后续手续的状态决定禁令是否仍适用。 -/
theorem consent_alone_insufficient (r later : FactStatus) :
    (zoneDecision.expected .established .established r
      ⟨.established, .established, .established, .established, later⟩).2 = later.not := by
  cases later <;> rfl

theorem filing_cannot_replace_consent (r : FactStatus) :
    delineation.expected .established .established = .established ∧
    (zoneDecision.expected .established .established r
      ⟨.established, .established, .established, .undetermined, .undetermined⟩).2 =
        .undetermined := by
  exact ⟨rfl, rfl⟩

example : (zoneDecision.expected .established .established .negated
    ⟨.established, .negated, .established, .established, .established⟩).2 = .established := by
  decide

-- 防止相邻条号错移、将备案挂到报批机关或遗失机关引用。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [nationalRecipient.reading, provincialRecipients.reading, national.reading,
      provincial.reading, municipal.reading, resources.reading, assessment.reading,
      sequenceCheck.reading, demolition.reading, reserveBan.reading, strictRestriction.reading,
      reclamation.reading, delineation.reading, zoneScope.reading, zoneDecision.reading].map positions =
      [[(.ordinary 9, "1")], [(.ordinary 10, "1")], [(.ordinary 9, "1")], [(.ordinary 10, "1")], [(.ordinary 10, "2"), (.ordinary 10, "3")],
       [(.ordinary 24, "1")], [(.ordinary 24, "1")], [(.ordinary 25, "1")], [(.ordinary 26, "1")], [(.ordinary 16, "2")], [(.ordinary 27, "1")],
       [(.ordinary 27, "1")], [(.ordinary 37, "1")], [(.ordinary 37, "2")], [(.ordinary 37, "2")]] := by decide

example : nationalRefs.referent .council = some (.organization stateCouncilOrgId) ∧
    provincialRefs.referent .province = some (.organizationType localGovernmentType) ∧
    provincialRefs.referent .council = some (.organization stateCouncilOrgId) := by decide

/-! ## 补充条款规则（第9条第2—3款、第16条第1—2款、第24—27条其余款项、第37条其余款项） -/

/-- 第9条第2款：全国海岛保护规划应当确定的三类核心内容。 -/
@[legal_model] def art9PlanContentModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 9) "2"
        "全国海岛保护规划应当按照海岛的区位、自然资源、环境等自然属性及保护、利用状况，确定海岛分类保护的原则和可利用的无居民海岛，以及需要重点修复的海岛等。"
     methods := [.literal]
     conclusion := "全国海岛保护规划须同时确定海岛分类保护原则、可利用的无居民海岛及需要重点修复的海岛等要素。"
     scopeNote := "仅核第9条第2款明列三项规划内容，不替代其他配套规划事项。"
     externalFacts := ["是否确定分类保护原则、是否确定可利用无居民海岛、是否确定需要重点修复的海岛。"] },
   fun clsPrinciples exploitableList keyRestoreList =>
     FactStatus.all [clsPrinciples, exploitableList, keyRestoreList]⟩

theorem art9_plan_content_iff (c e r : FactStatus) :
    art9PlanContentModel.expected c e r = .established ↔
      c = .established ∧ e = .established ∧ r = .established := by
  change FactStatus.all [c, e, r] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第9条第3款：全国海岛保护规划与全国城镇体系规划、全国土地利用总体规划的衔接。 -/
@[legal_model] def art9PlanAlignmentModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 9) "3"
        "全国海岛保护规划应当与全国城镇体系规划和全国土地利用总体规划相衔接。"
     methods := [.literal]
     conclusion := "全国海岛保护规划须同时与全国城镇体系规划和全国土地利用总体规划相衔接。"
     scopeNote := "仅核两项法定上位空间规划的衔接要件。"
     externalFacts := ["是否与全国城镇体系规划衔接、是否与全国土地利用总体规划衔接。"] },
   fun urbanSystemAligned landUseAligned => urbanSystemAligned.and landUseAligned⟩

theorem art9_plan_alignment_iff (u l : FactStatus) :
    art9PlanAlignmentModel.expected u l = .established ↔ u = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff u l

/-- 第16条第1款：国务院和沿海地方各级人民政府保护自然资源、自然景观及历史人文遗迹职责。 -/
@[legal_model] def art16GeneralProtectionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 16) "1"
        "国务院和沿海地方各级人民政府应当采取措施，保护海岛的自然资源、自然景观以及历史、人文遗迹。"
     methods := [.literal]
     conclusion := "国务院和沿海地方各级人民政府须采取措施同时保护海岛的自然资源、自然景观与历史人文遗迹。"
     scopeNote := "仅核第16条第1款三类保护客体是否均已覆盖。"
     externalFacts := ["是否保护自然资源、是否保护自然景观、是否保护历史人文遗迹。"] },
   fun resourcesProtected landscapeProtected relicsProtected =>
     FactStatus.all [resourcesProtected, landscapeProtected, relicsProtected]⟩

theorem art16_general_protection_iff (r l h : FactStatus) :
    art16GeneralProtectionModel.expected r l h = .established ↔
      r = .established ∧ l = .established ∧ h = .established := by
  change FactStatus.all [r, l, h] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第16条第2款后两句：禁止采挖、破坏珊瑚和珊瑚礁，禁止砍伐海岛周边海域的红树林。 -/
@[legal_model] def art16CoralMangroveBanModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 16) "2"
        "禁止改变自然保护区内海岛的海岸线。禁止采挖、破坏珊瑚和珊瑚礁。禁止砍伐海岛周边海域的红树林。"
     methods := [.literal]
     conclusion := "采挖或破坏珊瑚、珊瑚礁，或者砍伐海岛周边海域红树林，任一成立即触及第16条第2款后两句禁令。"
     scopeNote := "仅核珊瑚、珊瑚礁与周边海域红树林禁令，自然保护区海岸线禁令见 `reserveBan`。"
     externalFacts := ["是否采挖或破坏珊瑚和珊瑚礁、是否砍伐海岛周边海域红树林。"] },
   fun coralDamaged mangroveFelled => coralDamaged.or mangroveFelled⟩

theorem art16_coral_mangrove_ban_iff (c m : FactStatus) :
    art16CoralMangroveBanModel.expected c m = .established ↔
      c = .established ∨ m = .established := by
  change c.or m = .established ↔ _
  cases c <;> cases m <;> decide

/-- 第24条第1款第3句：新建、改建、扩建建设项目须符合三项总量控制指标。 -/
@[legal_model] def art24TotalControlModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 24) "1"
        "新建、改建、扩建建设项目，必须符合海岛主要污染物排放、建设用地和用水总量控制指标的要求。"
     methods := [.literal]
     conclusion := "新建、改建、扩建建设项目须同时符合主要污染物排放、建设用地和用水总量控制指标要求。"
     scopeNote := "仅核三项法定总量控制指标，不替代前两句调查评估、环评与环境容量核验。"
     externalFacts := ["是否属新建/改建/扩建项目、三项总量控制指标是否均达标。"] },
   fun isProject pollutantOk landOk waterOk =>
     FactStatus.all [isProject, pollutantOk, landOk, waterOk]⟩

theorem art24_total_control_iff (p e l w : FactStatus) :
    art24TotalControlModel.expected p e l w = .established ↔
      p = .established ∧ e = .established ∧ l = .established ∧ w = .established := by
  change FactStatus.all [p, e, l, w] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第24条第2款：优先采用可再生能源和节水/水资源循环利用技术。 -/
@[legal_model] def art24GreenTechModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 24) "2"
        "有居民海岛的开发、建设应当优先采用风能、海洋能、太阳能等可再生能源和雨水集蓄、海水淡化、污水再生利用等技术。"
     methods := [.literal]
     conclusion := "有居民海岛开发建设须优先采用可再生能源和雨水集蓄、海水淡化、污水再生利用等技术。"
     scopeNote := "仅核优先采用两类绿色技术的并列要求。"
     externalFacts := ["是否优先采用可再生能源、是否优先采用雨水集蓄/海水淡化/污水再生利用等技术。"] },
   fun renewablePriority waterTechPriority => renewablePriority.and waterTechPriority⟩

theorem art24_green_tech_iff (r w : FactStatus) :
    art24GreenTechModel.expected r w = .established ↔ r = .established ∧ w = .established :=
  FactStatus.and_eq_established_iff r w

/-- 第24条第3款：划定禁止开发、限制开发区域及保护生物栖息地、防止植被退化和生物多样性降低。 -/
@[legal_model] def art24ZoningAndHabitatModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 24) "3"
        "有居民海岛及其周边海域应当划定禁止开发、限制开发区域，并采取措施保护海岛生物栖息地，防止海岛植被退化和生物多样性降低。"
     methods := [.literal]
     conclusion := "有居民海岛及其周边海域须划定禁止和限制开发区域、保护生物栖息地并防止植被退化和生物多样性降低。"
     scopeNote := "仅核第24条第3款三项并列义务。"
     externalFacts := ["是否划定禁限开发区域、是否保护生物栖息地、是否防止植被退化和生物多样性降低。"] },
   fun zonesDelineated habitatProtected preventsDegradation =>
     FactStatus.all [zonesDelineated, habitatProtected, preventsDegradation]⟩

theorem art24_zoning_and_habitat_iff (z h p : FactStatus) :
    art24ZoningAndHabitatModel.expected z h p = .established ↔
      z = .established ∧ h = .established ∧ p = .established := by
  change FactStatus.all [z, h, p] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第25条第2款：工程建设造成生态破坏的修复义务、无力修复时的停建与代修复及费用承担。 -/
@[legal_model] def art25RestorationModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 25) "2"
        "进行工程建设造成生态破坏的，应当负责修复；无力修复的，由县级以上人民政府责令停止建设，并可以指定有关部门组织修复，修复费用由造成生态破坏的单位、个人承担。"
     methods := [.literal]
     conclusion := "首项为生态破坏引发的修复与费用承担义务；次项为无力修复触发县级以上人民政府责令停建并可指定部门组织修复。"
     scopeNote := "仅核第25条第2款触发要件，不替代民事生态损害赔偿数额核定。"
     externalFacts := ["工程建设是否造成生态破坏、责任主体是否无力修复。"] },
   fun ecoDamaged unableToRestore => (ecoDamaged, ecoDamaged.and unableToRestore)⟩

theorem art25_restoration_iff (d u : FactStatus) :
    ((art25RestorationModel.expected d u).1 = .established ↔ d = .established) ∧
    ((art25RestorationModel.expected d u).2 = .established ↔ d = .established ∧ u = .established) :=
  ⟨Iff.rfl, FactStatus.and_eq_established_iff d u⟩

/-- 第26条第1款前两句：严格限制在有居民海岛沙滩建造建筑物或者设施及确需建造的依法执行要件。 -/
@[legal_model] def art26BeachBuildingModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 26) "1"
        "严格限制在有居民海岛沙滩建造建筑物或者设施；确需建造的，应当依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行。"
     methods := [.literal]
     conclusion := "在有居民海岛沙滩确需建造建筑物或设施的，须同时具备确需建造要件并依法遵守城乡规划、土地管理、环境保护等法律法规。"
     scopeNote := "仅核前两句严格限制与确需建造合规条件，未批且严重破坏的拆除义务见 `demolition`。"
     externalFacts := ["是否确需在有居民海岛沙滩建造、是否依照城乡规划/土地管理/环境保护等法律法规执行。"] },
   fun genuinelyNecessary compliesWithLaws => genuinelyNecessary.and compliesWithLaws⟩

theorem art26_beach_building_iff (n c : FactStatus) :
    art26BeachBuildingModel.expected n c = .established ↔ n = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff n c

/-- 第26条第2款：严格限制在有居民海岛沙滩采挖海砂及确需采挖的依法执行要件。 -/
@[legal_model] def art26BeachSandModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 26) "2"
        "严格限制在有居民海岛沙滩采挖海砂；确需采挖的，应当依照有关海域使用管理、矿产资源的法律、法规的规定执行。"
     methods := [.literal]
     conclusion := "在有居民海岛沙滩确需采挖海砂的，须具备确需采挖要件并依照海域使用管理、矿产资源法律法规执行。"
     scopeNote := "限有居民海岛沙滩采挖海砂。"
     externalFacts := ["是否确需采挖、是否依照海域使用管理与矿产资源法律法规执行。"] },
   fun genuinelyNecessary compliesWithLaws => genuinelyNecessary.and compliesWithLaws⟩

theorem art26_beach_sand_iff (n c : FactStatus) :
    art26BeachSandModel.expected n c = .established ↔ n = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff n c

/-- 第27条第2款：本法施行前在有居民海岛建设的填海连岛工程造成严重生态破坏时的省级生态修复程序。 -/
@[legal_model] def art27PreLawRestorationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 27) "2"
        "本法施行前在有居民海岛建设的填海连岛工程，对海岛及其周边海域生态系统造成严重破坏的，由海岛所在省、自治区、直辖市人民政府海洋主管部门会同本级人民政府有关部门制定生态修复方案，报本级人民政府批准后组织实施。"
     methods := [.literal]
     conclusion := "属本法施行前建成的有居民海岛填海连岛工程且造成严重生态破坏的，须由省级海洋主管部门会同同级有关部门制定生态修复方案并报省级政府批准后组织实施。"
     scopeNote := "仅核第27条第2款历史工程修复的触发与审批实施闭环。"
     externalFacts := ["是否属施行前建成的有居民海岛填海连岛工程、是否造成严重生态破坏、是否联合制定方案并报省级政府批准。"] },
   fun preLawBridge severeEcoDamage jointlyDrafted provincialApproved =>
     FactStatus.all [preLawBridge, severeEcoDamage, jointlyDrafted, provincialApproved]⟩

theorem art27_pre_law_restoration_iff (p s d a : FactStatus) :
    art27PreLawRestorationModel.expected p s d a = .established ↔
      p = .established ∧ s = .established ∧ d = .established ∧ a = .established := by
  change FactStatus.all [p, s, d, a] = .established ↔ _
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]

/-- 第37条第1款第2句、第3款、第4款：领海基点明显标志设置、禁止损毁擅移及县级以上海洋部门监视监测。 -/
@[legal_model] def art37MarkersAndMonitoringModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 37) "1"
        "领海基点及其保护范围周边应当设置明显标志。"
     supporting :=
       [⟨national.reading.source.atPosition (.ordinary 37) "3"
          "禁止损毁或者擅自移动领海基点标志。",
          .relatedProvision, "第37条第3款禁止损毁或擅自移动领海基点标志。"⟩,
        ⟨national.reading.source.atPosition (.ordinary 37) "4"
          "县级以上人民政府海洋主管部门应当按照国家规定，对领海基点所在海岛及其周边海域生态系统实施监视、监测。",
          .relatedProvision, "第37条第4款县级以上海洋主管部门按国家规定实施监视监测。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依次刻画第37条第1款第2句设标履行、第3款损毁或擅移领海基点标志禁令触发及第4款按国家规定实施监视监测。"
     scopeNote := "第37条第3款的治安管理处罚衔接见第51条。"
     externalFacts := ["明显标志是否设置、是否存在损毁或擅自移动、海洋主管部门是否按国家规定实施监视监测。"] },
   fun markerSet damagedOrMoved monitoredPerNationalRules =>
     (markerSet, damagedOrMoved, monitoredPerNationalRules)⟩

theorem art37_markers_and_monitoring_iff (s d m : FactStatus) :
    ((art37MarkersAndMonitoringModel.expected s d m).1 = .established ↔ s = .established) ∧
    ((art37MarkersAndMonitoringModel.expected s d m).2.1 = .established ↔ d = .established) ∧
    ((art37MarkersAndMonitoringModel.expected s d m).2.2 = .established ↔ m = .established) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 第37条第5款：任何单位和个人保护海岛领海基点的义务及发现破坏后的及时报告义务。 -/
@[legal_model] def art37PublicProtectionAndReportModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := national.reading.source.atPosition (.ordinary 37) "5"
        "任何单位和个人都有保护海岛领海基点的义务。发现领海基点以及领海基点保护范围内的地形、地貌受到破坏的，应当及时向当地人民政府或者海洋主管部门报告。"
     methods := [.literal]
     conclusion := "发现领海基点或其保护范围地形地貌受到破坏且及时向当地人民政府或海洋主管部门报告，方履行第37条第5款报告义务。"
     scopeNote := "未发现破坏时不触发报告义务；任何单位和个人均负有一般保护义务。"
     externalFacts := ["是否发现领海基点或保护范围地形地貌受破坏、是否及时向当地政府或海洋主管部门报告。"] },
   fun damageDiscovered timelyReported => damageDiscovered.not.or timelyReported⟩

theorem art37_public_protection_and_report_iff (d r : FactStatus) :
    art37PublicProtectionAndReportModel.expected d r = .established ↔
      d = .negated ∨ r = .established := by
  change d.not.or r = .established ↔ _
  cases d <;> cases r <;> decide

/-! ## 逐条机器核验投影（NormVerify） -/

/-- 本模块对应《海岛保护法》条款分句的逐条机器核验标签。 -/
@[legal_model, legal_non_action] inductive PlanningWorksNormClause where
  | art9p1
  | art9p2
  | art9p3
  | art10p1
  | art10p2
  | art10p3
  | art16p1
  | art16p2r0
  | art16p2r1
  | art16p2r2
  | art24p1r0
  | art24p1r1
  | art24p1r2
  | art24p2
  | art24p3
  | art25p1
  | art25p2r0
  | art25p2r1
  | art25p2r2
  | art26p1r0
  | art26p1r1
  | art26p1r2
  | art26p2r0
  | art26p2r1
  | art27p1r0
  | art27p1r1
  | art27p2
  | art37p4Full
  | art37p1r0
  | art37p1r1
  | art37p2r0
  | art37p2r1
  | art37p3
  | art37p5r0
  | art37p5r1
  deriving DecidableEq, Repr

@[legal_model] def nvArt9p1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 9) "1"
    "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。").literalModel
    "第9条第1款/项逐字对照规范分句。"
    "忠实绑定第9条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art9p1]

@[legal_model] def nvArt9p1Mapping : LegalModel.EnumerationMapping nvArt9p1Model :=
  nvArt9p1Model.mapSingleExplicit "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。" [.art9p1]

@[norm_projection] def nvArt9p1Projection : LegalModel.EnumerationProjection nvArt9p1Model :=
  nvArt9p1Mapping.statement .procedure "国务院海洋主管部门会同本级人民政府有关部门、军事机关"
    (decode := nvArt9p1Mapping.decodeExact "依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批" "国务院海洋主管部门会同本级人民政府有关部门、军事机关，依据国民经济和社会发展规划、全国海洋功能区划，组织编制全国海岛保护规划，报国务院审批。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt9p2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 9) "2"
    "全国海岛保护规划应当按照海岛的区位、自然资源、环境等自然属性及保护、利用状况，确定海岛分类保护的原则和可利用的无居民海岛，以及需要重点修复的海岛等。").literalModel
    "第9条第2款/项逐字对照规范分句。"
    "忠实绑定第9条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art9p2]

@[legal_model] def nvArt9p2Mapping : LegalModel.EnumerationMapping nvArt9p2Model :=
  nvArt9p2Model.mapSingleExplicit "全国海岛保护规划应当按照海岛的区位、自然资源、环境等自然属性及保护、利用状况，确定海岛分类保护的原则和可利用的无居民海岛，以及需要重点修复的海岛等。" [.art9p2]

@[norm_projection] def nvArt9p2Projection : LegalModel.EnumerationProjection nvArt9p2Model :=
  nvArt9p2Mapping.statement .duty "全国海岛保护规划"
    (decode := nvArt9p2Mapping.decodeExact "应当按照海岛的区位、自然资源、环境等自然属性及保护、利用状况，确定海岛分类保护的原则和可利用的无居民海岛，以及需要重点修复的海岛等" "全国海岛保护规划应当按照海岛的区位、自然资源、环境等自然属性及保护、利用状况，确定海岛分类保护的原则和可利用的无居民海岛，以及需要重点修复的海岛等。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt9p3Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 9) "3"
    "全国海岛保护规划应当与全国城镇体系规划和全国土地利用总体规划相衔接。").literalModel
    "第9条第3款/项逐字对照规范分句。"
    "忠实绑定第9条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art9p3]

@[legal_model] def nvArt9p3Mapping : LegalModel.EnumerationMapping nvArt9p3Model :=
  nvArt9p3Model.mapSingleExplicit "全国海岛保护规划应当与全国城镇体系规划和全国土地利用总体规划相衔接。" [.art9p3]

@[norm_projection] def nvArt9p3Projection : LegalModel.EnumerationProjection nvArt9p3Model :=
  nvArt9p3Mapping.statement .duty "全国海岛保护规划"
    (decode := nvArt9p3Mapping.decodeExact "应当与全国城镇体系规划和全国土地利用总体规划相衔接" "全国海岛保护规划应当与全国城镇体系规划和全国土地利用总体规划相衔接。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt10p1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 10) "1"
    "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。").literalModel
    "第10条第1款/项逐字对照规范分句。"
    "忠实绑定第10条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art10p1]

@[legal_model] def nvArt10p1Mapping : LegalModel.EnumerationMapping nvArt10p1Model :=
  nvArt10p1Model.mapSingleExplicit "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。" [.art10p1]

@[norm_projection] def nvArt10p1Projection : LegalModel.EnumerationProjection nvArt10p1Model :=
  nvArt10p1Mapping.statement .procedure "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关"
    (decode := nvArt10p1Mapping.decodeExact "依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案" "沿海省、自治区人民政府海洋主管部门会同本级人民政府有关部门、军事机关，依据全国海岛保护规划、省域城镇体系规划和省、自治区土地利用总体规划，组织编制省域海岛保护规划，报省、自治区人民政府审批，并报国务院备案。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt10p2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 10) "2"
    "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。").literalModel
    "第10条第2款/项逐字对照规范分句。"
    "忠实绑定第10条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art10p2]

@[legal_model] def nvArt10p2Mapping : LegalModel.EnumerationMapping nvArt10p2Model :=
  nvArt10p2Model.mapSingleExplicit "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。" [.art10p2]

@[norm_projection] def nvArt10p2Projection : LegalModel.EnumerationProjection nvArt10p2Model :=
  nvArt10p2Mapping.statement .duty "沿海直辖市人民政府"
    (decode := nvArt10p2Mapping.decodeExact "组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划" "沿海直辖市人民政府组织编制的城市总体规划，应当包括本行政区域内海岛保护专项规划。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt10p3Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 10) "3"
    "省域海岛保护规划和直辖市海岛保护专项规划，应当规定海岛分类保护的具体措施。").literalModel
    "第10条第3款/项逐字对照规范分句。"
    "忠实绑定第10条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art10p3]

@[legal_model] def nvArt10p3Mapping : LegalModel.EnumerationMapping nvArt10p3Model :=
  nvArt10p3Model.mapSingleExplicit "省域海岛保护规划和直辖市海岛保护专项规划，应当规定海岛分类保护的具体措施。" [.art10p3]

@[norm_projection] def nvArt10p3Projection : LegalModel.EnumerationProjection nvArt10p3Model :=
  nvArt10p3Mapping.statement .duty "省域海岛保护规划和直辖市海岛保护专项规划"
    (decode := nvArt10p3Mapping.decodeExact "应当规定海岛分类保护的具体措施" "省域海岛保护规划和直辖市海岛保护专项规划，应当规定海岛分类保护的具体措施。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt16p1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 16) "1"
    "国务院和沿海地方各级人民政府应当采取措施，保护海岛的自然资源、自然景观以及历史、人文遗迹。").literalModel
    "第16条第1款/项逐字对照规范分句。"
    "忠实绑定第16条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art16p1]

@[legal_model] def nvArt16p1Mapping : LegalModel.EnumerationMapping nvArt16p1Model :=
  nvArt16p1Model.mapSingleExplicit "国务院和沿海地方各级人民政府应当采取措施，保护海岛的自然资源、自然景观以及历史、人文遗迹。" [.art16p1]

@[norm_projection] def nvArt16p1Projection : LegalModel.EnumerationProjection nvArt16p1Model :=
  nvArt16p1Mapping.statement .duty "国务院和沿海地方各级人民政府"
    (decode := nvArt16p1Mapping.decodeExact "采取措施，保护海岛的自然资源、自然景观以及历史、人文遗迹" "国务院和沿海地方各级人民政府应当采取措施，保护海岛的自然资源、自然景观以及历史、人文遗迹。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt16p2r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 16) "2"
    "禁止改变自然保护区内海岛的海岸线。").literalModel
    "第16条第2款/项逐字对照规范分句。"
    "忠实绑定第16条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art16p2r0]

@[legal_model] def nvArt16p2r0Mapping : LegalModel.EnumerationMapping nvArt16p2r0Model :=
  nvArt16p2r0Model.mapSingleExplicit "禁止改变自然保护区内海岛的海岸线。" [.art16p2r0]

@[norm_projection] def nvArt16p2r0Projection : LegalModel.EnumerationProjection nvArt16p2r0Model :=
  nvArt16p2r0Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt16p2r0Mapping.decodeExact "改变自然保护区内海岛的海岸线" "禁止改变自然保护区内海岛的海岸线。")
    (territorialScope := some "自然保护区内海岛")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt16p2r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 16) "2"
    "禁止采挖、破坏珊瑚和珊瑚礁。").literalModel
    "第16条第2款/项逐字对照规范分句。"
    "忠实绑定第16条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art16p2r1]

@[legal_model] def nvArt16p2r1Mapping : LegalModel.EnumerationMapping nvArt16p2r1Model :=
  nvArt16p2r1Model.mapSingleExplicit "禁止采挖、破坏珊瑚和珊瑚礁。" [.art16p2r1]

@[norm_projection] def nvArt16p2r1Projection : LegalModel.EnumerationProjection nvArt16p2r1Model :=
  nvArt16p2r1Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt16p2r1Mapping.decodeExact "采挖、破坏珊瑚和珊瑚礁" "禁止采挖、破坏珊瑚和珊瑚礁。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt16p2r2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 16) "2"
    "禁止砍伐海岛周边海域的红树林。").literalModel
    "第16条第2款/项逐字对照规范分句。"
    "忠实绑定第16条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art16p2r2]

@[legal_model] def nvArt16p2r2Mapping : LegalModel.EnumerationMapping nvArt16p2r2Model :=
  nvArt16p2r2Model.mapSingleExplicit "禁止砍伐海岛周边海域的红树林。" [.art16p2r2]

@[norm_projection] def nvArt16p2r2Projection : LegalModel.EnumerationProjection nvArt16p2r2Model :=
  nvArt16p2r2Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt16p2r2Mapping.decodeExact "砍伐海岛周边海域的红树林" "禁止砍伐海岛周边海域的红树林。")
    (territorialScope := some "海岛周边海域")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt24p1r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 24) "1"
    "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价。").literalModel
    "第24条第1款/项逐字对照规范分句。"
    "忠实绑定第24条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art24p1r0]

@[legal_model] def nvArt24p1r0Mapping : LegalModel.EnumerationMapping nvArt24p1r0Model :=
  nvArt24p1r0Model.mapSingleExplicit "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价。" [.art24p1r0]

@[norm_projection] def nvArt24p1r0Projection : LegalModel.EnumerationProjection nvArt24p1r0Model :=
  nvArt24p1r0Mapping.statement .duty "有居民海岛的开发、建设单位"
    (decode := nvArt24p1r0Mapping.decodeExact "对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价" "有居民海岛的开发、建设应当对海岛土地资源、水资源及能源状况进行调查评估，依法进行环境影响评价。")
    (prerequisites := ["有居民海岛的开发、建设"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt24p1r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 24) "1"
    "海岛的开发、建设不得超出海岛的环境容量。").literalModel
    "第24条第1款/项逐字对照规范分句。"
    "忠实绑定第24条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art24p1r1]

@[legal_model] def nvArt24p1r1Mapping : LegalModel.EnumerationMapping nvArt24p1r1Model :=
  nvArt24p1r1Model.mapSingleExplicit "海岛的开发、建设不得超出海岛的环境容量。" [.art24p1r1]

@[norm_projection] def nvArt24p1r1Projection : LegalModel.EnumerationProjection nvArt24p1r1Model :=
  nvArt24p1r1Mapping.statement .prohibition "有居民海岛的开发、建设单位"
    (decode := nvArt24p1r1Mapping.decodeExact "超出海岛的环境容量" "海岛的开发、建设不得超出海岛的环境容量。")
    (prerequisites := ["有居民海岛的开发、建设"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt24p1r2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 24) "1"
    "新建、改建、扩建建设项目，必须符合海岛主要污染物排放、建设用地和用水总量控制指标的要求。").literalModel
    "第24条第1款/项逐字对照规范分句。"
    "忠实绑定第24条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art24p1r2]

@[legal_model] def nvArt24p1r2Mapping : LegalModel.EnumerationMapping nvArt24p1r2Model :=
  nvArt24p1r2Model.mapSingleExplicit "新建、改建、扩建建设项目，必须符合海岛主要污染物排放、建设用地和用水总量控制指标的要求。" [.art24p1r2]

@[norm_projection] def nvArt24p1r2Projection : LegalModel.EnumerationProjection nvArt24p1r2Model :=
  nvArt24p1r2Mapping.statement .duty "新建、改建、扩建建设项目的单位"
    (decode := nvArt24p1r2Mapping.decodeExact "符合海岛主要污染物排放、建设用地和用水总量控制指标的要求" "新建、改建、扩建建设项目，必须符合海岛主要污染物排放、建设用地和用水总量控制指标的要求。")
    (prerequisites := ["新建、改建、扩建建设项目"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt24p2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 24) "2"
    "有居民海岛的开发、建设应当优先采用风能、海洋能、太阳能等可再生能源和雨水集蓄、海水淡化、污水再生利用等技术。").literalModel
    "第24条第2款/项逐字对照规范分句。"
    "忠实绑定第24条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art24p2]

@[legal_model] def nvArt24p2Mapping : LegalModel.EnumerationMapping nvArt24p2Model :=
  nvArt24p2Model.mapSingleExplicit "有居民海岛的开发、建设应当优先采用风能、海洋能、太阳能等可再生能源和雨水集蓄、海水淡化、污水再生利用等技术。" [.art24p2]

@[norm_projection] def nvArt24p2Projection : LegalModel.EnumerationProjection nvArt24p2Model :=
  nvArt24p2Mapping.statement .duty "有居民海岛的开发、建设单位"
    (decode := nvArt24p2Mapping.decodeExact "优先采用风能、海洋能、太阳能等可再生能源和雨水集蓄、海水淡化、污水再生利用等技术" "有居民海岛的开发、建设应当优先采用风能、海洋能、太阳能等可再生能源和雨水集蓄、海水淡化、污水再生利用等技术。")
    (prerequisites := ["有居民海岛的开发、建设"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt24p3Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 24) "3"
    "有居民海岛及其周边海域应当划定禁止开发、限制开发区域，并采取措施保护海岛生物栖息地，防止海岛植被退化和生物多样性降低。").literalModel
    "第24条第3款/项逐字对照规范分句。"
    "忠实绑定第24条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art24p3]

@[legal_model] def nvArt24p3Mapping : LegalModel.EnumerationMapping nvArt24p3Model :=
  nvArt24p3Model.mapSingleExplicit "有居民海岛及其周边海域应当划定禁止开发、限制开发区域，并采取措施保护海岛生物栖息地，防止海岛植被退化和生物多样性降低。" [.art24p3]

@[norm_projection] def nvArt24p3Projection : LegalModel.EnumerationProjection nvArt24p3Model :=
  nvArt24p3Mapping.statement .duty "有居民海岛及其周边海域的管理者"
    (decode := nvArt24p3Mapping.decodeExact "划定禁止开发、限制开发区域，并采取措施保护海岛生物栖息地，防止海岛植被退化和生物多样性降低" "有居民海岛及其周边海域应当划定禁止开发、限制开发区域，并采取措施保护海岛生物栖息地，防止海岛植被退化和生物多样性降低。")
    (territorialScope := some "有居民海岛及其周边海域")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt25p1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 25) "1"
    "在有居民海岛进行工程建设，应当坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则。").literalModel
    "第25条第1款/项逐字对照规范分句。"
    "忠实绑定第25条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art25p1]

@[legal_model] def nvArt25p1Mapping : LegalModel.EnumerationMapping nvArt25p1Model :=
  nvArt25p1Model.mapSingleExplicit "在有居民海岛进行工程建设，应当坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则。" [.art25p1]

@[norm_projection] def nvArt25p1Projection : LegalModel.EnumerationProjection nvArt25p1Model :=
  nvArt25p1Mapping.statement .duty "工程建设单位"
    (decode := nvArt25p1Mapping.decodeExact "坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则" "在有居民海岛进行工程建设，应当坚持先规划后建设、生态保护设施优先建设或者与工程项目同步建设的原则。")
    (prerequisites := ["在有居民海岛进行工程建设"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt25p2r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 25) "2"
    "进行工程建设造成生态破坏的，应当负责修复；").literalModel
    "第25条第2款/项逐字对照规范分句。"
    "忠实绑定第25条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art25p2r0]

@[legal_model] def nvArt25p2r0Mapping : LegalModel.EnumerationMapping nvArt25p2r0Model :=
  nvArt25p2r0Model.mapSingleExplicit "进行工程建设造成生态破坏的，应当负责修复；" [.art25p2r0]

@[norm_projection] def nvArt25p2r0Projection : LegalModel.EnumerationProjection nvArt25p2r0Model :=
  nvArt25p2r0Mapping.statement .duty "造成生态破坏的单位、个人"
    (decode := nvArt25p2r0Mapping.decodeExact "负责修复" "进行工程建设造成生态破坏的，应当负责修复；")
    (prerequisites := ["进行工程建设造成生态破坏"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt25p2r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 25) "2"
    "无力修复的，由县级以上人民政府责令停止建设，并可以指定有关部门组织修复，").literalModel
    "第25条第2款/项逐字对照规范分句。"
    "忠实绑定第25条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art25p2r1]

@[legal_model] def nvArt25p2r1Mapping : LegalModel.EnumerationMapping nvArt25p2r1Model :=
  nvArt25p2r1Model.mapSingleExplicit "无力修复的，由县级以上人民政府责令停止建设，并可以指定有关部门组织修复，" [.art25p2r1]

@[norm_projection] def nvArt25p2r1Projection : LegalModel.EnumerationProjection nvArt25p2r1Model :=
  nvArt25p2r1Mapping.statement .authority "县级以上人民政府"
    (decode := nvArt25p2r1Mapping.decodeExact "责令停止建设，并可以指定有关部门组织修复" "无力修复的，由县级以上人民政府责令停止建设，并可以指定有关部门组织修复，")
    (prerequisites := ["造成生态破坏的单位、个人无力修复"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt25p2r2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 25) "2"
    "修复费用由造成生态破坏的单位、个人承担。").literalModel
    "第25条第2款/项逐字对照规范分句。"
    "忠实绑定第25条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art25p2r2]

@[legal_model] def nvArt25p2r2Mapping : LegalModel.EnumerationMapping nvArt25p2r2Model :=
  nvArt25p2r2Model.mapSingleExplicit "修复费用由造成生态破坏的单位、个人承担。" [.art25p2r2]

@[norm_projection] def nvArt25p2r2Projection : LegalModel.EnumerationProjection nvArt25p2r2Model :=
  nvArt25p2r2Mapping.statement .duty "造成生态破坏的单位、个人"
    (decode := nvArt25p2r2Mapping.decodeExact "承担修复费用" "修复费用由造成生态破坏的单位、个人承担。")
    (prerequisites := ["进行工程建设造成生态破坏"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt26p1r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 26) "1"
    "严格限制在有居民海岛沙滩建造建筑物或者设施；").literalModel
    "第26条第1款/项逐字对照规范分句。"
    "忠实绑定第26条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art26p1r0]

@[legal_model] def nvArt26p1r0Mapping : LegalModel.EnumerationMapping nvArt26p1r0Model :=
  nvArt26p1r0Model.mapSingleExplicit "严格限制在有居民海岛沙滩建造建筑物或者设施；" [.art26p1r0]

@[norm_projection] def nvArt26p1r0Projection : LegalModel.EnumerationProjection nvArt26p1r0Model :=
  nvArt26p1r0Mapping.statement .prohibition "任何单位、个人"
    (decode := nvArt26p1r0Mapping.decodeExact "严格限制在有居民海岛沙滩建造建筑物或者设施" "严格限制在有居民海岛沙滩建造建筑物或者设施；")
    (exceptions := ["确需建造的，应当依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt26p1r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 26) "1"
    "确需建造的，应当依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行。").literalModel
    "第26条第1款/项逐字对照规范分句。"
    "忠实绑定第26条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art26p1r1]

@[legal_model] def nvArt26p1r1Mapping : LegalModel.EnumerationMapping nvArt26p1r1Model :=
  nvArt26p1r1Model.mapSingleExplicit "确需建造的，应当依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行。" [.art26p1r1]

@[norm_projection] def nvArt26p1r1Projection : LegalModel.EnumerationProjection nvArt26p1r1Model :=
  nvArt26p1r1Mapping.statement .duty "建造单位、个人"
    (decode := nvArt26p1r1Mapping.decodeExact "依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行" "确需建造的，应当依照有关城乡规划、土地管理、环境保护等法律、法规的规定执行。")
    (prerequisites := ["确需在有居民海岛沙滩建造建筑物或者设施"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt26p1r2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 26) "1"
    "未经依法批准在有居民海岛沙滩建造的建筑物或者设施，对海岛及其周边海域生态系统造成严重破坏的，应当依法拆除。").literalModel
    "第26条第1款/项逐字对照规范分句。"
    "忠实绑定第26条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art26p1r2]

@[legal_model] def nvArt26p1r2Mapping : LegalModel.EnumerationMapping nvArt26p1r2Model :=
  nvArt26p1r2Model.mapSingleExplicit "未经依法批准在有居民海岛沙滩建造的建筑物或者设施，对海岛及其周边海域生态系统造成严重破坏的，应当依法拆除。" [.art26p1r2]

@[norm_projection] def nvArt26p1r2Projection : LegalModel.EnumerationProjection nvArt26p1r2Model :=
  nvArt26p1r2Mapping.statement .duty "未经依法批准建造建筑物或者设施的单位、个人"
    (decode := nvArt26p1r2Mapping.decodeExact "依法拆除" "未经依法批准在有居民海岛沙滩建造的建筑物或者设施，对海岛及其周边海域生态系统造成严重破坏的，应当依法拆除。")
    (prerequisites := ["未经依法批准在有居民海岛沙滩建造", "对海岛及其周边海域生态系统造成严重破坏"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt26p2r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 26) "2"
    "严格限制在有居民海岛沙滩采挖海砂；").literalModel
    "第26条第2款/项逐字对照规范分句。"
    "忠实绑定第26条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art26p2r0]

@[legal_model] def nvArt26p2r0Mapping : LegalModel.EnumerationMapping nvArt26p2r0Model :=
  nvArt26p2r0Model.mapSingleExplicit "严格限制在有居民海岛沙滩采挖海砂；" [.art26p2r0]

@[norm_projection] def nvArt26p2r0Projection : LegalModel.EnumerationProjection nvArt26p2r0Model :=
  nvArt26p2r0Mapping.statement .prohibition "任何单位、个人"
    (decode := nvArt26p2r0Mapping.decodeExact "严格限制在有居民海岛沙滩采挖海砂" "严格限制在有居民海岛沙滩采挖海砂；")
    (exceptions := ["确需采挖的，应当依照有关海域使用管理、矿产资源的法律、法规的规定执行"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt26p2r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 26) "2"
    "确需采挖的，应当依照有关海域使用管理、矿产资源的法律、法规的规定执行。").literalModel
    "第26条第2款/项逐字对照规范分句。"
    "忠实绑定第26条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art26p2r1]

@[legal_model] def nvArt26p2r1Mapping : LegalModel.EnumerationMapping nvArt26p2r1Model :=
  nvArt26p2r1Model.mapSingleExplicit "确需采挖的，应当依照有关海域使用管理、矿产资源的法律、法规的规定执行。" [.art26p2r1]

@[norm_projection] def nvArt26p2r1Projection : LegalModel.EnumerationProjection nvArt26p2r1Model :=
  nvArt26p2r1Mapping.statement .duty "采挖单位、个人"
    (decode := nvArt26p2r1Mapping.decodeExact "依照有关海域使用管理、矿产资源的法律、法规的规定执行" "确需采挖的，应当依照有关海域使用管理、矿产资源的法律、法规的规定执行。")
    (prerequisites := ["确需在有居民海岛沙滩采挖海砂"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt27p1r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 27) "1"
    "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设；").literalModel
    "第27条第1款/项逐字对照规范分句。"
    "忠实绑定第27条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art27p1r0]

@[legal_model] def nvArt27p1r0Mapping : LegalModel.EnumerationMapping nvArt27p1r0Model :=
  nvArt27p1r0Model.mapSingleExplicit "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设；" [.art27p1r0]

@[norm_projection] def nvArt27p1r0Projection : LegalModel.EnumerationProjection nvArt27p1r0Model :=
  nvArt27p1r0Mapping.statement .prohibition "任何单位、个人"
    (decode := nvArt27p1r0Mapping.decodeExact "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设" "严格限制填海、围海等改变有居民海岛海岸线的行为，严格限制填海连岛工程建设；")
    (exceptions := ["确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt27p1r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 27) "1"
    "确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准。").literalModel
    "第27条第1款/项逐字对照规范分句。"
    "忠实绑定第27条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art27p1r1]

@[legal_model] def nvArt27p1r1Mapping : LegalModel.EnumerationMapping nvArt27p1r1Model :=
  nvArt27p1r1Model.mapSingleExplicit "确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准。" [.art27p1r1]

@[norm_projection] def nvArt27p1r1Projection : LegalModel.EnumerationProjection nvArt27p1r1Model :=
  nvArt27p1r1Mapping.statement .duty "项目申请人"
    (decode := nvArt27p1r1Mapping.decodeExact "提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准" "确需填海、围海改变海岛海岸线，或者填海连岛的，项目申请人应当提交项目论证报告、经批准的环境影响评价报告等申请文件，依照《中华人民共和国海域使用管理法》的规定报经批准。")
    (prerequisites := ["确需填海、围海改变海岛海岸线，或者填海连岛"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt27p2Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 27) "2"
    "本法施行前在有居民海岛建设的填海连岛工程，对海岛及其周边海域生态系统造成严重破坏的，由海岛所在省、自治区、直辖市人民政府海洋主管部门会同本级人民政府有关部门制定生态修复方案，报本级人民政府批准后组织实施。").literalModel
    "第27条第2款/项逐字对照规范分句。"
    "忠实绑定第27条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art27p2]

@[legal_model] def nvArt27p2Mapping : LegalModel.EnumerationMapping nvArt27p2Model :=
  nvArt27p2Model.mapSingleExplicit "本法施行前在有居民海岛建设的填海连岛工程，对海岛及其周边海域生态系统造成严重破坏的，由海岛所在省、自治区、直辖市人民政府海洋主管部门会同本级人民政府有关部门制定生态修复方案，报本级人民政府批准后组织实施。" [.art27p2]

@[norm_projection] def nvArt27p2Projection : LegalModel.EnumerationProjection nvArt27p2Model :=
  nvArt27p2Mapping.statement .procedure "海岛所在省、自治区、直辖市人民政府海洋主管部门会同本级人民政府有关部门"
    (decode := nvArt27p2Mapping.decodeExact "制定生态修复方案，报本级人民政府批准后组织实施" "本法施行前在有居民海岛建设的填海连岛工程，对海岛及其周边海域生态系统造成严重破坏的，由海岛所在省、自治区、直辖市人民政府海洋主管部门会同本级人民政府有关部门制定生态修复方案，报本级人民政府批准后组织实施。")
    (prerequisites := ["本法施行前在有居民海岛建设的填海连岛工程", "对海岛及其周边海域生态系统造成严重破坏"])
    (proceduralTiming := some "本法施行前")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p4FullModel : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "4"
    "县级以上人民政府海洋主管部门应当按照国家规定，对领海基点所在海岛及其周边海域生态系统实施监视、监测。").literalModel
    "第37条第4款规定县级以上人民政府海洋主管部门按照国家规定对领海基点所在海岛及其周边海域生态系统实施监视、监测。"
    "独立规范抽取快照在结构化字段中遗漏法定限定语“按照国家规定”，保持未投影原文字面映射。"
    [.art37p4Full]

@[legal_model] def nvArt37p4FullMapping : LegalModel.EnumerationMapping nvArt37p4FullModel :=
  nvArt37p4FullModel.mapSingleExplicit "县级以上人民政府海洋主管部门应当按照国家规定，对领海基点所在海岛及其周边海域生态系统实施监视、监测。" [.art37p4Full]

@[legal_model] def nvArt37p1r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "1"
    "领海基点所在的海岛，应当由海岛所在省、自治区、直辖市人民政府划定保护范围，报国务院海洋主管部门备案。").literalModel
    "第37条第1款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p1r0]

@[legal_model] def nvArt37p1r0Mapping : LegalModel.EnumerationMapping nvArt37p1r0Model :=
  nvArt37p1r0Model.mapSingleExplicit "领海基点所在的海岛，应当由海岛所在省、自治区、直辖市人民政府划定保护范围，报国务院海洋主管部门备案。" [.art37p1r0]

@[norm_projection] def nvArt37p1r0Projection : LegalModel.EnumerationProjection nvArt37p1r0Model :=
  nvArt37p1r0Mapping.statement .duty "海岛所在省、自治区、直辖市人民政府"
    (decode := nvArt37p1r0Mapping.decodeExact "划定领海基点所在海岛的保护范围，并报国务院海洋主管部门备案" "领海基点所在的海岛，应当由海岛所在省、自治区、直辖市人民政府划定保护范围，报国务院海洋主管部门备案。")
    (prerequisites := ["海岛为领海基点所在"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p1r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "1"
    "领海基点及其保护范围周边应当设置明显标志。").literalModel
    "第37条第1款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p1r1]

@[legal_model] def nvArt37p1r1Mapping : LegalModel.EnumerationMapping nvArt37p1r1Model :=
  nvArt37p1r1Model.mapSingleExplicit "领海基点及其保护范围周边应当设置明显标志。" [.art37p1r1]

@[norm_projection] def nvArt37p1r1Projection : LegalModel.EnumerationProjection nvArt37p1r1Model :=
  nvArt37p1r1Mapping.statement .duty "相关单位"
    (decode := nvArt37p1r1Mapping.decodeExact "在领海基点及其保护范围周边设置明显标志" "领海基点及其保护范围周边应当设置明显标志。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p2r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "2"
    "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。").literalModel
    "第37条第2款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p2r0]

@[legal_model] def nvArt37p2r0Mapping : LegalModel.EnumerationMapping nvArt37p2r0Model :=
  nvArt37p2r0Model.mapSingleExplicit "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。" [.art37p2r0]

@[norm_projection] def nvArt37p2r0Projection : LegalModel.EnumerationProjection nvArt37p2r0Model :=
  nvArt37p2r0Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt37p2r0Mapping.decodeExact "在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动" "禁止在领海基点保护范围内进行工程建设以及其他可能改变该区域地形、地貌的活动。")
    (territorialScope := some "领海基点保护范围内")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p2r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "2"
    "确需进行以保护领海基点为目的的工程建设的，应当经过科学论证，报国务院海洋主管部门同意后依法办理审批手续。").literalModel
    "第37条第2款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p2r1]

@[legal_model] def nvArt37p2r1Mapping : LegalModel.EnumerationMapping nvArt37p2r1Model :=
  nvArt37p2r1Model.mapSingleExplicit "确需进行以保护领海基点为目的的工程建设的，应当经过科学论证，报国务院海洋主管部门同意后依法办理审批手续。" [.art37p2r1]

@[norm_projection] def nvArt37p2r1Projection : LegalModel.EnumerationProjection nvArt37p2r1Model :=
  nvArt37p2r1Mapping.statement .procedure "建设单位"
    (decode := nvArt37p2r1Mapping.decodeExact "经过科学论证，报国务院海洋主管部门同意后依法办理审批手续" "确需进行以保护领海基点为目的的工程建设的，应当经过科学论证，报国务院海洋主管部门同意后依法办理审批手续。")
    (prerequisites := ["确需进行以保护领海基点为目的的工程建设"])
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p3Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "3"
    "禁止损毁或者擅自移动领海基点标志。").literalModel
    "第37条第3款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p3]

@[legal_model] def nvArt37p3Mapping : LegalModel.EnumerationMapping nvArt37p3Model :=
  nvArt37p3Model.mapSingleExplicit "禁止损毁或者擅自移动领海基点标志。" [.art37p3]

@[norm_projection] def nvArt37p3Projection : LegalModel.EnumerationProjection nvArt37p3Model :=
  nvArt37p3Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt37p3Mapping.decodeExact "损毁或者擅自移动领海基点标志" "禁止损毁或者擅自移动领海基点标志。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p5r0Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "5"
    "任何单位和个人都有保护海岛领海基点的义务。").literalModel
    "第37条第5款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p5r0]

@[legal_model] def nvArt37p5r0Mapping : LegalModel.EnumerationMapping nvArt37p5r0Model :=
  nvArt37p5r0Model.mapSingleExplicit "任何单位和个人都有保护海岛领海基点的义务。" [.art37p5r0]

@[norm_projection] def nvArt37p5r0Projection : LegalModel.EnumerationProjection nvArt37p5r0Model :=
  nvArt37p5r0Mapping.statement .duty "任何单位和个人"
    (decode := nvArt37p5r0Mapping.decodeExact "保护海岛领海基点" "任何单位和个人都有保护海岛领海基点的义务。")
    (wrongActors := ["无关第三人"])

@[legal_model] def nvArt37p5r1Model : LegalModel (List PlanningWorksNormClause) :=
  (national.reading.source.atPosition (.ordinary 37) "5"
    "发现领海基点以及领海基点保护范围内的地形、地貌受到破坏的，应当及时向当地人民政府或者海洋主管部门报告。").literalModel
    "第37条第5款/项逐字对照规范分句。"
    "忠实绑定第37条官方原文该规范分句，与既有语义规则模型并行校验。"
    [.art37p5r1]

@[legal_model] def nvArt37p5r1Mapping : LegalModel.EnumerationMapping nvArt37p5r1Model :=
  nvArt37p5r1Model.mapSingleExplicit "发现领海基点以及领海基点保护范围内的地形、地貌受到破坏的，应当及时向当地人民政府或者海洋主管部门报告。" [.art37p5r1]

@[norm_projection] def nvArt37p5r1Projection : LegalModel.EnumerationProjection nvArt37p5r1Model :=
  nvArt37p5r1Mapping.statement .duty "发现破坏情况的单位或个人"
    (decode := nvArt37p5r1Mapping.decodeExact "及时向当地人民政府或者海洋主管部门报告" "发现领海基点以及领海基点保护范围内的地形、地貌受到破坏的，应当及时向当地人民政府或者海洋主管部门报告。")
    (prerequisites := ["发现领海基点以及领海基点保护范围内的地形、地貌受到破坏"])
    (proceduralTiming := some "及时")
    (wrongActors := ["无关第三人"])

end CnLaw.Semantics.IslandProtection.PlanningAndWorks
