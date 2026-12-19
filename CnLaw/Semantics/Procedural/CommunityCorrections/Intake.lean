import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国社区矫正法》决定机关、执行地与接收
2019-12-28 通过，2020-07-01 施行。第17、18、19、22条。
https://mzt.fujian.gov.cn/gk/zcfg/flfggz/202004/t20200401_5227017.htm

与同专题 `Execution`（第20、21、27、29、46至48条）衔接：本模块核对
决定作出时确定执行地的依据、调查评估的地位、决定机关的教育告知，
以及执行地社区矫正机构接收时的核对、登记与宣告。每次核对同一对象、
同一决定。未核实或证据冲突的单项事实记为未定，不推定成立或不成立。
刑法、刑事诉讼法规定的具体条件和程序不在本模块展开。
-/

namespace CnLaw.Semantics.CommunityCorrections.Intake
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值合取否定条件，供并列必要项的刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取未定条件：无确定否定且至少一项未定"]
theorem factStatus_and_undetermined_iff (a b : FactStatus) :
    a.and b = .undetermined ↔
      (a = .undetermined ∧ b ≠ .negated) ∨
        (b = .undetermined ∧ a ≠ .negated) := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值全合取否定条件：存在确定缺项"]
theorem factStatus_all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    simp only [FactStatus.all, factStatus_and_negated_iff, ih,
      List.mem_cons]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨.negated, Or.inl rfl, rfl⟩
      · exact ⟨.negated, Or.inr hy, rfl⟩
    · rintro ⟨y, rfl | hy, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨.negated, hy, rfl⟩

@[legal_auxiliary "三值全合取未定条件：无确定缺项且至少一项未定"]
theorem factStatus_all_undetermined_iff (xs : List FactStatus) :
    FactStatus.all xs = .undetermined ↔
      (∀ x ∈ xs, x ≠ .negated) ∧ ∃ x ∈ xs, x = .undetermined := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    simp only [FactStatus.all, factStatus_and_undetermined_iff, ih,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro (⟨rfl, hne⟩ | ⟨⟨hall, y, hy, rfl⟩, hne⟩)
      · refine ⟨⟨by decide, fun z hz hneg => ?_⟩, .undetermined,
          Or.inl rfl, rfl⟩
        exact hne (factStatus_all_negated_iff xs |>.mpr ⟨z, hz, hneg⟩)
      · exact ⟨⟨hne, hall⟩, .undetermined, Or.inr hy, rfl⟩
    · rintro ⟨⟨hne, hall⟩, y, rfl | hy, rfl⟩
      · exact Or.inl ⟨rfl, fun hneg =>
          (factStatus_all_negated_iff xs |>.mp hneg).elim
            fun z hz => hall z hz.1 hz.2⟩
      · exact Or.inr ⟨⟨hall, .undetermined, hy, rfl⟩, hne⟩

/-- 触发社区矫正的四类决定。暂予监外执行含决定与批准两种作出方式：
人民法院决定、监狱管理机关与公安机关批准，主体对应见 `authority`。 -/
@[legal_model, legal_non_action] inductive DecisionKind where
  | control | probation | parole | outsidePrison
  deriving DecidableEq

@[legal_model] def decisions : LegalModel (List DecisionKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "1"
        "社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。"
     methods := [.literal]
     conclusion := "四类决定作出时均须同时确定执行地，不待报到或移送后再定。"
     scopeNote := "只列决定种类与确定执行地的时点，各决定的实体条件另按刑法、刑事诉讼法核对。" },
   [.control, .probation, .parole, .outsidePrison]⟩

@[legal_model] def decisionsMapping : LegalModel.EnumerationMapping decisions where
  entries := [("判处管制", [.control]),
              ("宣告缓刑", [.probation]),
              ("裁定假释", [.parole]),
              ("决定或者批准暂予监外执行", [.outsidePrison])]

/-- 本法所称社区矫正决定机关的三类主体。 -/
@[legal_model, legal_non_action] inductive Organ where
  | court | prisonAdministration | police
  deriving DecidableEq

@[legal_model] def organs : LegalModel (List Organ) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "4"
        "本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。"
     methods := [.literal]
     conclusion := "决定机关限于人民法院、监狱管理机关与公安机关三类。"
     scopeNote := "只定主体范围，各主体能作出的决定种类见 authority。" },
   [.court, .prisonAdministration, .police]⟩

@[legal_model] def organsMapping : LegalModel.EnumerationMapping organs where
  entries := [("人民法院", [.court]),
              ("监狱管理机关", [.prisonAdministration]),
              ("公安机关", [.police])]

/-- 人民法院与公安机关引用已登记的机关类别；监狱管理机关在本专题
不另设类别引用。 -/
@[legal_model, legal_organization_use] def organRefs :
    OrganizationReferences organsMapping :=
  ⟨fun
    | .court => some (.organizationType
        CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .police => some (.organizationType
        CnLaw.Semantics.OrganizationAuthority.publicSecurityType)
    | .prisonAdministration => none⟩

/-- 主体与决定种类的对应：人民法院可判处管制、宣告缓刑、裁定假释、
决定暂予监外执行；监狱管理机关与公安机关仅批准暂予监外执行。 -/
@[legal_model] def authority : LegalModel (Organ → DecisionKind → FactStatus) :=
  ⟨{ source := organs.reading.source
     supporting := [⟨decisions.reading.source, .relatedProvision,
       "四类决定作出时均须确定执行地。"⟩]
     methods := [.literal]
     conclusion := "非人民法院主体作出管制、缓刑或假释决定，不属于本法所称决定机关的权限对应。"
     scopeNote := "只核主体与决定种类的对应，不判断个案决定是否符合刑法、刑事诉讼法的条件和程序。"
     externalFacts := ["作出决定的机关类别与决定种类。"] },
   fun organ kind => match organ, kind with
     | .court, _ => .established
     | _, .outsidePrison => .established
     | _, _ => .negated⟩

theorem court_decides_all (k : DecisionKind) :
    authority.expected .court k = .established := by cases k <;> rfl

theorem noncourt_only_outside_prison (o : Organ) (k : DecisionKind)
    (h : o ≠ .court) :
    authority.expected o k = .established ↔ k = .outsidePrison := by
  cases o <;> cases k <;> simp_all [authority]

theorem police_cannot_impose_control :
    authority.expected .police .control = .negated ∧
    authority.expected .prisonAdministration .parole = .negated := ⟨rfl, rfl⟩

/-- 执行地的确定依据：居住地、多地居住时的经常居住地，
以及居住地与经常居住地无法确定或不适宜时的原则确定。 -/
@[legal_model, legal_non_action] inductive PlaceRoute where
  | residence | habitualResidence | principleBased
  deriving DecidableEq

@[legal_model] def residenceRoutes : LegalModel (List PlaceRoute) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "2"
        "社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。"
     methods := [.literal]
     conclusion := "执行地以居住地为原则；多地居住时经常居住地是可选择的确定依据，非强制改定。"
     scopeNote := "居住地与经常居住地的认定标准不在本条展开，须外核。" },
   [.residence, .habitualResidence]⟩

@[legal_model] def residenceRoutesMapping :
    LegalModel.EnumerationMapping residenceRoutes where
  entries := [("居住地", [.residence]),
              ("经常居住地", [.habitualResidence])]

@[legal_model] def principleRoute : LegalModel (List PlaceRoute) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "3"
        "社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。"
     methods := [.literal]
     conclusion := "居住地、经常居住地无法确定或不适宜时，改按有利于接受矫正、融入社会的原则确定执行地。"
     scopeNote := "无法确定与不适宜是两个并列触发情形，任一成立即进入本款；原则的具体适用须个案判断。" },
   [.principleBased]⟩

@[legal_model] def principleRouteMapping :
    LegalModel.EnumerationMapping principleRoute where
  entries := [("有利于社区矫正对象接受矫正、更好地融入社会的原则",
    [.principleBased])]

/-- 核对一次执行地确定所援引的依据是否成立。`multiple` 为是否在多个
地方居住，`fallback` 为居住地、经常居住地是否无法确定或不适宜。 -/
@[legal_model] def placeCheck :
    LegalModel (PlaceRoute → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := residenceRoutes.reading.source
     supporting := [⟨principleRoute.reading.source, .relatedProvision,
       "无法确定或不适宜时改按原则确定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "原则确定只在无法确定或不适宜时成立；经常居住地依据还须以多地居住为前提。"
     scopeNote := "只核依据与前提的对应，不判断所定地点本身是否适当；前提未核实时保留未定。"
     externalFacts := ["是否多地居住，居住地与经常居住地能否确定及是否适宜。"] },
   fun route multiple fallback => match route with
     | .residence => fallback.not
     | .habitualResidence => multiple.and fallback.not
     | .principleBased => fallback⟩

theorem fallback_forces_principle (multiple : FactStatus) :
    placeCheck.expected .principleBased multiple .established = .established ∧
    placeCheck.expected .residence multiple .established = .negated ∧
    placeCheck.expected .habitualResidence multiple .established = .negated := by
  cases multiple <;> decide

theorem habitual_requires_multiple (fallback : FactStatus) :
    placeCheck.expected .habitualResidence .negated fallback = .negated ∧
    placeCheck.expected .habitualResidence .established .negated = .established := by
  cases fallback <;> decide

theorem single_residence_route :
    placeCheck.expected .residence .negated .negated = .established ∧
    placeCheck.expected .principleBased .negated .negated = .negated := ⟨rfl, rfl⟩

theorem unknown_fallback_stays_open (multiple : FactStatus) :
    placeCheck.expected .residence multiple .undetermined = .undetermined ∧
    placeCheck.expected .principleBased multiple .undetermined = .undetermined := by
  cases multiple <;> decide

/-- 多地居住与兜底触发的全部九种状态下，三条确定依据
（居住地、经常居住地、原则确定）的完整结果向量。多地居住且无需
兜底时居住地与经常居住地两条依据同时成立（经常居住地是可选而非
强制改定）；单地居住时经常居住地依据恒否定，兜底未核实时亦然。 -/
theorem place_routes_all_states :
    (placeCheck.expected .residence .established .established,
      placeCheck.expected .habitualResidence .established .established,
      placeCheck.expected .principleBased .established .established) =
        (.negated, .negated, .established) ∧
    (placeCheck.expected .residence .established .negated,
      placeCheck.expected .habitualResidence .established .negated,
      placeCheck.expected .principleBased .established .negated) =
        (.established, .established, .negated) ∧
    (placeCheck.expected .residence .established .undetermined,
      placeCheck.expected .habitualResidence .established .undetermined,
      placeCheck.expected .principleBased .established .undetermined) =
        (.undetermined, .undetermined, .undetermined) ∧
    (placeCheck.expected .residence .negated .established,
      placeCheck.expected .habitualResidence .negated .established,
      placeCheck.expected .principleBased .negated .established) =
        (.negated, .negated, .established) ∧
    (placeCheck.expected .residence .negated .negated,
      placeCheck.expected .habitualResidence .negated .negated,
      placeCheck.expected .principleBased .negated .negated) =
        (.established, .negated, .negated) ∧
    (placeCheck.expected .residence .negated .undetermined,
      placeCheck.expected .habitualResidence .negated .undetermined,
      placeCheck.expected .principleBased .negated .undetermined) =
        (.undetermined, .negated, .undetermined) ∧
    (placeCheck.expected .residence .undetermined .established,
      placeCheck.expected .habitualResidence .undetermined .established,
      placeCheck.expected .principleBased .undetermined .established) =
        (.negated, .negated, .established) ∧
    (placeCheck.expected .residence .undetermined .negated,
      placeCheck.expected .habitualResidence .undetermined .negated,
      placeCheck.expected .principleBased .undetermined .negated) =
        (.established, .undetermined, .negated) ∧
    (placeCheck.expected .residence .undetermined .undetermined,
      placeCheck.expected .habitualResidence .undetermined .undetermined,
      placeCheck.expected .principleBased .undetermined .undetermined) =
        (.undetermined, .undetermined, .undetermined) := by decide

/-- 调查评估的受托主体。 -/
@[legal_model, legal_non_action] inductive Assessor where
  | correctionInstitution | socialOrganization
  deriving DecidableEq

@[legal_model] def assessors : LegalModel (List Assessor) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 18 "1"
        "社区矫正决定机关根据需要，可以委托社区矫正机构或者有关社会组织对被告人或者罪犯的社会危险性和对所居住社区的影响，进行调查评估，提出意见，供决定社区矫正时参考。居民委员会、村民委员会等组织应当提供必要的协助。"
     methods := [.literal]
     conclusion := "委托对象限于社区矫正机构或有关社会组织，且以根据需要、可以委托的裁量方式进行。"
     scopeNote := "未委托不当然构成违反本条；受托组织的具体资格另核。" },
   [.correctionInstitution, .socialOrganization]⟩

@[legal_model] def assessorsMapping : LegalModel.EnumerationMapping assessors where
  entries := [("社区矫正机构", [.correctionInstitution]),
              ("有关社会组织", [.socialOrganization])]

/-- 调查评估须覆盖的两个方面。 -/
@[legal_model, legal_non_action] inductive Aspect where
  | socialDanger | communityImpact
  deriving DecidableEq

@[legal_model] def aspects : LegalModel (List Aspect) :=
  ⟨{ source := assessors.reading.source
     methods := [.literal]
     conclusion := "评估同时指向社会危险性与对所居住社区的影响，缺一方面即不完整。"
     scopeNote := "只核评估覆盖面，不判断评估结论本身是否正确。" },
   [.socialDanger, .communityImpact]⟩

@[legal_model] def aspectsMapping : LegalModel.EnumerationMapping aspects where
  entries := [("社会危险性", [.socialDanger]),
              ("对所居住社区的影响", [.communityImpact])]

theorem assessor_eligible (a : Assessor) : a ∈ assessors.expected := by
  cases a <;> decide

/-- 一次调查评估的三项判断：覆盖是否完整、必要协助的触发与提供状态、
所提意见是否取得决定效力。协助以 `Option FactStatus` 表达：未进行评估时
为 `none`（义务未触发，与已提供严格区分），进行时为协助提供状态，
是否进行未定时为 `some .undetermined`。意见效力以 `Option Bool` 表达：
评估进行时为 `some false`（仅供参考、不取得决定效力），未进行时为
`none`（无意见），是否进行未定时亦为 `none`（意见存在与否未定，
不推定其效力）。 -/
@[legal_model] def assessment :
    LegalModel (FactStatus → (Aspect → FactStatus) → FactStatus →
      FactStatus × Option FactStatus × Option Bool) :=
  ⟨{ source := assessors.reading.source
     methods := [.literal, .systematic]
     conclusion := "评估实际进行且两方面均覆盖才完整；协助义务随评估进行而触发，未进行时未触发；所提意见仅供决定时参考，永不取得决定效力。"
     scopeNote := "未进行评估时不产生完整评估或参考意见，协助义务亦不触发；是否进行未定时，仅在两方面均无确定缺失时完整性保留未定，任一方面确定未覆盖时完整性即否定。是否根据需要委托由决定机关裁量，本模型不强制委托。"
     externalFacts := ["评估是否进行、两方面是否均已评估、必要协助是否提供。"] },
   fun conducted covered assistance =>
     (conducted.and (FactStatus.all (aspects.expected.map covered)),
      match conducted with
      | .established => some assistance
      | .negated => none
      | .undetermined => some .undetermined,
      match conducted with
      | .established => some false
      | _ => none)⟩

theorem assessment_complete_iff (c h : FactStatus) (a : Aspect → FactStatus) :
    (assessment.expected c a h).1 = .established ↔
      c = .established ∧ a .socialDanger = .established ∧
        a .communityImpact = .established := by
  simp [assessment, aspects, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 完整性否定当且仅当未进行，或任一方面确定未覆盖；是否进行
未定但已知一方面未覆盖时，完整性是否定而非未定。 -/
theorem assessment_completeness_negated_iff (c h : FactStatus)
    (a : Aspect → FactStatus) :
    (assessment.expected c a h).1 = .negated ↔
      c = .negated ∨ a .socialDanger = .negated ∨
        a .communityImpact = .negated := by
  cases c <;> cases hs : a .socialDanger <;>
    cases hi : a .communityImpact <;>
    simp [assessment, aspects, FactStatus.all, FactStatus.and, hs, hi]

/-- 完整性未定当且仅当无确定缺失（已进行与否、两方面覆盖均未被
否定）且至少一项未定。 -/
theorem assessment_completeness_undetermined_iff (c h : FactStatus)
    (a : Aspect → FactStatus) :
    (assessment.expected c a h).1 = .undetermined ↔
      c ≠ .negated ∧ a .socialDanger ≠ .negated ∧
        a .communityImpact ≠ .negated ∧
        (c = .undetermined ∨ a .socialDanger = .undetermined ∨
          a .communityImpact = .undetermined) := by
  cases c <;> cases hs : a .socialDanger <;>
    cases hi : a .communityImpact <;>
    simp [assessment, aspects, FactStatus.all, FactStatus.and, hs, hi]

theorem assistance_required_when_conducted (a : Aspect → FactStatus)
    (h : FactStatus) :
    (assessment.expected .established a h).2.1 = some h ∧
    (assessment.expected .negated a h).2.1 = none ∧
    (assessment.expected .undetermined a h).2.1 = some .undetermined := by
  simp [assessment]

theorem opinion_is_reference_only (h : FactStatus) (a : Aspect → FactStatus)
    (o : Organ) (k : DecisionKind) :
    (assessment.expected .established a h).2.2 = some false ∧
    (assessment.expected .established a h).2.2 ≠ some true ∧
    authority.expected o k =
      (match o, k with
       | .court, _ => .established
       | _, .outsidePrison => .established
       | _, _ => .negated) := by
  refine ⟨rfl, by simp [assessment], ?_⟩
  cases o <;> cases k <;> rfl

theorem unconducted_assessment_not_complete (h : FactStatus)
    (a : Aspect → FactStatus) :
    (assessment.expected .negated a h).1 = .negated ∧
    (assessment.expected .negated a h).2.1 = none ∧
    (assessment.expected .negated a h).2.2 = none ∧
    (assessment.expected .undetermined a h).2.2 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 决定作出须依照的外部法源条件与程序。 -/
@[legal_model] def decisionBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 19 "1"
        "社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。"
     methods := [.literal]
     conclusion := "条件与程序两项均须符合刑法、刑事诉讼法等法律的规定。"
     scopeNote := "具体条件和程序在刑法、刑事诉讼法中核对，本模型只保留两项的合取结构。"
     externalFacts := ["个案是否符合相应实体条件与法定程序。"] },
   fun conditions procedure => conditions.and procedure⟩

theorem decision_basis_iff (c p : FactStatus) :
    decisionBasis.expected c p = .established ↔
      c = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff c p

/-- 决定机关教育告知的四项内容。 -/
@[legal_model, legal_non_action] inductive NoticeItem where
  | education | rulesToObey | legalConsequences | reportOrder
  deriving DecidableEq

@[legal_model] def noticeItems : LegalModel (List NoticeItem) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 19 "2"
        "社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。"
     methods := [.literal]
     conclusion := "教育告知须含进行教育、应当遵守的规定、违反规定的法律后果，并责令按时报到。"
     scopeNote := "只核告知内容是否齐全，不判断对象是否实际理解。" },
   [.education, .rulesToObey, .legalConsequences, .reportOrder]⟩

@[legal_model] def noticeItemsMapping :
    LegalModel.EnumerationMapping noticeItems where
  entries := [("进行教育", [.education]),
              ("应当遵守的规定", [.rulesToObey]),
              ("违反规定的法律后果", [.legalConsequences]),
              ("责令其按时报到", [.reportOrder])]

@[legal_model] def noticeCheck :
    LegalModel ((NoticeItem → FactStatus) → FactStatus) :=
  ⟨{ source := noticeItems.reading.source
     methods := [.literal]
     conclusion := "四项齐全才通过本款检查，任一确定缺失即可否定。"
     scopeNote := "限决定机关在决定环节的教育告知；接收时的宣告另按第22条核对。"
     externalFacts := ["四项内容是否均已进行、告知或责令。"] },
   fun done => FactStatus.all (noticeItems.expected.map done)⟩

theorem notice_complete_iff (done : NoticeItem → FactStatus) :
    noticeCheck.expected done = .established ↔
      done .education = .established ∧
      done .rulesToObey = .established ∧
      done .legalConsequences = .established ∧
      done .reportOrder = .established := by
  simp [noticeCheck, noticeItems, FactStatus.all,
    FactStatus.and_eq_established_iff]

/-- 教育告知否定当且仅当四项中存在确定缺项。 -/
theorem notice_negated_iff (done : NoticeItem → FactStatus) :
    noticeCheck.expected done = .negated ↔
      done .education = .negated ∨ done .rulesToObey = .negated ∨
        done .legalConsequences = .negated ∨
        done .reportOrder = .negated := by
  cases h1 : done .education <;> cases h2 : done .rulesToObey <;>
    cases h3 : done .legalConsequences <;> cases h4 : done .reportOrder <;>
    simp [noticeCheck, noticeItems, FactStatus.all, FactStatus.and, h1, h2, h3, h4]

/-- 教育告知未定当且仅当四项均无确定缺失且至少一项未定。 -/
theorem notice_undetermined_iff (done : NoticeItem → FactStatus) :
    noticeCheck.expected done = .undetermined ↔
      done .education ≠ .negated ∧ done .rulesToObey ≠ .negated ∧
        done .legalConsequences ≠ .negated ∧
        done .reportOrder ≠ .negated ∧
        (done .education = .undetermined ∨
          done .rulesToObey = .undetermined ∨
          done .legalConsequences = .undetermined ∨
          done .reportOrder = .undetermined) := by
  cases h1 : done .education <;> cases h2 : done .rulesToObey <;>
    cases h3 : done .legalConsequences <;> cases h4 : done .reportOrder <;>
    simp [noticeCheck, noticeItems, FactStatus.all, FactStatus.and, h1, h2, h3, h4]

theorem notice_missing_consequences (done : NoticeItem → FactStatus)
    (h : done .legalConsequences = .negated) :
    noticeCheck.expected done = .negated := by
  simp [noticeCheck, noticeItems, FactStatus.all, h]
  cases done .education <;> cases done .rulesToObey <;> rfl

/-- 接收时的四项核对与登记步骤。 -/
@[legal_model, legal_non_action] inductive IntakeStep where
  | checkDocuments | verifyIdentity | register | createArchive
  deriving DecidableEq

@[legal_model] def intakeSteps : LegalModel (List IntakeStep) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 22 "1"
        "社区矫正机构应当依法接收社区矫正对象，核对法律文书、核实身份、办理接收登记、建立档案，并宣告社区矫正对象的犯罪事实、执行社区矫正的期限以及应当遵守的规定。"
     methods := [.literal]
     conclusion := "接收须依次完成核对法律文书、核实身份、办理接收登记与建立档案。"
     scopeNote := "只核四项是否完成，不判断文书或身份核对的结论是否正确。" },
   [.checkDocuments, .verifyIdentity, .register, .createArchive]⟩

@[legal_model] def intakeStepsMapping :
    LegalModel.EnumerationMapping intakeSteps where
  entries := [("核对法律文书", [.checkDocuments]),
              ("核实身份", [.verifyIdentity]),
              ("办理接收登记", [.register]),
              ("建立档案", [.createArchive])]

/-- 接收时宣告的三项内容。 -/
@[legal_model, legal_non_action] inductive DeclarationItem where
  | crimeFacts | correctionPeriod | rulesToObey
  deriving DecidableEq

@[legal_model] def declarationItems : LegalModel (List DeclarationItem) :=
  ⟨{ source := intakeSteps.reading.source
     methods := [.literal]
     conclusion := "宣告须含犯罪事实、执行社区矫正的期限与应当遵守的规定。"
     scopeNote := "与第19条决定环节的告知分开核对，两处内容不互相替代。" },
   [.crimeFacts, .correctionPeriod, .rulesToObey]⟩

@[legal_model] def declarationItemsMapping :
    LegalModel.EnumerationMapping declarationItems where
  entries := [("犯罪事实", [.crimeFacts]),
              ("执行社区矫正的期限", [.correctionPeriod]),
              ("应当遵守的规定", [.rulesToObey])]

@[legal_model] def intakeCheck :
    LegalModel ((IntakeStep → FactStatus) → (DeclarationItem → FactStatus) →
      FactStatus) :=
  ⟨{ source := intakeSteps.reading.source
     methods := [.literal, .systematic]
     conclusion := "四项步骤与三项宣告全部完成，接收才通过本条检查。"
     scopeNote := "限执行地社区矫正机构的一次接收；报到与移送时限按第21条另核。"
     externalFacts := ["四项步骤与三项宣告是否均已完成。"] },
   fun step declared =>
     (FactStatus.all (intakeSteps.expected.map step)).and
       (FactStatus.all (declarationItems.expected.map declared))⟩

theorem intake_complete_iff (step : IntakeStep → FactStatus)
    (declared : DeclarationItem → FactStatus) :
    intakeCheck.expected step declared = .established ↔
      (step .checkDocuments = .established ∧
       step .verifyIdentity = .established ∧
       step .register = .established ∧
       step .createArchive = .established) ∧
      (declared .crimeFacts = .established ∧
       declared .correctionPeriod = .established ∧
       declared .rulesToObey = .established) := by
  simp [intakeCheck, intakeSteps, declarationItems, FactStatus.all,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 接收否定当且仅当四项步骤与三项宣告中存在确定缺项；仅漏宣告
期限一项亦否定，不降为未定。 -/
theorem intake_negated_iff (step : IntakeStep → FactStatus)
    (declared : DeclarationItem → FactStatus) :
    intakeCheck.expected step declared = .negated ↔
      step .checkDocuments = .negated ∨ step .verifyIdentity = .negated ∨
        step .register = .negated ∨ step .createArchive = .negated ∨
        declared .crimeFacts = .negated ∨
        declared .correctionPeriod = .negated ∨
        declared .rulesToObey = .negated := by
  simp only [intakeCheck, intakeSteps, declarationItems, List.map_cons,
    List.map_nil, factStatus_and_negated_iff, factStatus_all_negated_iff,
    List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, or_assoc]

/-- 接收未定当且仅当七项均无确定缺失且至少一项未定；身份核实
未明仅在其他六项均无确定缺失时使接收保留未定。 -/
theorem intake_undetermined_iff (step : IntakeStep → FactStatus)
    (declared : DeclarationItem → FactStatus) :
    intakeCheck.expected step declared = .undetermined ↔
      step .checkDocuments ≠ .negated ∧ step .verifyIdentity ≠ .negated ∧
        step .register ≠ .negated ∧ step .createArchive ≠ .negated ∧
        declared .crimeFacts ≠ .negated ∧
        declared .correctionPeriod ≠ .negated ∧
        declared .rulesToObey ≠ .negated ∧
        (step .checkDocuments = .undetermined ∨
          step .verifyIdentity = .undetermined ∨
          step .register = .undetermined ∨
          step .createArchive = .undetermined ∨
          declared .crimeFacts = .undetermined ∨
          declared .correctionPeriod = .undetermined ∨
          declared .rulesToObey = .undetermined) := by
  have hs : FactStatus.all (intakeSteps.expected.map step) = .undetermined ↔
      (step .checkDocuments ≠ .negated ∧ step .verifyIdentity ≠ .negated ∧
        step .register ≠ .negated ∧ step .createArchive ≠ .negated) ∧
      (step .checkDocuments = .undetermined ∨
        step .verifyIdentity = .undetermined ∨
        step .register = .undetermined ∨
        step .createArchive = .undetermined) := by
    simp only [intakeSteps, List.map_cons, List.map_nil,
      factStatus_all_undetermined_iff, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, or_false, or_and_right,
      exists_or, exists_eq_left, forall_eq]
  have hd : FactStatus.all (declarationItems.expected.map declared) =
        .undetermined ↔
      (declared .crimeFacts ≠ .negated ∧
        declared .correctionPeriod ≠ .negated ∧
        declared .rulesToObey ≠ .negated) ∧
      (declared .crimeFacts = .undetermined ∨
        declared .correctionPeriod = .undetermined ∨
        declared .rulesToObey = .undetermined) := by
    simp only [declarationItems, List.map_cons, List.map_nil,
      factStatus_all_undetermined_iff, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, or_false, or_and_right,
      exists_or, exists_eq_left, forall_eq]
  have hsn : FactStatus.all (intakeSteps.expected.map step) ≠ .negated ↔
      step .checkDocuments ≠ .negated ∧ step .verifyIdentity ≠ .negated ∧
        step .register ≠ .negated ∧ step .createArchive ≠ .negated := by
    simp only [ne_eq, intakeSteps, List.map_cons, List.map_nil,
      factStatus_all_negated_iff, List.mem_cons, List.not_mem_nil,
      or_false, or_and_right, exists_or, exists_eq_left, not_or]
  have hdn : FactStatus.all (declarationItems.expected.map declared) ≠
        .negated ↔
      declared .crimeFacts ≠ .negated ∧
        declared .correctionPeriod ≠ .negated ∧
        declared .rulesToObey ≠ .negated := by
    simp only [ne_eq, declarationItems, List.map_cons, List.map_nil,
      factStatus_all_negated_iff, List.mem_cons, List.not_mem_nil,
      or_false, or_and_right, exists_or, exists_eq_left, not_or]
  simp only [intakeCheck, factStatus_and_undetermined_iff, hs, hd, hsn, hdn]
  constructor
  · rintro (⟨⟨⟨a, b, c, d⟩, u⟩, e, f, g⟩ | ⟨⟨⟨e, f, g⟩, u⟩, a, b, c, d⟩)
    · refine ⟨a, b, c, d, e, f, g, ?_⟩
      rcases u with u | u | u | u
      · exact Or.inl u
      · exact Or.inr (Or.inl u)
      · exact Or.inr (Or.inr (Or.inl u))
      · exact Or.inr (Or.inr (Or.inr (Or.inl u)))
    · refine ⟨a, b, c, d, e, f, g, ?_⟩
      rcases u with u | u | u
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl u))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl u)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr u)))))
  · rintro ⟨a, b, c, d, e, f, g, u⟩
    rcases u with u | u | u | u | u | u | u
    · exact Or.inl ⟨⟨⟨a, b, c, d⟩, Or.inl u⟩, e, f, g⟩
    · exact Or.inl ⟨⟨⟨a, b, c, d⟩, Or.inr (Or.inl u)⟩, e, f, g⟩
    · exact Or.inl ⟨⟨⟨a, b, c, d⟩, Or.inr (Or.inr (Or.inl u))⟩, e, f, g⟩
    · exact Or.inl ⟨⟨⟨a, b, c, d⟩, Or.inr (Or.inr (Or.inr u))⟩, e, f, g⟩
    · exact Or.inr ⟨⟨⟨e, f, g⟩, Or.inl u⟩, a, b, c, d⟩
    · exact Or.inr ⟨⟨⟨e, f, g⟩, Or.inr (Or.inl u)⟩, a, b, c, d⟩
    · exact Or.inr ⟨⟨⟨e, f, g⟩, Or.inr (Or.inr u)⟩, a, b, c, d⟩

theorem intake_missing_archive (step : IntakeStep → FactStatus)
    (declared : DeclarationItem → FactStatus)
    (h : step .createArchive = .negated) :
    intakeCheck.expected step declared = .negated := by
  simp [intakeCheck, intakeSteps, declarationItems, FactStatus.all, h]
  cases step .checkDocuments <;> cases step .verifyIdentity <;>
    cases step .register <;> rfl

example : organRefs.referent .court =
      some (.organizationType
        CnLaw.Semantics.OrganizationAuthority.peopleCourtType) ∧
    organRefs.referent .police =
      some (.organizationType
        CnLaw.Semantics.OrganizationAuthority.publicSecurityType) ∧
    organRefs.referent .prisonAdministration = none := ⟨rfl, rfl, rfl⟩

-- 法源条号回归：各模型绑定的条号不得漂移。
example : decisions.reading.source.provision.article = 17 ∧
    organs.reading.source.provision.article = 17 ∧
    residenceRoutes.reading.source.provision.article = 17 ∧
    principleRoute.reading.source.provision.article = 17 ∧
    assessors.reading.source.provision.article = 18 ∧
    decisionBasis.reading.source.provision.article = 19 ∧
    noticeItems.reading.source.provision.article = 19 ∧
    intakeSteps.reading.source.provision.article = 22 := by decide

example : intakeCheck.expected
    (fun s => if s = .verifyIdentity then .undetermined else .established)
    (fun _ => .established) = .undetermined := by decide

end CnLaw.Semantics.CommunityCorrections.Intake
