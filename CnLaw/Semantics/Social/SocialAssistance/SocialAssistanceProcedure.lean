import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社会救助法》救助程序

2026-04-30 第十四届全国人民代表大会常务委员会第二十二次会议通过，2026-07-01 施行。
覆盖第三十七条（申请主体、管辖与委托）、第三十八条（教育、住房申请渠道）、
第四十四条（审核确认权限）、第四十五条（公示与书面告知）、第四十七条（动态调整、终止）、
第四十八条（调减、终止的正当程序）、第五十条（先行救助与补正）、
第五十二条（流散人员救助申请与实施）、第六十二条（不得要求提供可核实材料）。
第四十三条（入户调查、邻里访问、信函索证等调查核实）属外部调查程序，本模块只登记不建判定规则。
-/
namespace CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceProcedure
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取成立的充要条件"]
private theorem and_established_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

/-! ## 第三十七条：申请主体、管辖与委托 -/

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 37, "1"⟩
  quotation := "申请特困人员供养、最低生活保障、医疗救助、住房救助、就业救助，由本人或者与其共同生活的家庭成员向户籍所在地乡镇人民政府、街道办事处提出。有条件的地方可以有序推进持有居住证人员在居住地申请。"

@[legal_source] def art37p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 37, "2"⟩
  quotation := "申请临时救助，由本人或者与其共同生活的家庭成员向急难发生地乡镇人民政府、街道办事处提出。"

@[legal_source] def art37p3 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 37, "3"⟩
  quotation := "本人或者与其共同生活的家庭成员申请社会救助有困难的，可以委托村民委员会、居民委员会或者他人代为提出申请。"

@[legal_model, legal_non_action] inductive OrdinaryAid where
  | destituteSupport
  | basicLiving
  | medical
  | housing
  | employment
  deriving DecidableEq

@[legal_model] def ordinaryAids : LegalModel (List OrdinaryAid) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "第37条第1款列举特困人员供养、最低生活保障、医疗救助、住房救助、就业救助五类申请事项。"
     scopeNote := "只列本款明示五类事项。" },
   [.destituteSupport, .basicLiving, .medical, .housing, .employment]⟩

@[legal_model] def ordinaryAidsMapping : LegalModel.EnumerationMapping ordinaryAids where
  entries := [("特困人员供养", [.destituteSupport]), ("最低生活保障", [.basicLiving]),
    ("医疗救助", [.medical]), ("住房救助", [.housing]), ("就业救助", [.employment])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive ApplicationSubject where
  | self
  | cohabitingFamilyMember
  deriving DecidableEq

@[legal_model] def applicationSubjects : LegalModel (List ApplicationSubject) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "申请可由本人或者与其共同生活的家庭成员提出。"
     scopeNote := "两类申请主体并列，任一即可。" },
   [.self, .cohabitingFamilyMember]⟩

@[legal_model] def applicationSubjectsMapping : LegalModel.EnumerationMapping applicationSubjects where
  entries := [("本人", [.self]), ("与其共同生活的家庭成员", [.cohabitingFamilyMember])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure OrdinaryApplicationFacts where
  applicantSubject : FactStatus
  atHouseholdTownshipOrSubdistrict : FactStatus

@[legal_model] def ordinaryApplicationEligible (f : OrdinaryApplicationFacts) : FactStatus :=
  f.applicantSubject.and f.atHouseholdTownshipOrSubdistrict

@[legal_model] def ordinaryApplication :
    LegalModel (OrdinaryAid → OrdinaryApplicationFacts → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "五类救助申请由本人或者与其共同生活的家庭成员向户籍所在地乡镇人民政府、街道办事处提出。"
     scopeNote := "只判断申请主体与受理地；受理后的审核确认另见第44条以下。" },
   fun _aid f => ordinaryApplicationEligible f⟩

theorem ordinaryApplicationEligible_iff (aid : OrdinaryAid) (f : OrdinaryApplicationFacts) :
    ordinaryApplication.expected aid f = .established ↔
      f.applicantSubject = .established ∧ f.atHouseholdTownshipOrSubdistrict = .established := by
  simp [ordinaryApplication, ordinaryApplicationEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure ResidenceApplicationFacts where
  localArrangementExists : FactStatus
  holdsResidencePermit : FactStatus

@[legal_model] def residenceApplicationEligible (f : ResidenceApplicationFacts) : FactStatus :=
  f.localArrangementExists.and f.holdsResidencePermit

@[legal_model] def residenceApplication : LegalModel (ResidenceApplicationFacts → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal, .systematic]
     conclusion := "有条件的地方可以有序推进持有居住证人员在居住地申请社会救助。"
     scopeNote := "“有条件的地方”与“有序推进”作为地方实施条件输入，不等同于住户籍地申请的普遍规则。" },
   residenceApplicationEligible⟩

theorem residenceApplicationEligible_iff (f : ResidenceApplicationFacts) :
    residenceApplicationEligible f = .established ↔
      f.localArrangementExists = .established ∧ f.holdsResidencePermit = .established := by
  simp [residenceApplicationEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure TemporaryApplicationFacts where
  applicantSubject : FactStatus
  atDifficultyTownshipOrSubdistrict : FactStatus

@[legal_model] def temporaryApplicationEligible (f : TemporaryApplicationFacts) : FactStatus :=
  f.applicantSubject.and f.atDifficultyTownshipOrSubdistrict

@[legal_model] def temporaryApplication : LegalModel (TemporaryApplicationFacts → FactStatus) :=
  ⟨{ source := art37p2
     methods := [.literal]
     conclusion := "申请临时救助由本人或者与其共同生活的家庭成员向急难发生地乡镇人民政府、街道办事处提出。"
     scopeNote := "临时救助受理地为急难发生地，与第1款户籍所在地规则区分。" },
   temporaryApplicationEligible⟩

theorem temporaryApplicationEligible_iff (f : TemporaryApplicationFacts) :
    temporaryApplicationEligible f = .established ↔
      f.applicantSubject = .established ∧
        f.atDifficultyTownshipOrSubdistrict = .established := by
  simp [temporaryApplicationEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure EntrustedApplicationFacts where
  cannotApplyPersonally : FactStatus
  entrustedVillageOrResidentCommittee : FactStatus
  entrustedOther : FactStatus

@[legal_model] def entrustedApplicationEligible (f : EntrustedApplicationFacts) : FactStatus :=
  f.cannotApplyPersonally.and
    (f.entrustedVillageOrResidentCommittee.or f.entrustedOther)

@[legal_model] def entrustedApplication : LegalModel (EntrustedApplicationFacts → FactStatus) :=
  ⟨{ source := art37p3
     methods := [.literal]
     conclusion := "本人或者与其共同生活的家庭成员申请社会救助有困难的，可以委托村民委员会、居民委员会或者他人代为提出申请。"
     scopeNote := "委托以申请有困难为前提；受委托人两类并列。" },
   entrustedApplicationEligible⟩

theorem entrustedApplicationEligible_iff (f : EntrustedApplicationFacts) :
    entrustedApplicationEligible f = .established ↔
      f.cannotApplyPersonally = .established ∧
        (f.entrustedVillageOrResidentCommittee = .established ∨
          f.entrustedOther = .established) := by
  simp [entrustedApplicationEligible, FactStatus.and_eq_established_iff, or_established_iff]

/-! ## 第三十八条：教育、住房申请渠道 -/

@[legal_source] def art38p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 38, "1"⟩
  quotation := "申请教育救助，向就读学校提出，由学校按照国家有关规定实施。"

@[legal_source] def art38p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 38, "2"⟩
  quotation := "申请住房救助，也可以按照有关规定向县级以上地方人民政府住房保障部门提出。"

@[legal_model] structure EducationApplicationFacts where
  appliedToSchool : FactStatus

@[legal_model] def educationApplicationEligible (f : EducationApplicationFacts) : FactStatus :=
  f.appliedToSchool

@[legal_model] def educationApplication : LegalModel (EducationApplicationFacts → FactStatus) :=
  ⟨{ source := art38p1
     methods := [.literal]
     conclusion := "申请教育救助向就读学校提出，由学校按照国家有关规定实施。"
     scopeNote := "只判断申请渠道；学校实施的具体标准和程序依国家有关规定。" },
   educationApplicationEligible⟩

theorem educationApplicationEligible_iff (f : EducationApplicationFacts) :
    educationApplicationEligible f = .established ↔ f.appliedToSchool = .established := by
  simp [educationApplicationEligible]

@[legal_model] structure HousingApplicationFacts where
  appliedToHousingSecurityDepartment : FactStatus

@[legal_model] def housingAlternativeEligible (f : HousingApplicationFacts) : FactStatus :=
  f.appliedToHousingSecurityDepartment

@[legal_model] def housingAlternativeApplication :
    LegalModel (HousingApplicationFacts → FactStatus) :=
  ⟨{ source := art38p2
     methods := [.literal, .systematic]
     conclusion := "申请住房救助也可以按照有关规定向县级以上地方人民政府住房保障部门提出。"
     scopeNote := "“也可以”表明另有渠道，不排除第37条规定的乡镇人民政府、街道办事处渠道；有关规定另核。" },
   housingAlternativeEligible⟩

theorem housingAlternativeEligible_iff (f : HousingApplicationFacts) :
    housingAlternativeEligible f = .established ↔
      f.appliedToHousingSecurityDepartment = .established := by
  simp [housingAlternativeEligible]

/-! ## 第四十四条：审核确认权限 -/

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 44, "1"⟩
  quotation := "乡镇人民政府、街道办事处根据调查核实结果，提出审核意见，报请县级人民政府社会救助管理部门作出社会救助确认决定。"

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 44, "2"⟩
  quotation := "省、自治区、直辖市人民政府可以规定由乡镇人民政府、街道办事处作出社会救助确认决定。"

@[legal_model, legal_non_action] inductive ConfirmationAuthority where
  | countyAssistanceDepartment
  | townshipOrSubdistrict
  deriving DecidableEq

@[legal_model] def confirmationAuthorities : LegalModel (List ConfirmationAuthority) :=
  ⟨{ source := art44p1
     supporting := [⟨art44p2, .relatedProvision, "省级人民政府可以规定由乡镇人民政府、街道办事处作出确认决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "社会救助确认决定原则上由县级人民政府社会救助管理部门作出；省级人民政府可以规定由乡镇人民政府、街道办事处作出。"
     scopeNote := "两款规定的主体均为确认决定主体，第1款还规定乡镇、街道提出审核意见并报请。" },
   [.countyAssistanceDepartment, .townshipOrSubdistrict]⟩

@[legal_model] def confirmationAuthoritiesMapping :
    LegalModel.EnumerationMapping confirmationAuthorities where
  entries := [("县级人民政府社会救助管理部门", [.countyAssistanceDepartment]),
    ("乡镇人民政府、街道办事处", [.townshipOrSubdistrict])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure ConfirmationFacts where
  townshipReviewSubmitted : FactStatus
  provinceAssignsTownship : FactStatus

@[legal_model] def confirmationAuthority (f : ConfirmationFacts)
    (authority : ConfirmationAuthority) : FactStatus :=
  match authority with
  | .countyAssistanceDepartment => f.townshipReviewSubmitted
  | .townshipOrSubdistrict =>
      f.townshipReviewSubmitted.and f.provinceAssignsTownship

@[legal_model] def confirmationRoute :
    LegalModel (ConfirmationFacts → ConfirmationAuthority → FactStatus) :=
  ⟨{ source := art44p1
     supporting := [⟨art44p2, .relatedProvision, "第2款授权省级人民政府规定乡镇、街道作出确认决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "乡镇、街道办事处提出审核意见后报请县级社会救助管理部门确认；省级人民政府另有规定的，乡镇、街道办事处可以作出确认决定。"
     scopeNote := "不判断省级规定作出后县级部门权限是否保留；调查核实结果依第43条由外部认定。" },
   confirmationAuthority⟩

theorem confirmationRoute_iff (f : ConfirmationFacts) (a : ConfirmationAuthority) :
    confirmationRoute.expected f a = .established ↔
      f.townshipReviewSubmitted = .established ∧
        (a = .countyAssistanceDepartment ∨
          f.provinceAssignsTownship = .established) := by
  cases a <;> simp [confirmationRoute, confirmationAuthority,
    FactStatus.and_eq_established_iff]

/-! ## 第四十五条：确认决定的公开与书面告知 -/

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 45, "1"⟩
  quotation := "县级人民政府社会救助管理部门或者乡镇人民政府、街道办事处决定给予社会救助的，应当按照规定在申请家庭或者个人所在的村、社区等范围内公布社会救助确认决定；决定不给予社会救助的，应当书面告知申请人并说明理由。"

@[legal_model, legal_non_action] inductive DecisionOutcome where
  | grant
  | deny
  deriving DecidableEq

@[legal_model] def decisionOutcomes : LegalModel (List DecisionOutcome) :=
  ⟨{ source := art45
     methods := [.literal]
     conclusion := "决定给予社会救助与决定不给予社会救助适用不同告知方式。"
     scopeNote := "只列两种决定结果。" },
   [.grant, .deny]⟩

@[legal_model] def decisionOutcomesMapping : LegalModel.EnumerationMapping decisionOutcomes where
  entries := [("给予社会救助", [.grant]), ("不给予社会救助", [.deny])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure DecisionCase where
  outcome : DecisionOutcome
  published : FactStatus
  writtenNotice : FactStatus
  reasonsGiven : FactStatus

@[legal_model] def decisionDuty (c : DecisionCase) : FactStatus :=
  match c.outcome with
  | .grant => c.published
  | .deny => c.writtenNotice.and c.reasonsGiven

@[legal_model] def decisionObligations : LegalModel (DecisionCase → FactStatus) :=
  ⟨{ source := art45
     methods := [.literal]
     conclusion := "决定给予的，按规定在申请家庭或者个人所在村、社区等范围内公布确认决定；决定不给予的，书面告知申请人并说明理由。"
     scopeNote := "给予与不给予各自的公示、书面告知义务分别判断；公开范围和方式依规定。" },
   decisionDuty⟩

theorem decisionDuty_iff (c : DecisionCase) :
    decisionDuty c = .established ↔
      (c.outcome = .grant ∧ c.published = .established) ∨
        (c.outcome = .deny ∧ c.writtenNotice = .established ∧
          c.reasonsGiven = .established) := by
  rcases c with ⟨outcome, published, writtenNotice, reasonsGiven⟩
  cases outcome <;> simp [decisionDuty, FactStatus.and_eq_established_iff]

/-- 不予救助而未说明理由，决定告知义务不成立。 -/
theorem denial_without_reasons (w : FactStatus) :
    decisionDuty ⟨.deny, .established, w, .negated⟩ = .negated := by
  cases w <;> decide

/-! ## 第四十七条：根据变化调整、终止社会救助 -/

@[legal_source] def art47 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 47, "1"⟩
  quotation := "社会救助管理部门或者乡镇人民政府、街道办事处，可以根据社会救助对象家庭成员、经济状况等变化情况作出相应调整、终止社会救助决定。"

@[legal_model, legal_non_action] inductive DynamicChange where
  | familyMembers
  | economicSituation
  deriving DecidableEq

@[legal_model] def dynamicChanges : LegalModel (List DynamicChange) :=
  ⟨{ source := art47
     methods := [.literal]
     conclusion := "调整、终止社会救助决定可依据家庭成员、经济状况等变化情况作出。"
     scopeNote := "只列条文明示两类变化，末字“等”保留其他变化。" },
   [.familyMembers, .economicSituation]⟩

@[legal_model] def dynamicChangesMapping : LegalModel.EnumerationMapping dynamicChanges where
  entries := [("家庭成员", [.familyMembers]), ("经济状况", [.economicSituation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive DynamicDecisionKind where
  | adjust
  | terminate
  deriving DecidableEq

@[legal_model] def dynamicDecisionKinds : LegalModel (List DynamicDecisionKind) :=
  ⟨{ source := art47
     methods := [.literal]
     conclusion := "可以作出调整或者终止社会救助的决定。"
     scopeNote := "调整与终止并列为法定决定类型。" },
   [.adjust, .terminate]⟩

@[legal_model] def dynamicDecisionKindsMapping :
    LegalModel.EnumerationMapping dynamicDecisionKinds where
  entries := [("调整", [.adjust]), ("终止", [.terminate])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure ChangeFacts where
  familyMembersChanged : FactStatus
  economicSituationChanged : FactStatus
  otherChange : FactStatus

@[legal_model] def changeOccurred (f : ChangeFacts) : FactStatus :=
  f.familyMembersChanged.or (f.economicSituationChanged.or f.otherChange)

@[legal_model] def discretionaryAdjustment :
    LegalModel (ChangeFacts → DynamicDecisionKind → FactStatus) :=
  ⟨{ source := art47
     methods := [.literal]
     conclusion := "出现家庭成员、经济状况等变化的，可以作出相应调整或者终止社会救助决定。"
     scopeNote := "只判断变化事实是否成立及可作出的决定类型，不推定出现变化必须调整或者终止。" },
   fun f _decision => changeOccurred f⟩

theorem changeOccurred_iff (f : ChangeFacts) :
    changeOccurred f = .established ↔
      f.familyMembersChanged = .established ∨
        f.economicSituationChanged = .established ∨ f.otherChange = .established := by
  simp [changeOccurred, or_established_iff]

theorem discretionaryAdjustment_iff (f : ChangeFacts) (d : DynamicDecisionKind) :
    discretionaryAdjustment.expected f d = .established ↔
      f.familyMembersChanged = .established ∨
        f.economicSituationChanged = .established ∨ f.otherChange = .established := by
  simp [discretionaryAdjustment, changeOccurred, or_established_iff]

/-! ## 第四十八条：调减、终止的事前听取与事后书面告知 -/

@[legal_source] def art48 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 48, "1"⟩
  quotation := "社会救助管理部门或者乡镇人民政府、街道办事处作出调减、终止社会救助决定前应当听取社会救助对象的意见，作出决定后应当书面告知社会救助对象并说明理由。"

@[legal_model, legal_non_action] inductive ReductionKind where
  | reduce
  | terminate
  deriving DecidableEq

@[legal_model] def reductionKinds : LegalModel (List ReductionKind) :=
  ⟨{ source := art48
     methods := [.literal]
     conclusion := "调减、终止社会救助决定均适用事前听取意见、事后书面告知并说明理由的程序。"
     scopeNote := "只列调减与终止两种决定。" },
   [.reduce, .terminate]⟩

@[legal_model] def reductionKindsMapping : LegalModel.EnumerationMapping reductionKinds where
  entries := [("调减", [.reduce]), ("终止", [.terminate])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure ReductionProcedure where
  decision : ReductionKind
  heardBeforeDecision : FactStatus
  writtenNoticeAfterDecision : FactStatus
  reasonsGiven : FactStatus

@[legal_model] def reductionProcedureDuty (p : ReductionProcedure) : FactStatus :=
  p.heardBeforeDecision.and (p.writtenNoticeAfterDecision.and p.reasonsGiven)

@[legal_model] def reductionProcedure : LegalModel (ReductionProcedure → FactStatus) :=
  ⟨{ source := art48
     methods := [.literal]
     conclusion := "作出调减、终止决定前应当听取社会救助对象意见，作出决定后应当书面告知并说明理由。"
     scopeNote := "事前听取与事后书面告知的时间顺序由字段名标示，三项义务均须成立。三项分别取三值：任一项明确未履行的整体为否定；无明确否定但至少一项待核的整体为待核；三项均成立的才成立。" },
   reductionProcedureDuty⟩

theorem reductionProcedureDuty_iff (p : ReductionProcedure) :
    reductionProcedureDuty p = .established ↔
      p.heardBeforeDecision = .established ∧
        p.writtenNoticeAfterDecision = .established ∧ p.reasonsGiven = .established := by
  simp [reductionProcedureDuty, FactStatus.and_eq_established_iff]

theorem reductionProcedure_boundary (k : ReductionKind) (h w : FactStatus) :
    reductionProcedureDuty ⟨k, h, w, .negated⟩ = .negated := by
  cases k <;> cases h <;> cases w <;> decide

/-- 调减、终止程序：整体否定恰当且仅当至少一项明确未履行。 -/
theorem reductionProcedureDuty_negated_iff (p : ReductionProcedure) :
    reductionProcedureDuty p = .negated ↔
      p.heardBeforeDecision = .negated ∨
        p.writtenNoticeAfterDecision = .negated ∨ p.reasonsGiven = .negated := by
  rcases p with ⟨k, h, w, r⟩
  cases k <;> cases h <;> cases w <;> cases r <;> decide

/-- 调减、终止程序：整体待核恰当且仅当无明确否定且至少一项待核。 -/
theorem reductionProcedureDuty_undetermined_iff (p : ReductionProcedure) :
    reductionProcedureDuty p = .undetermined ↔
      p.heardBeforeDecision ≠ .negated ∧
        p.writtenNoticeAfterDecision ≠ .negated ∧ p.reasonsGiven ≠ .negated ∧
          (p.heardBeforeDecision = .undetermined ∨
            p.writtenNoticeAfterDecision = .undetermined ∨
              p.reasonsGiven = .undetermined) := by
  rcases p with ⟨k, h, w, r⟩
  cases k <;> cases h <;> cases w <;> cases r <;> decide

/-- 核对：仅听取记录待查，书面告知与理由均已履行，整体为待核而非否定。 -/
theorem reductionProcedure_pending_hearing_only (k : ReductionKind) :
    reductionProcedureDuty ⟨k, .undetermined, .established, .established⟩ = .undetermined := by
  cases k <;> decide

/-- 核对：明确未事先听取，事后书面告知与理由齐备，整体为否定。 -/
theorem reductionProcedure_heard_negated (k : ReductionKind) :
    reductionProcedureDuty ⟨k, .negated, .established, .established⟩ = .negated := by
  cases k <;> decide

/-- 核对：听取记录待查，但确定未书面告知，整体为否定。 -/
theorem reductionProcedure_pending_hearing_no_notice (k : ReductionKind) :
    reductionProcedureDuty ⟨k, .undetermined, .negated, .established⟩ = .negated := by
  cases k <;> decide

/-! ## 第五十条：先行救助与紧急情况解除后的补正 -/

@[legal_source] def art50 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 50, "1"⟩
  quotation := "对申请临时救助，情况紧急、救助金额较小、需立即采取救助措施的，应当先行救助。紧急情况解除后，应当按照规定补充说明情况。"

@[legal_model] structure AdvanceReliefFacts where
  urgency : FactStatus
  smallAmount : FactStatus
  immediateMeasuresNeeded : FactStatus

@[legal_model] def advanceReliefDuty (f : AdvanceReliefFacts) : FactStatus :=
  f.urgency.and (f.smallAmount.and f.immediateMeasuresNeeded)

@[legal_model] def advanceRelief : LegalModel (AdvanceReliefFacts → FactStatus) :=
  ⟨{ source := art50
     methods := [.literal]
     conclusion := "临时救助申请情况紧急、救助金额较小、需立即采取救助措施三要件同时满足的，应当先行救助。"
     scopeNote := "“救助金额较小”未给出量化标准，作为外部事实参数输入，不擅自补充数值。" },
   advanceReliefDuty⟩

theorem advanceReliefDuty_iff (f : AdvanceReliefFacts) :
    advanceReliefDuty f = .established ↔
      f.urgency = .established ∧ f.smallAmount = .established ∧
        f.immediateMeasuresNeeded = .established := by
  simp [advanceReliefDuty, FactStatus.and_eq_established_iff]

@[legal_model] structure SupplementFacts where
  emergencyEnded : FactStatus
  supplementedExplanation : FactStatus

@[legal_model] def supplementDuty (s : SupplementFacts) : FactStatus :=
  s.emergencyEnded.not.or s.supplementedExplanation

@[legal_model] def supplementAfterUrgency : LegalModel (SupplementFacts → FactStatus) :=
  ⟨{ source := art50
     methods := [.literal]
     conclusion := "紧急情况解除后，应当按照规定补充说明情况。"
     scopeNote := "紧急情况未解除时不产生补说明义务；紧急情况解除后已补说明即满足本项要求。" },
   supplementDuty⟩

theorem supplementDuty_iff (s : SupplementFacts) :
    supplementDuty s = .established ↔
      s.emergencyEnded = .negated ∨ s.supplementedExplanation = .established := by
  cases h : s.emergencyEnded <;> cases k : s.supplementedExplanation <;>
    simp [supplementDuty, h, k, FactStatus.not, FactStatus.or]

theorem supplement_after_ended (x : FactStatus) :
    supplementDuty ⟨.established, x⟩ = x := by
  cases x <;> decide

theorem supplement_before_ended (x : FactStatus) :
    supplementDuty ⟨.negated, x⟩ = .established := by
  cases x <;> decide

/-! ## 第五十二条：流散人员救助的申请与实施 -/

@[legal_source] def art52 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 52, "1"⟩
  quotation := "申请生活无着的流散人员救助，向急难发生地县级以上地方人民政府有关救助管理机构提出，也可以向急难发生地乡镇人民政府、街道办事处提出。救助管理机构对生活无着的流散人员实施救助。"

@[legal_model, legal_non_action] inductive VagrantChannel where
  | assistanceManagementAgency
  | townshipOrSubdistrict
  deriving DecidableEq

@[legal_model] def vagrantChannels : LegalModel (List VagrantChannel) :=
  ⟨{ source := art52
     methods := [.literal]
     conclusion := "流散人员救助申请可向急难发生地县级以上地方人民政府有关救助管理机构提出，也可以向急难发生地乡镇人民政府、街道办事处提出。"
     scopeNote := "两类受理主体并列；均要求在急难发生地。" },
   [.assistanceManagementAgency, .townshipOrSubdistrict]⟩

@[legal_model] def vagrantChannelsMapping : LegalModel.EnumerationMapping vagrantChannels where
  entries := [("县级以上地方人民政府有关救助管理机构", [.assistanceManagementAgency]),
    ("乡镇人民政府、街道办事处", [.townshipOrSubdistrict])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure VagrantApplicationFacts where
  atDifficultyLocation : FactStatus

@[legal_model] def vagrantApplicationEligible (f : VagrantApplicationFacts) : FactStatus :=
  f.atDifficultyLocation

@[legal_model] def vagrantApplication :
    LegalModel (VagrantChannel → VagrantApplicationFacts → FactStatus) :=
  ⟨{ source := art52
     methods := [.literal]
     conclusion := "流散人员救助申请可向急难发生地的救助管理机构或者乡镇人民政府、街道办事处提出。"
     scopeNote := "只判断受理地，不判断是否符合流散人员救助对象条件。" },
   fun _channel f => vagrantApplicationEligible f⟩

theorem vagrantApplicationEligible_iff (c : VagrantChannel) (f : VagrantApplicationFacts) :
    vagrantApplication.expected c f = .established ↔
      f.atDifficultyLocation = .established := by
  simp [vagrantApplication, vagrantApplicationEligible]

@[legal_model] structure VagrantAidFacts where
  isVagrantPerson : FactStatus

@[legal_model] def vagrantAidByAgencyEligible (f : VagrantAidFacts) : FactStatus :=
  f.isVagrantPerson

@[legal_model] def vagrantAidByAgency : LegalModel (VagrantAidFacts → FactStatus) :=
  ⟨{ source := art52
     methods := [.literal]
     conclusion := "救助管理机构对生活无着的流散人员实施救助。"
     scopeNote := "只判断实施救助的前提；具体救助内容另见第31条。" },
   vagrantAidByAgencyEligible⟩

theorem vagrantAidByAgencyEligible_iff (f : VagrantAidFacts) :
    vagrantAidByAgencyEligible f = .established ↔
      f.isVagrantPerson = .established := by
  simp [vagrantAidByAgencyEligible]

/-! ## 第六十二条：可核实情况不得要求对象提供 -/

@[legal_source] def art62p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 62, "2"⟩
  quotation := "对可以通过社会救助家庭经济状况核对机制核实的情况，社会救助管理部门不得要求社会救助对象提供。"

@[legal_model] structure VerificationFacts where
  verifiableThroughMechanism : FactStatus
  requestedFromRecipient : FactStatus

@[legal_model] def prohibitedRequest (f : VerificationFacts) : FactStatus :=
  f.verifiableThroughMechanism.and f.requestedFromRecipient

@[legal_model] def dataRequestProhibition :
    LegalModel (VerificationFacts → FactStatus) :=
  ⟨{ source := art62p2
     methods := [.literal]
     conclusion := "对可以通过社会救助家庭经济状况核对机制核实的情况，社会救助管理部门不得要求社会救助对象提供；已核实可核实而仍要求提供，则落入本款禁止范围。"
     scopeNote := "只判断要求提供行为是否被本款禁止，不另设法律责任；能否核实由核对机制实际能力认定。" },
   prohibitedRequest⟩

theorem prohibitedRequest_iff (f : VerificationFacts) :
    prohibitedRequest f = .established ↔
      f.verifiableThroughMechanism = .established ∧
        f.requestedFromRecipient = .established := by
  simp [prohibitedRequest, FactStatus.and_eq_established_iff]

theorem request_not_prohibited (r : FactStatus) :
    prohibitedRequest ⟨.negated, r⟩ = .negated := by
  cases r <;> rfl

end CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceProcedure
