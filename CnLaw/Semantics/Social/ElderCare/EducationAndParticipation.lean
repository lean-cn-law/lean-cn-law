import CnLaw.Semantics.Social.ElderCare.GuardianshipAndServices

/-!
# 老年人权益保障法第71、72条 继续受教育权、教育工作与适老活动
2018-12-29 第三次修正并施行。2026-12-30 核对第2、71、72、85条和主席令第二十四号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_3c63a2ea4deb48c3810cfe7390a591e8.html
https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml

复用本法第2条的身份模型。继续受教育权、国家发展老年教育、各级政府工作和活动的目的分开核实。
-/

namespace CnLaw.Semantics.Social.ElderCare.EducationAndParticipation
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.ElderCare.GuardianshipAndServices (elder elder_iff)

@[legal_model, legal_non_action] inductive EducationRule where
  | continuing
  | system
  | publicWork
  | participation
  deriving Repr, DecidableEq

@[legal_model] def continuingClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_012", "2018-12-29"⟩ (ArticleId.ordinary 71) "1"
       "老年人有继续受教育的权利。"
     methods := [.literal]
     conclusion := "老年人有继续受教育的权利。"
     scopeNote := "主体认定依第2条，不判断某一课程的录取或费用。" },
    [.continuing]⟩

@[legal_model] def continuingMapping : LegalModel.EnumerationMapping continuingClause :=
  continuingClause.mapSingleExplicit
    "老年人有继续受教育的权利" [.continuing]

@[norm_projection] def continuingProjection :
    LegalModel.EnumerationProjection continuingClause :=
  continuingMapping.statement .right "老年人"
    (decode := continuingMapping.decodeExact
      "继续受教育"
      "老年人有继续受教育的权利")
    (wrongActors := ["老年学校"])

@[legal_model] def systemClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_012", "2018-12-29"⟩ (ArticleId.ordinary 71) "2"
       "国家发展老年教育，把老年教育纳入终身教育体系，鼓励社会办好各类老年学校。"
     methods := [.literal]
     conclusion := "国家发展老年教育，将其纳入终身教育体系，鼓励社会办好各类老年学校。"
     scopeNote := "鼓励社会办学不等于要求任一社会组织开办学校。" },
    [.system]⟩

@[legal_model] def systemMapping : LegalModel.EnumerationMapping systemClause :=
  systemClause.mapSingleExplicit
    "国家发展老年教育，把老年教育纳入终身教育体系，鼓励社会办好各类老年学校" [.system]

@[norm_projection] def systemProjection :
    LegalModel.EnumerationProjection systemClause :=
  systemMapping.statement .duty "国家"
    (decode := systemMapping.decodeExact
      "发展老年教育，把老年教育纳入终身教育体系，鼓励社会办好各类老年学校"
      "国家发展老年教育，把老年教育纳入终身教育体系，鼓励社会办好各类老年学校")
    (wrongActors := ["个别社会组织"])

@[legal_model] def publicWorkClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_012", "2018-12-29"⟩ (ArticleId.ordinary 71) "3"
       "各级人民政府对老年教育应当加强领导，统一规划，加大投入。"
     methods := [.literal]
     conclusion := "各级政府应当加强对老年教育的领导，统一规划并加大投入。"
     scopeNote := "分别核查同一政府在所涉期间的工作，不以任一笔支出推定投入已经增加。" },
    [.publicWork]⟩

@[legal_model] def publicWorkMapping : LegalModel.EnumerationMapping publicWorkClause :=
  publicWorkClause.mapSingleExplicit
    "各级人民政府对老年教育应当加强领导，统一规划，加大投入" [.publicWork]

@[norm_projection] def publicWorkProjection :
    LegalModel.EnumerationProjection publicWorkClause :=
  publicWorkMapping.statement .duty "各级人民政府"
    (decode := publicWorkMapping.decodeExact
      "对老年教育加强领导，统一规划，加大投入"
      "各级人民政府对老年教育应当加强领导，统一规划，加大投入")
    (wrongActors := ["学校举办者"])

@[legal_model] def participationClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_012", "2018-12-29"⟩ (ArticleId.ordinary 72) "1"
       "国家和社会采取措施，开展适合老年人的群众性文化、体育、娱乐活动，丰富老年人的精神文化生活。"
     methods := [.literal]
     conclusion := "国家和社会采取措施开展适老的群众性文化、体育、娱乐活动，以丰富老年人的精神文化生活。"
     scopeNote := "核查具体活动与条文方向是否相符，单个项目不代表全部措施。" },
    [.participation]⟩

@[legal_model] def participationMapping : LegalModel.EnumerationMapping participationClause :=
  participationClause.mapSingleExplicit
    "国家和社会采取措施，开展适合老年人的群众性文化、体育、娱乐活动，丰富老年人的精神文化生活" [.participation]

@[norm_projection] def participationProjection :
    LegalModel.EnumerationProjection participationClause :=
  participationMapping.statement .purpose "国家和社会"
    (decode := participationMapping.decodeExact
      "开展适合老年人的群众性文化、体育、娱乐活动，丰富老年人的精神文化生活"
      "国家和社会采取措施，开展适合老年人的群众性文化、体育、娱乐活动，丰富老年人的精神文化生活")
    (wrongActors := ["参加活动的老年人"])

example :
    [continuingClause.expected, systemClause.expected, publicWorkClause.expected,
     participationClause.expected].flatten =
     [.continuing, .system, .publicWork, .participation] := rfl

/-! ## 第71条第1款 继续受教育权的主体 -/

@[legal_model] def studyRight : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := continuingClause.reading.source
     methods := [.literal]
     conclusion := "符合本法老年人定义的公民享有继续受教育权。"
     scopeNote := "未达到本法年龄不否定依据其他规定享有的受教育权。"
     externalFacts := ["已满周岁数、公民身份。"] },
    fun age citizen => elder.expected age citizen⟩

theorem study_right_iff (age : Option Nat) (c : FactStatus) :
    studyRight.expected age c = .established ↔
      c = .established ∧ ∃ n, age = some n ∧ 60 ≤ n :=
  elder_iff age c

theorem study_right_excluded (age : Option Nat) (c : FactStatus) :
    studyRight.expected age c = .negated ↔
      c = .negated ∨ ∃ n, age = some n ∧ n < 60 := by
  cases age with
  | none => simp [studyRight, elder, FactStatus.and_eq_negated_iff]
  | some n =>
    by_cases h : 60 ≤ n
    · simp [studyRight, elder, FactStatus.and_eq_negated_iff, h, FactStatus.ofBool, Nat.not_lt.mpr h]
    · simp [studyRight, elder, FactStatus.and_eq_negated_iff, h, FactStatus.ofBool, Nat.lt_of_not_ge h]

theorem study_right_at_sixty :
    studyRight.expected (some 0) .established = .negated ∧
    studyRight.expected (some 59) .established = .negated ∧
    studyRight.expected (some 60) .established = .established ∧
    studyRight.expected (some 61) .negated = .negated ∧
    studyRight.expected (some 100) .established = .established ∧
    studyRight.expected none .established = .undetermined ∧
    studyRight.expected (some 60) .undetermined = .undetermined := by decide

/-! ## 第71条第2、3款 国家发展措施和各级政府工作 -/

@[legal_model] structure SystemWork where
  developsEducation : FactStatus
  lifelongSystem : FactStatus
  encouragesSchools : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def policyGap : LegalModel (FactStatus → SystemWork → FactStatus) :=
  ⟨{ source := systemClause.reading.source
     methods := [.literal]
     conclusion := "国家发展老年教育、纳入终身教育体系、鼓励社会办好各类老年学校三项中有欠缺。"
     scopeNote := "鼓励措施与某一学校是否实际开办、录取了哪些学生分开。"
     externalFacts := ["是否国家层面，是否发展老年教育、纳入终身教育体系、鼓励社会办好各类老年学校。"] },
    fun state w => state.and
      (w.developsEducation.and (w.lifelongSystem.and w.encouragesSchools)).not⟩

theorem policy_gap_iff (s : FactStatus) (w : SystemWork) :
    policyGap.expected s w = .established ↔
      s = .established ∧ (w.developsEducation = .negated ∨
        w.lifelongSystem = .negated ∨ w.encouragesSchools = .negated) := by
  simp only [policyGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem policy_gap_excluded (s : FactStatus) (w : SystemWork) :
    policyGap.expected s w = .negated ↔
      s = .negated ∨ (w.developsEducation = .established ∧
        w.lifelongSystem = .established ∧ w.encouragesSchools = .established) := by
  simp only [policyGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure GovernmentWork where
  strongerLeadership : FactStatus
  unifiedPlanning : FactStatus
  increasedInvestment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def governmentGap : LegalModel (FactStatus → GovernmentWork → FactStatus) :=
  ⟨{ source := publicWorkClause.reading.source
     methods := [.literal]
     conclusion := "所核政府对老年教育加强领导、统一规划、加大投入中有欠缺。"
     scopeNote := "按同一政府、同一核查期间评价。投入是否加大需有可比依据，本款未规定增幅。"
     externalFacts := ["是否各级人民政府之一，是否加强领导、统一规划、加大老年教育投入。"] },
    fun government w => government.and
      (w.strongerLeadership.and (w.unifiedPlanning.and w.increasedInvestment)).not⟩

theorem government_gap_iff (g : FactStatus) (w : GovernmentWork) :
    governmentGap.expected g w = .established ↔
      g = .established ∧ (w.strongerLeadership = .negated ∨
        w.unifiedPlanning = .negated ∨ w.increasedInvestment = .negated) := by
  simp only [governmentGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem government_gap_excluded (g : FactStatus) (w : GovernmentWork) :
    governmentGap.expected g w = .negated ↔
      g = .negated ∨ (w.strongerLeadership = .established ∧
        w.unifiedPlanning = .established ∧ w.increasedInvestment = .established) := by
  simp only [governmentGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem policy_and_government_can_diverge :
    policyGap.expected .established ⟨.established, .negated, .established⟩ = .established ∧
    governmentGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    policyGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    governmentGap.expected .established ⟨.established, .negated, .established⟩ = .established ∧
    policyGap.expected .established ⟨.established, .established, .undetermined⟩ =
      .undetermined := by decide

/-! ## 第72条 具体活动是否体现本条目的 -/

@[legal_model] structure Activity where
  measures : FactStatus
  cultural : FactStatus
  sports : FactStatus
  recreational : FactStatus
  massActivity : FactStatus
  suitedToElders : FactStatus
  enrichingLife : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def purposeMatch : LegalModel (Activity → FactStatus) :=
  ⟨{ source := participationClause.reading.source
     methods := [.literal]
     conclusion := "一项活动体现国家和社会以适老的群众性文化、体育、娱乐活动丰富老年人精神文化生活的方向。"
     scopeNote := "按具体活动识别类型，允许兼具多种性质。不判断整体工作是否充分，也不要求每一项目由国家和社会联合主办。"
     externalFacts := ["是否落实国家和社会所采取的措施，实际开展的活动是否具有文化、体育、娱乐性质。",
       "是否具有群众性、适合老年人、以丰富老年人精神文化生活为目的。"] },
    fun a => (a.measures.and (a.cultural.or (a.sports.or a.recreational))).and
      (a.massActivity.and (a.suitedToElders.and a.enrichingLife))⟩

theorem purpose_match_iff (a : Activity) :
    purposeMatch.expected a = .established ↔
      (a.measures = .established ∧ (a.cultural = .established ∨
        a.sports = .established ∨ a.recreational = .established)) ∧
      (a.massActivity = .established ∧ a.suitedToElders = .established ∧
       a.enrichingLife = .established) := by
  simp only [purposeMatch, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem purpose_match_excluded (a : Activity) :
    purposeMatch.expected a = .negated ↔
      (a.measures = .negated ∨ (a.cultural = .negated ∧
        a.sports = .negated ∧ a.recreational = .negated)) ∨
      (a.massActivity = .negated ∨ a.suitedToElders = .negated ∨
       a.enrichingLife = .negated) := by
  simp only [purposeMatch, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem adaptation_matters :
    let event : Activity :=
      ⟨.established, .negated, .established, .negated, .established, .established, .established⟩
    purposeMatch.expected event = .established ∧
    purposeMatch.expected { event with suitedToElders := .negated } = .negated ∧
    purposeMatch.expected { event with suitedToElders := .undetermined } =
      .undetermined ∧
    purposeMatch.expected { event with enrichingLife := .negated } = .negated := by decide

theorem activity_does_not_settle_investment :
    purposeMatch.expected
      ⟨.established, .established, .negated, .negated, .established, .established, .established⟩ =
      .established ∧
    governmentGap.expected .established ⟨.established, .established, .negated⟩ =
      .established ∧
    governmentGap.expected .established ⟨.established, .established, .undetermined⟩ =
      .undetermined ∧
    governmentGap.expected .established ⟨.established, .established, .established⟩ =
      .negated := by decide

theorem education_and_activity_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_012", "2018-12-29", ArticleId.ordinary n, p⟩
    [continuingClause.reading, systemClause.reading, publicWorkClause.reading,
     participationClause.reading].map (·.source.provision) =
      [ref 71 "1", ref 71 "2", ref 71 "3", ref 72 "1"] := rfl

end CnLaw.Semantics.Social.ElderCare.EducationAndParticipation
