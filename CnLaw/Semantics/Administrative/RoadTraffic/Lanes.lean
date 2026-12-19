import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Law Arts. 35–37 and 39–41, Regulations Art. 44. Rule triggers are local
to their source. In particular, borrowing permission does not displace
the separate protection of traffic already in the affected lanes. -/

namespace CnLaw.Semantics.RoadTrafficLanes

open RoadTrafficBorrowing (Fact)

@[legal_model, legal_non_action] inductive User where
  | motor | nonMotor | pedestrian
  deriving DecidableEq, Repr

/-- Keeping right concerns direction of travel, independently of the allocation of space. -/
@[legal_model] def keepRight : User → Fact
  | .motor | .nonMotor => .yes
  | .pedestrian => .no

@[legal_model, legal_non_action] inductive Space where
  | motorLane | nonMotorLane | sidewalk | middle | sides | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "道路分道状态未知时的三值认识边界"] Space.unresolved

/-- Partial or unconfirmed separation is unresolved in this two-branch model. -/
@[legal_model] def requiredSpace (separated : Fact) (user : User) : Space :=
  match separated, user with
  | .yes, .motor => .motorLane
  | .yes, .nonMotor => .nonMotorLane
  | .yes, .pedestrian => .sidewalk
  | .no, .motor => .middle
  | .no, _ => .sides
  | .unknown, _ => .unresolved

/-- A vehicle's eligibility for the particular dedicated lane at the time of travel. -/
@[legal_model] def dedicatedPermission (dedicated eligible : Fact) : Fact := dedicated.both eligible

@[legal_model] def dedicatedEntryBan (dedicated eligible : Fact) : Fact := dedicated.both eligible.negate

theorem dedicated_exclusion (eligible : Fact) :
    dedicatedEntryBan .yes eligible = (dedicatedPermission .yes eligible).negate := by
  cases eligible <;> decide

example : keepRight .motor = .yes ∧ keepRight .nonMotor = .yes ∧ keepRight .pedestrian = .no ∧
    requiredSpace .yes .motor = .motorLane ∧ requiredSpace .yes .nonMotor = .nonMotorLane ∧
    requiredSpace .yes .pedestrian = .sidewalk ∧ requiredSpace .no .motor = .middle ∧
    requiredSpace .no .nonMotor = .sides ∧ requiredSpace .no .pedestrian = .sides ∧
    requiredSpace .unknown .motor = .unresolved ∧ dedicatedEntryBan .no .no = .no ∧
    dedicatedEntryBan .yes .no = .yes ∧ dedicatedPermission .yes .yes = .yes ∧
    dedicatedEntryBan .yes .unknown = .unknown := by decide

@[legal_model, legal_non_action] inductive Measure where
  | directFlow | restrict | prohibit
  deriving DecidableEq, Repr

/-- The three listed measures share the road and traffic-flow basis for all three users.
The authority here and below is the public security traffic administration department. -/
@[legal_model] def mayManage (trafficAuthority basedOnRoadAndFlow : Fact) (_user : User) (_measure : Measure) :
    Fact := trafficAuthority.both basedOnRoadAndFlow

/-- For the department's proposed action, the decision directly affecting public
road use is an independent ground for advance publication. The first branch
includes mass events, extensive construction and comparable circumstances. -/
@[legal_model] def advancePublicNotice (eventOrWorksEtc restrictionNeeded directPublicTrafficDecision : Fact) :
    Fact := (eventOrWorksEtc.both restrictionNeeded).either directPublicTrafficDecision

/-- Serious impact is assessed separately from the mere presence of an event
such as natural disaster, severe weather or a major traffic accident. -/
@[legal_model] def mayControl (trafficAuthority seriousSafetyImpact otherMeasuresInadequate : Fact) : Fact :=
  trafficAuthority.both (seriousSafetyImpact.both otherMeasuresInadequate)

@[legal_model] def assignedOtherPassageRules (stateCouncil otherSpecificPassageRules : Fact) : Fact :=
  stateCouncil.both otherSpecificPassageRules

theorem control_power_iff (authority danger inadequate : Fact) :
    mayControl authority danger inadequate = .yes ↔
      authority = .yes ∧ danger = .yes ∧ inadequate = .yes := by
  cases authority <;> cases danger <;> cases inadequate <;> decide

theorem notice_iff (event necessary direct : Fact) :
    advancePublicNotice event necessary direct = .yes ↔
      (event = .yes ∧ necessary = .yes) ∨ direct = .yes := by
  cases event <;> cases necessary <;> cases direct <;> decide

example : mayManage .yes .yes .pedestrian .directFlow = .yes ∧
    mayManage .no .yes .motor .restrict = .no ∧
    mayManage .yes .unknown .nonMotor .prohibit = .unknown ∧
    advancePublicNotice .yes .no .no = .no ∧ advancePublicNotice .yes .yes .no = .yes ∧
    advancePublicNotice .no .no .yes = .yes ∧ advancePublicNotice .yes .unknown .no = .unknown ∧
    mayControl .yes .yes .yes = .yes ∧ mayControl .yes .yes .no = .no ∧
    mayControl .yes .yes .unknown = .unknown ∧ assignedOtherPassageRules .yes .yes = .yes ∧
    assignedOtherPassageRules .no .yes = .no := by decide

/-- Marked motor lanes in the same direction only. -/
@[legal_model] def multipleLanes : Option Nat → Fact
  | none => .unknown
  | some count => if 2 ≤ count then .yes else .no

@[legal_auxiliary "实施条例第44条多车道通行规则分派标签"] inductive LaneRule where
  | fastOnLeft | slowOnRight | followFastSpeed | useSlowLane | motorcycleRightmost
  | followPostedSpeed | mayBorrowFast | mustNotDisrupt
  deriving DecidableEq, Repr

@[legal_model] structure Driving where
  sameDirectionMotorLanes : Option Nat
  inFast : Fact
  belowRequiredFastSpeed : Fact
  motorcycle : Fact
  postedSpeed : Fact
  inSlow : Fact
  overtakingPreceding : Fact
  changingLane : Fact

/-- Art. 44(1) taken in its multi-lane context. Signed speed and the fast-lane
requirement are separately assessed. No speed number is supplied by this article. -/
@[legal_model] def applies (f : Driving) (rule : LaneRule) : Fact :=
  (multipleLanes f.sameDirectionMotorLanes).both <|
    match rule with
    | .fastOnLeft | .slowOnRight => .yes
    | .followFastSpeed => f.inFast
    | .useSlowLane => f.belowRequiredFastSpeed
    | .motorcycleRightmost => f.motorcycle
    | .followPostedSpeed => f.postedSpeed
    | .mayBorrowFast => f.inSlow.both f.overtakingPreceding
    | .mustNotDisrupt => f.changingLane

@[legal_model] def disruptsInViolation (f : Driving) (disruptsNormalMotorTravelInAffectedLanes : Fact) : Fact :=
  (applies f .mustNotDisrupt).both disruptsNormalMotorTravelInAffectedLanes

theorem lane_count_iff (n : Nat) : multipleLanes (some n) = .yes ↔ 2 ≤ n := by
  by_cases h : 2 ≤ n <;> simp [multipleLanes, h]

theorem borrowing_preserves_protection (f : Driving)
    (borrow : applies f .mayBorrowFast = .yes) (change : f.changingLane = .yes)
    (effect : Fact) : disruptsInViolation f effect = effect := by
  unfold applies at borrow
  unfold disruptsInViolation applies
  rw [change]
  cases h : multipleLanes f.sameDirectionMotorLanes <;>
    cases hs : f.inSlow <;> cases ho : f.overtakingPreceding <;>
    simp [h, hs, ho, Fact.both] at borrow <;> cases effect <;> rfl

@[legal_auxiliary "超车变道示例场景常量"] private def passing : Driving :=
  ⟨some 2, .no, .no, .no, .yes, .yes, .yes, .yes⟩

example : multipleLanes (some 1) = .no ∧ multipleLanes (some 2) = .yes ∧
    multipleLanes (some 3) = .yes ∧ multipleLanes none = .unknown ∧
    applies passing .fastOnLeft = .yes ∧ applies passing .slowOnRight = .yes ∧
    applies passing .followPostedSpeed = .yes ∧ applies passing .mayBorrowFast = .yes ∧
    disruptsInViolation passing .yes = .yes ∧ disruptsInViolation passing .no = .no ∧
    applies { passing with overtakingPreceding := .no } .mayBorrowFast = .no ∧
    applies { passing with changingLane := .no } .mustNotDisrupt = .no ∧
    applies { passing with sameDirectionMotorLanes := none } .mayBorrowFast = .unknown := by decide

example : let slow : Driving := ⟨some 2, .yes, .yes, .yes, .yes, .no, .no, .no⟩
    applies slow .followFastSpeed = .yes ∧ applies slow .useSlowLane = .yes ∧
    applies slow .motorcycleRightmost = .yes ∧ applies slow .mayBorrowFast = .no := by decide

@[legal_auxiliary "实施条例第44条条文定位辅助函数"] def LaneRule.citation (rule : LaneRule) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLawImpl.sec_44
    (match rule with | .mustNotDisrupt => [2] | _ => [1])

@[legal_auxiliary "验证车道规则条文定位路径可解析"] theorem lane_citations_resolve (rule : LaneRule) :
    rule.citation.isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_35 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_36 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_37 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_39 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_40 [1]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.RoadTrafficSafetyLaw.sec_41 [1]).isSome = true :=
  by cases rule <;> decide

@[legal_source] def sourceLaw35 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 35, "1"⟩
  quotation := "机动车、非机动车实行右侧通行。"

@[legal_source] def sourceLaw36 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 36, "1"⟩
  quotation := "根据道路条件和通行需要，道路划分为机动车道、非机动车道和人行道的，机动车、非机动车、行人实行分道通行。没有划分机动车道、非机动车道和人行道的，机动车在道路中间通行，非机动车和行人在道路两侧通行。"

@[legal_source] def sourceLaw37 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 37, "1"⟩
  quotation := "道路划设专用车道的，在专用车道内，只准许规定的车辆通行，其他车辆不得进入专用车道内行驶。"

@[legal_source] def sourceLaw39 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 39, "1"⟩
  quotation := "公安机关交通管理部门根据道路和交通流量的具体情况，可以对机动车、非机动车、行人采取疏导、限制通行、禁止通行等措施。遇有大型群众性活动、大范围施工等情况，需要采取限制交通的措施，或者作出与公众的道路交通活动直接有关的决定，应当提前向社会公告。"

@[legal_source] def sourceLaw40 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 40, "1"⟩
  quotation := "遇有自然灾害、恶劣气象条件或者重大交通事故等严重影响交通安全的情形，采取其他措施难以保证交通安全时，公安机关交通管理部门可以实行交通管制。"

@[legal_source] def sourceLaw41 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 41, "1"⟩
  quotation := "有关道路通行的其他具体规定，由国务院规定。"

@[legal_source] def sourceReg44 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 44, "1-2"⟩
  quotation := "在道路同方向划有2条以上机动车道的，左侧为快速车道，右侧为慢速车道。在快速车道行驶的机动车应当按照快速车道规定的速度行驶，未达到快速车道规定的行驶速度的，应当在慢速车道行驶。摩托车应当在最右侧车道行驶。有交通标志标明行驶速度的，按照标明的行驶速度行驶。慢速车道内的机动车超越前车时，可以借用快速车道行驶。在道路同方向划有2条以上机动车道的，变更车道的机动车不得影响相关车道内行驶的机动车的正常行驶。"

@[legal_model] def generalLanesModelBinding :
    LegalModel ((User → Fact) × (Fact → User → Space) × (Fact → Fact → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw36
     supporting :=
       [⟨sourceLaw35, .relatedProvision, "右侧通行基本方向规范"⟩,
        ⟨sourceLaw37, .relatedProvision, "专用车道排他通行规范"⟩]
     methods := [.literal]
     conclusion := "道交法第35至37条规定右侧通行、分道通行及专用车道排他通行规则。"
     scopeNote := "各条款按字面触发独立评估；未划设专用车道时不触发专用车道禁入。"
     externalFacts := ["主体类别、道路是否划分三类车道、是否划设专用车道及车辆准入资格。"] },
   (keepRight, requiredSpace, dedicatedPermission, dedicatedEntryBan)⟩

@[legal_model] def managementModelBinding :
    LegalModel ((Fact → Fact → User → Measure → Fact) × (Fact → Fact → Fact → Fact) ×
      (Fact → Fact → Fact → Fact) × (Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw39
     supporting :=
       [⟨sourceLaw40, .relatedProvision, "严重影响交通安全时的交通管制权"⟩,
        ⟨sourceLaw41, .relatedProvision, "道路通行其他具体规定的国务院授权"⟩]
     methods := [.literal]
     conclusion := "道交法第39至41条规定交通管理措施、提前公告、交通管制及国务院授权。"
     scopeNote := "严重影响交通安全与其他措施难以保证作为交通管制的独立前提。"
     externalFacts := ["实施机关、道路交通流量依据、限制措施与公告前提、严重影响程度及国务院规定。"] },
   (mayManage, advancePublicNotice, mayControl, assignedOtherPassageRules)⟩

@[legal_model] def reg44ModelBinding :
    LegalModel ((Option Nat → Fact) × (Driving → LaneRule → Fact) × (Driving → Fact → Fact)) :=
  ⟨{ source := sourceReg44
     methods := [.literal]
     conclusion := "实施条例第44条规定同方向2条以上机动车道时的快慢车道划分、借道超车与变更车道不得影响他车正常行驶义务。"
     scopeNote := "第44条本身不设定具体限速数值；借用快速车道超车不免除变道不得影响相关车道正常行驶的保护义务。"
     externalFacts := ["同方向机动车道数、所在车道、速度达标情况、车型、超车及变道影响事实。"] },
   (multipleLanes, applies, disruptsInViolation)⟩

@[legal_model] def userScope : LegalModel (List User) :=
  ⟨generalLanesModelBinding.reading, [.motor, .nonMotor, .pedestrian]⟩

@[legal_model] def userMapping : LegalModel.EnumerationMapping userScope :=
  { entries :=
      [("机动车", [.motor]),
       ("非机动车", [.nonMotor]),
       ("行人", [.pedestrian])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def spaceScope : LegalModel (List Space) :=
  ⟨generalLanesModelBinding.reading, [.motorLane, .nonMotorLane, .sidewalk, .middle, .sides]⟩

@[legal_model] def spaceMapping : LegalModel.EnumerationMapping spaceScope :=
  { entries :=
      [("机动车道", [.motorLane]),
       ("非机动车道", [.nonMotorLane]),
       ("人行道", [.sidewalk]),
       ("道路中间", [.middle]),
       ("道路两侧", [.sides])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def measureScope : LegalModel (List Measure) :=
  ⟨managementModelBinding.reading, [.directFlow, .restrict, .prohibit]⟩

@[legal_model] def measureMapping : LegalModel.EnumerationMapping measureScope :=
  { entries :=
      [("疏导", [.directFlow]),
       ("限制通行", [.restrict]),
       ("禁止通行", [.prohibit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.RoadTrafficLanes
