import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-! # 国家主席、副主席的选举、资格和任期
两职务均由全国人大选举。资格独立于选举事实。2018 年仅删除连续任职限制，任期对应关系沿用。 -/
namespace CnLaw.Semantics.Constitution.PresidentialElection
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.ElectoralRights
open CnLaw.Semantics.Constitution.CongressTerm (termLength)

formalized_article article79
  retained_from .enacted1982
  where
  | S election source 79 "1"
    | NOUN .nsubj
      | PROPN .adjunction .nmod
        , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as electCountry =>
            { explanation := "限定两职务所属国家。" }
      | NOUN
        | NOUN "主席" =>
            model electPresident : ObjectId := ⟨"cn.office.president"⟩ =>
              { explanation := "国家主席职务。" }
        | PUNCT "、"
        | NOUN "副主席" .conj =>
            model electVicePresident : ObjectId := ⟨"cn.office.vicePresident"⟩ =>
              { explanation := "国家副主席职务。" }
    | VERB as electionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出实际行为承担者。" }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector =>
            { explanation := "沿用第二条的全国人民代表大会。" }
      | VERB "选举" =>
          model electAction : ObjectId := ⟨"cn.action.elect"⟩ =>
            { explanation := "在职务层面确立选举机关。" }
    | PUNCT "。"

  | S eligibility source 79 "2"
    | NOUN .nsubj
      | VERB .adjunction .acl
        | VERB "有" =>
            model possess : ObjectId := ⟨"cn.constitution.rightPossession"⟩ =>
              { explanation := "须已享有两项权利。" }
        | NOUN .obj
          | NOUN "选举权" => use_term votingAndCandidacy.votingRightTerm as voter =>
              { explanation := "沿用第三十四条选举权。" }
          | CCONJ "和"
          | NOUN "被选举权" .conj => use_term votingAndCandidacy.candidacyRightTerm as candidate =>
              { explanation := "沿用第三十四条被选举权。" }
        | PART "的" .mark, { explanation := "两项权利限定候选公民。" }
      | VERB .adjunction .acl
        | VERB "年满" =>
            model completed : NumericComparison true true := .ge =>
              { explanation := "四十五周岁包含本数。" }
        | NOUN .obj
          | NUM "四十五" .nummod => model minimumAge : Nat := 45 =>
              { explanation := "法定最低已满周岁。" }
          | NOUN "周岁" =>
              model completedYears : CnLaw.Semantics.ComparisonConditions.Unit := .completedYear =>
                { explanation := "以已满周年为计量单位，不采用365日或日历年标签。" }
        | PART "的" .mark, { explanation := "年龄限定候选公民。" }
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as citizenCountry =>
          { explanation := "中华人民共和国国籍。" }
      | NOUN "公民" => use_term protectListedOwnership.citizenTerm as citizen =>
          { explanation := "复用第五条后的公民术语。" }
    | VERB as eligibilityFrame
      | AUX "可以" .aux => model permissionKind : NKind := .permission =>
          { explanation := "规定可被选的资格。" }
      | VERB "被选为" => model electionAct := election.electAction =>
          { explanation := "资格不等于已经当选。" }
      | NOUN .obj
        | PROPN .adjunction .nmod
          , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
          | PROPN "中华人民共和国" => use_term stateNature.prcTerm as eligibleCountry =>
              { explanation := "限定两职务所属国家。" }
        | NOUN
          | NOUN "主席" => model eligiblePresident := election.electPresident =>
              { explanation := "国家主席职务。" }
          | PUNCT "、"
          | NOUN "副主席" .conj => model eligibleVicePresident := election.electVicePresident =>
              { explanation := "国家副主席职务。" }
    | PUNCT "。"

  | S term source 79 "3"
      -- 每届任期与全国人大每届任期相同；旧版另有连续任职限制。；2018年起无本款列举的连续届数上限；不判断个案能否当选。
    | S as termFrames
      | S
        | NOUN .nsubj
          | NOUN .adjunction .nmod
            , { description := "两项职务分别拥有各自任期；后句连续任职回指这两个实际职务。", syntaxRef := some `tenureOffices }
            | PROPN .adjunction .nmod
              , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
              | PROPN "中华人民共和国" => use_term stateNature.prcTerm as tenureCountry =>
                  { explanation := "限定两职务所属国家。" }
            | NOUN
              | NOUN "主席" => model tenurePresident := election.electPresident =>
                  { explanation := "国家主席职务。" }
              | PUNCT "、"
              | NOUN "副主席" .conj => model tenureVicePresident := election.electVicePresident =>
                  { explanation := "国家副主席职务。" }
          | DET "每届" .det => model eachTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐届适用。" }
          | NOUN "任期" => use_term termLength.tenureTerm as termDuration =>
              { explanation := "复用第六十条任期术语。" }
        | VERB
          | ADP .adjunction .obl
            | ADP "同", { explanation := "引出比较对象。" }
            | NOUN .obl
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as referenceBody =>
                  { explanation := "沿用第二条的全国人民代表大会。" }
              | DET "每届" .det => model eachCongressTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "逐届比较全国人大任期。" }
              | NOUN "任期" => use_term termLength.tenureTerm as congressTerm =>
                  { explanation := "对照第六十条任期。" }
          | ADJ "相同" => model equality : NumericComparison true true := .eq =>
              { explanation := "规定任期相同。" }
      | PUNCT "，" through .amended2004
      | S .conj through .amended2004
        , { description := "连续任职的省略主语是前句实际任期所属两职务。", controlledSubjectFrom := some `tenureOffices }
        | VERB
          | VERB .adjunction .advcl
            | ADV "连续" .advmod =>
                model consecutive : ObjectId := ⟨"cn.constitution.art79.consecutive"⟩ =>
                  { explanation := "上限仅涉及连续任职。" }
            | VERB "任职" => model holding : ObjectId := ⟨"cn.constitution.art79.holding"⟩ =>
                { explanation := "针对连续任职的届数。" }
          | AUX "不得" .aux => model historicalKind : NKind := .prohibition =>
              { explanation := "旧版禁止超过上限。" }
          | VERB "超过" => model exceed : NumericComparison true true := .gt =>
              { explanation := "超过两届才触发旧版禁止。" }
          | NOUN .obj
            | NUM "两" .nummod => model limit : Nat := 2 => { explanation := "旧版明列两届上限。" }
            | NOUN "届" => model termCount : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                { explanation := "按连续任职届数计量。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialElection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialElection
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article79.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_164.rules ++ CnLawNational.N.Constitution.S001.i_165.rules ++ CnLawNational.N.Constitution.S001.i_166.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.procedure, .permission, .other]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def selected79? (edition : Edition) (paragraph : String) : Option NativeSentenceSource := do
  let [s] := (article79.nativeSourcesAt edition).filter (·.reading.source.provision.paragraph == paragraph) | none
  return s

#guard editions.all fun edition => (selected79? edition "1").any fun source =>
  (source.nativeFrameFor? ``election.electAction).any fun frame =>
    frame.predicate == some election.electAction &&
    (frame.memberBindingsAt? .obl).bind (List.mapM SourceBinding.reference?) == some [powerOrgans.npc] &&
    frame.membersAt? .nsubj == some [election.electPresident,election.electVicePresident] &&
    (frame.argumentAt? .nsubj).any fun argument =>
      argument.nominalStructure.all fun member =>
        (member.ownerAlong? [.nmod]).bind (·.value) == some election.electCountry

private def election79 (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (person event office : ObjectId) (body : ObjectRef) : FactStatus := Id.run do
  let some source := selected79? .amended2018 "1" | return .undetermined
  let some frame := source.nativeFrameFor? ``election.electAction | return .undetermined
  let .object actor := body | return .undetermined
  let some [authority] := frame.memberBindingsAt? .obl | return .undetermined
  let some offices := frame.membersAt? .nsubj | return .undetermined
  if authority.reference? != some (.object actor) || !offices.contains office then return .negated
  let case : PredicateEventCase CnLaw.TemporalValidity.Day := {
    evidence := facts
    sourceRoles := [⟨⟨"role.actor"⟩,[.argument .obl []],.identity⟩,
      ⟨⟨"role.position"⟩,[.argumentMember .nsubj (.object office) []],.identity⟩]
    observedRoles := [(⟨"role.event"⟩,event),(⟨"role.candidate"⟩,person)]
    predicate := some election.electAction }
  return ((election.electionFrame.queryAt .amended2018).bind (fun q => q.evaluate case)).map
    FactStatus.ofBool |>.getD .undetermined

#guard Id.run do
  let event : ObjectId := ⟨"fixture.election"⟩
  let person : ObjectId := ⟨"fixture.person"⟩
  let act : ObjectId := ⟨"cn.action.elect"⟩
  let president : ObjectId := ⟨"cn.office.president"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩,event),(⟨"role.actor"⟩,⟨"cn-npc"⟩),
    (⟨"role.candidate"⟩,person),(⟨"role.position"⟩,president)]
  let some source := selected79? .amended2018 "1" | return false
  let reading := source.reading
  let row := fun truth => (⟨fun role => roles.lookup role,
    ⟨event,[],[⟨event,act,truth,⟨fun day => day == 20201201⟩,.recorded reading.source⟩]⟩⟩ :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)
  let query := fun day records p e body office =>
    election79 ⟨day,[⟨act,[reading],[]⟩],records,fun _ _ => true⟩ p e office body
  let check := query 20201201 [row true]
  return check person event powerOrgans.npc president == .established &&
    check event person powerOrgans.npc president == .undetermined &&
    check person event standing.committee president == .negated &&
    check person event powerOrgans.npc election.electVicePresident == .undetermined &&
    query 20201202 [row true] person event powerOrgans.npc president == .undetermined &&
    query 20201201 [row false] person event powerOrgans.npc president == .negated &&
    query 20201201 [row true,row false] person event powerOrgans.npc president == .undetermined

private def compare79? (edition : Edition) (office : ObjectId) : Option SourceMeasureComparison := do
  let some source := selected79? edition "3" | none
  let frame ← source.nativeFrameFor? ``term.equality
  frame.measureComparisonFor? (some (.object office))

private def maximum79? (edition : Edition) : Option SourceNumericBoundary := do
  let some source := selected79? edition "3" | none
  let frame ← source.nativeFrameFor? ``term.exceed
  guard (frame.membersAt? .nsubj == some [election.electPresident,election.electVicePresident])
  let subject ← frame.argumentAt? .nsubj
  guard (subject.controlledFrom.any (fun origin => origin.role == .nmod))
  source.tree.numericBoundaryFor? frame .obj

#guard editions.all fun edition =>
  let offices := [election.electPresident,election.electVicePresident]
  let termMatches := offices.all fun office =>
    (compare79? edition office).any fun actual =>
      actual.first.owner.reference? == some (.object office) &&
      actual.second.owner.reference? == some powerOrgans.npc &&
      actual.first.quantity.value == some term.termDuration &&
      actual.second.quantity.value == some term.congressTerm &&
      actual.first.quantifier.value == .universal && actual.second.quantifier.value == .universal &&
      actual.operation.value.test 5 5 && !actual.operation.value.test 4 5 &&
      !actual.operation.value.test 6 5
  termMatches && (compare79? edition ⟨"cn.office.premier"⟩).isNone &&
  if edition == .amended2018 then (maximum79? edition).isNone
  else (maximum79? edition).any fun bound =>
    bound.measure.magnitude.value == 2 && bound.measure.unit.value == .count &&
    bound.modality.value == .prohibition && !bound.operation.value.test 2 2 &&
    bound.operation.value.test 3 2

#guard (rows.filter fun row => row.source.quotation.startsWith
  "中华人民共和国主席、副主席每届任期").all fun row =>
  let modern := row.source.provision.edition == "2018-03-11"
  (row.source.quotation.splitOn "连续任职不得超过两届").length == (if modern then 1 else 2)

private def person : ObjectId := ⟨"candidate"⟩
private def occasion : ObjectId := ⟨"election"⟩
private def ageBasis : CnLaw.Semantics.ComparisonConditions.Basis :=
  ⟨person.key,"completed-anniversaries"⟩

private def eligibility79 (edition : Edition) (office : ObjectId)
    (citizenship : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (right : ObjectId → ObjectId → ObjectId → FactStatus)
    (age : Option CnLaw.Semantics.ComparisonConditions.QuantitySample) : FactStatus := Id.run do
  let some source := selected79? edition "2" | return .undetermined
  let some frame := source.nativeFrameFor? ``eligibility.electionAct | return .undetermined
  let some offices := frame.membersAt? .obj | return .undetermined
  unless frame.modality? == some .permission do return .undetermined
  if !offices.contains office then return .negated
  let some argument := frame.argumentAt? .nsubj | return .undetermined
  let [actual] := argument.nominalStructure | return .undetermined
  let qualification : QualifiedNominalSelectionCase := {
    candidate := eligibility.citizen
    member := fun head candidate => FactStatus.ofBool (head.value == some candidate)
    modifier := fun head bound _ =>
      match head.value,bound.value with
      | some kind,some country => citizenship person occasion country kind
      | _,_ => .undetermined
    predicate := fun _ frame _ =>
      if frame.predicate == some eligibility.possess then
        match frame.membersAt? .obj with
        | some rights => FactStatus.all (rights.map (right person occasion))
        | none => .undetermined
      else
        match source.tree.numericGeometryFor? frame .obj, age with
        | some geometry,some sample =>
          (geometry.criterion ageBasis).assessFor occasion.key sample none
        | _,_ => .undetermined }
  return ((qualification.assess source.tree actual).toOption.map (·.status)).getD .undetermined

#guard editions.all fun edition => (selected79? edition "2").any fun source =>
  (source.nativeFrameFor? ``eligibility.electionAct).any fun frame =>
    frame.modality? == some .permission &&
    frame.membersAt? .obj == some [election.electPresident,election.electVicePresident] &&
    (frame.argumentAt? .nsubj).any fun arg =>
      match arg.nominalStructure with
      | [member] =>
        (member.ownerAlong? [.nmod]).bind (·.value) == some eligibility.citizenCountry &&
        let edges := member.attachments.filter (·.role == .acl)
        edges.length == 2 &&
        edges.any (fun edge => (member.headBinding.bind (fun head =>
          source.tree.nominalPredicateGroup? head edge.role edge.attachment)).any fun group =>
            group.predicates.any fun p => p.predicate == some eligibility.possess &&
              p.membersAt? .obj == some [eligibility.voter,eligibility.candidate]) &&
        edges.any (fun edge => (member.headBinding.bind (fun head =>
          source.tree.nominalPredicateGroup? head edge.role edge.attachment)).any fun group =>
            group.predicates.any fun p => (source.tree.numericGeometryFor? p .obj).any fun geometry =>
              geometry.measure.magnitude.value == 45 && geometry.measure.unit.value == .completedYear &&
              geometry.operation.value == .ge)
      | _ => false

#guard states.all fun citizenship => states.all fun vote => states.all fun candidacy =>
  let citizen := fun p t _ _ => if (p,t) == (person,occasion) then citizenship else .undetermined
  let rights := fun p t key =>
    if (p,t) != (person,occasion) then .undetermined
    else if key == ⟨"cn.constitution.rightToVote"⟩ then vote
    else if key == ⟨"cn.constitution.rightToStandForElection"⟩ then candidacy else .undetermined
  let query := fun office years => eligibility79 .amended2018 office citizen rights
    (years.map fun amount => ⟨amount,.completedYear,ageBasis,occasion.key⟩)
  query election.electPresident (some 45) == FactStatus.all [citizenship,vote,candidacy] &&
  query election.electVicePresident (some 45) == FactStatus.all [citizenship,vote,candidacy] &&
  query election.electVicePresident (some 44) == .negated &&
  query ⟨"cn.office.premier"⟩ (some 45) == .negated &&
  query election.electPresident none == FactStatus.all [citizenship,vote,candidacy,.undetermined] &&
  eligibility79 .amended2018 election.electPresident citizen rights
    (some ⟨45,.calendarYear,ageBasis,occasion.key⟩) == FactStatus.all [citizenship,vote,candidacy,.undetermined] &&
  eligibility79 .amended2018 election.electPresident citizen rights
    (some ⟨45,.completedYear,ageBasis,"another-case"⟩) == FactStatus.all [citizenship,vote,candidacy,.undetermined]

CNLAW-END-TESTS -/
