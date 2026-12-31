import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-! # 国家主席、副主席的选举、资格和任期
两职务均由全国人大选举。资格独立于选举事实。2018 年仅删除连续任职限制，任期对应关系沿用。 -/
namespace CnLaw.Semantics.Constitution.PresidentialElection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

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
        | ADP "由" => model electorRole : ArgumentStructure.ThetaRole := .agent
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector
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
        | NOUN .obj .all
          | NOUN "选举权" => use_term votingAndCandidacy.votingRightTerm as voter
          | CCONJ "和"
          | NOUN "被选举权" .conj => use_term votingAndCandidacy.candidacyRightTerm as candidate
        | PART "的" .mark, { explanation := "两项权利限定候选公民。" }
      | VERB .adjunction .acl
        | VERB "年满" =>
            model completed : NumericComparison true true := .ge =>
              { explanation := "四十五周岁包含本数。" }
        | NOUN .obj
          | NUM "四十五" .nummod => model minimumAge : Nat := 45 =>
              { explanation := "法定最低已满周岁。" }
          | NOUN "周岁" =>
              model completedYears : CnLaw.Quantitative.Unit := .completedYear =>
                { explanation := "以已满周年为计量单位，不采用365日或日历年标签。" }
        | PART "的" .mark, { explanation := "年龄限定候选公民。" }
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as citizenCountry =>
          { explanation := "中华人民共和国国籍。" }
      | NOUN "公民" => use_term protectListedOwnership.citizenTerm as citizen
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
          | DET "每届" .det => model eachTerm : CnLaw.LegalModel.ScopeQuantifier := .universal
          | NOUN "任期" => use_term termLength.tenureTerm as termDuration
        | VERB
          | ADP .adjunction .obl
            | ADP "同", { explanation := "引出比较对象。" }
            | NOUN .obl
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as referenceBody
              | DET "每届" .det => model eachCongressTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "逐届比较全国人大任期。" }
              | NOUN "任期" => use_term termLength.tenureTerm as congressTerm =>
                  { explanation := "对照第六十条任期。" }
          | ADJ "相同" => model equality : NumericComparison true true := .eq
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
            | NOUN "届" => model termCount : CnLaw.Quantitative.Unit := .count
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialElection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.NominalEligibility
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources
namespace CheckSelected79
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open PresidentialElection Tests.InstitutionEvidence
private def registry79 := (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
  GeneralPrinciple.article1, GeneralPrinciple.article2,
  PrivateProperty.article13, ElectoralRights.article34, CongressStatus.article57,CongressTerm.article60,article79]).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article79] article79).getD []
private def reference := CnLawNational.N.Constitution.S001.i_164.rules ++ CnLawNational.N.Constitution.S001.i_165.rules ++ CnLawNational.N.Constitution.S001.i_166.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) == reference.map (·.quote)
#guard reference.map (·.kind) == [.procedure, .permission, .other]

private def president79 : ObjectId := ⟨"cn.office.president"⟩
private def vice79 : ObjectId := ⟨"cn.office.vicePresident"⟩
private def npc79 : ObjectId := ⟨"cn-npc"⟩
private def prc79 : ObjectId := ⟨"cn-prc"⟩
private def people79 : List ObjectId := [president79,vice79]
private def other79 : ObjectId := ⟨"cn.office.premier"⟩

private def electionCheck79 (e : Edition) : Option Bool := do
  let db ← registry79
  let s ← (db.atEdition (article79.key `election) e).toOption
  let verb ← loc s `election.electAction
  let plan ← verb.agentivePassive.toOption
  let authority ← loc s `election.elector
  let country ← loc s `election.electCountry
  let actual ← plan.targets.mapM (fun c => c.objectId.toOption)
  guard (idAt verb == some ⟨"cn.action.elect"⟩ && plan.actor.id == authority.id &&
    idAt authority == some npc79 && plan.owner.id == country.id && idAt country == some prc79 &&
    actual == people79)
  let event : ObjectId := ⟨"fixture.election"⟩
  let person : ObjectId := ⟨"fixture.person"⟩
  let day : Nat := 20201201
  let wanted ← (plan.demand (day,event) npc79 person president79).toOption
  let facts := [(wanted,.established)]
  let ask := fun d ev actor who office => plan.assess (d,ev) actor who office facts
  let marker ← loc s `election.electorRole
  return wanted.role == .action npc79 ⟨"cn.action.elect"⟩ person president79 prc79 &&
    ask day event npc79 person president79 == .established &&
    ask day person npc79 event president79 == .undetermined &&
    ask day event ⟨"cn-npcsc"⟩ person president79 == .negated &&
    ask day event npc79 person vice79 == .undetermined &&
    ask 20201202 event npc79 person president79 == .undetermined &&
    plan.assess (day,event) npc79 person president79 [(wanted,.negated)] == .negated &&
    plan.assess (day,event) npc79 person president79 [(wanted,.established),(wanted,.negated)] == .undetermined &&
    (changedLabel marker
      (fun g => {g with dependency := some .obj})
      (fun edited => do let v ← loc edited `election.electAction; return v.agentivePassive.toOption.isSome)) == some true

#guard HistoricalCorpus.supportedEditions.all fun e => electionCheck79 e == some true

private def terms79 (e : Edition) : Option Bool := do
  let db ← registry79
  let s ← (db.atEdition (article79.key `term) e).toOption
  let op ← loc s `term.equality
  let frame ← op.parent?
  let comparisons ← frame.measureComparisons.toOption
  let country ← loc s `term.tenureCountry
  let scope : Option ObjectRef := some (.object prc79)
  let congress ← (db.atEdition (CongressTerm.article60.key `termLength) e).toOption
  let origin ← loc congress `termLength.tenure
  let lhs ← loc s `term.termDuration
  let rhs ← loc s `term.congressTerm
  let l ← (lhs.resolve `termLength.tenureTerm).toOption
  let r ← (rhs.resolve `termLength.tenureTerm).toOption
  guard (lhs.id != rhs.id && l.targetKey == r.targetKey && l.origin.id == r.origin.id &&
    l.origin.id == origin.id && comparisons.map (·.owner) == people79 &&
    frame.measureComparison.toOption.isNone &&
    idAt country == some prc79 &&
    comparisons.all (fun c => c.referenceOwner == npc79 && c.source == congress.record.site &&
      c.ownerScope == some ⟨country.id,.object prc79⟩ && c.referenceScope.isNone &&
      c.comparisonSite == s.record.site && c.comparisonOccurrence == frame.id &&
      c.origin == origin.id && c.magnitude == 5 && c.scale == .calendarYear && c.operation == .eq &&
      c.operation.test 5 5 && !c.operation.test 4 5 && !c.operation.test 6 5 &&
      c.evaluateFor c.owner scope npc79 none 5 .calendarYear == some true &&
      c.evaluateFor other79 scope npc79 none 5 .calendarYear == none &&
      c.evaluate c.owner 5 .calendarYear == none &&
      c.evaluateFor c.owner (some (.object other79)) npc79 none 5 .calendarYear == none &&
      c.evaluateFor c.owner scope other79 none 5 .calendarYear == none))
  if e == .amended2018 then return (loc s `term.exceed).isNone
  let exceed ← loc s `term.exceed
  let limit ← (← exceed.parent?).memberBound.toOption
  return limit.participants == people79 &&
    limit.members.all (fun member => member.owner == some ⟨country.id,.object prc79⟩) &&
    limit.limit.amount == 2 && limit.limit.scale == .count &&
    limit.kind == .prohibition && !limit.op.test 2 2 && limit.op.test 3 2 &&
    Tests.TenureEvidence.samples limit [other79]

#guard HistoricalCorpus.supportedEditions.all fun e => terms79 e == some true
#guard (rows.filter fun row => row.source.quotation.startsWith
  "中华人民共和国主席、副主席每届任期").all fun row =>
  let modern := row.source.provision.edition == "2018-03-11"
  (row.source.quotation.splitOn "连续任职不得超过两届").length == (if modern then 1 else 2)

private def states79 : List FactStatus := [.established,.negated,.undetermined]
private def candidate79 : ObjectId := ⟨"candidate"⟩
private def occasion79 : ObjectId := ⟨"election"⟩
private def basis79 : CnLaw.Quantitative.Basis := ⟨candidate79.key,"completed-anniversaries"⟩
private def voting79 : ObjectId := ⟨"cn.constitution.rightToVote"⟩
private def standing79 : ObjectId := ⟨"cn.constitution.rightToStandForElection"⟩
private def eligibilityCheck79 (e : Edition) : Option Bool := do
  let db ← registry79
  let s ← (db.atEdition (article79.key `eligibility) e).toOption
  let verb ← loc s `eligibility.electionAct
  let q ← (verb.qualifiedPermission occasion79 candidate79).toOption
  let citizen ← loc s `eligibility.citizen
  let country ← loc s `eligibility.citizenCountry
  let possess ← loc s `eligibility.possess
  let age ← loc s `eligibility.completed
  let vote ← loc s `eligibility.voter
  let candidacy ← loc s `eligibility.candidate
  let [.predicates .all [right1,right2],.quantity measure] := q.subjects.premises | none
  guard (q.subjects.head.id == citizen.id && idAt country == some prc79 &&
    q.subjects.membership.role == .membership candidate79 prc79 ⟨"cn.constitution.citizen"⟩ &&
    q.targets.map (·.target.identity) == people79 &&
    q.targets.all (fun target => target.owner.any (·.identity == prc79)) &&
    right1.role == .qualifiedCondition candidate79 ⟨possess.id,some ⟨"cn.constitution.rightPossession"⟩⟩
      ⟨vote.id,voting79⟩ [] &&
    right2.role == .qualifiedCondition candidate79 ⟨possess.id,some ⟨"cn.constitution.rightPossession"⟩⟩
      ⟨candidacy.id,standing79⟩ [] &&
    measure.key.occurrence == age.id && measure.operation == .ge &&
    measure.limit == 45 && measure.unit == .completedYear)
  let sample := fun years => (⟨years,.completedYear,basis79,occasion79.key⟩ : CnLaw.Quantitative.QuantitySample)
  guard (states79.all fun citizenship => states79.all fun electionRight => states79.all fun candidacyRight =>
    let facts := [(q.subjects.membership,citizenship),(right1,electionRight),(right2,candidacyRight)]
    let ask := fun office years =>
      q.assess office (some prc79) occasion79.key basis79 facts
        (years.map (fun n => [(measure.key,sample n)]) |>.getD [])
    let expected := FactStatus.all [citizenship,electionRight,candidacyRight]
    ask president79 (some 45) == expected &&
      ask vice79 (some 45) == expected &&
      ask vice79 (some 44) == .negated && ask other79 (some 45) == .negated &&
      ask president79 none == expected.and .undetermined &&
      q.assess president79 (some prc79) occasion79.key basis79 facts
        [(measure.key,{sample 45 with unit := .calendarYear})] == expected.and .undetermined &&
      q.assess president79 (some prc79) occasion79.key basis79 facts
        [(measure.key,{sample 45 with caseKey := "another-case"})] == expected.and .undetermined)
  let facts := [(q.subjects.membership,.established),(right1,.established),(right2,.established)]
  let ask := q.assess president79 (some prc79) occasion79.key basis79 facts
  let other ← (verb.qualifiedPermission occasion79 other79).toOption
  let [.predicates _ _,.quantity otherAge] := other.subjects.premises | none
  return ask [(measure.key,sample 45)] == .established &&
    ask [(otherAge.key,sample 45)] == .undetermined &&
    ask [({measure.key with instanceId := other79},sample 45)] == .undetermined &&
    ask [(measure.key,{sample 45 with basis := ⟨other79.key,"completed-anniversaries"⟩})] == .undetermined &&
    ask [(measure.key,sample 45),(measure.key,sample 44)] == .undetermined &&
    q.assess president79 none occasion79.key basis79 facts [(measure.key,sample 45)] == .negated

#guard HistoricalCorpus.supportedEditions.all fun e => eligibilityCheck79 e == some true
end CheckSelected79
CNLAW-END-TESTS -/