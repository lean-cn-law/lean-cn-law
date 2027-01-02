import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：选举权和被选举权

年满十八周岁限定主体；不分各项属性修饰两种权利的享有。
分号后的依法剥夺政治权利是例外，不是另一项授权。
-/
namespace CnLaw.Semantics.Constitution.ElectoralRights
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article34
  retained_from .enacted1982
  where
  | S votingAndCandidacy source 34 "1"
    | S as eligibilityScope
      | NOUN .nsubj condition
        | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
            { explanation := "公民身份所属国家复用第三十三条。" }
        | VERB .adjunction .acl condition ageReached
          | VERB "年满" =>
              model ageReached : NumericComparison true true := .ge =>
                { explanation := "年满是达到边界，不要求超过十八岁。" }
          | NOUN .obl
            | NUM "十八" .nummod =>
                model minimumAge : Nat := 18 =>
                  { explanation := "最低年龄为十八周岁；不把居住期限当作年龄条件。" }
            | NOUN "周岁" =>
                model fullYears : CnLaw.Quantitative.Unit := .completedYear =>
                  { explanation := "年龄按整周岁，不以居住期限或其他时间替代。" }
          | PART "的", { explanation := "年满十八周岁限定公民。", value := .term votingAndCandidacy.ageReached }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizen := defineCitizenship.citizenClass =>
                { explanation := "身份类别复用前文；国籍定义在第三十三条。" }
      | PUNCT "，"
      | VERB
        | VERB .adjunction .advcl
          | ADV "不" .advmod =>
              model nonDiscriminationModality : NKind := .prohibition =>
                { explanation := "否定以所列属性区分资格；对未列属性不作允许判断。" }
          | VERB "分" =>
              model discriminate : ObjectId := ⟨"cn.constitution.art34.separateByAttribute"⟩ =>
                { explanation := "本句显式否定这种分类操作，所列属性不进入资格条件。" }
          | NOUN .obj as criteria
            | NOUN "民族" =>
                model ethnicity : ObjectId := ⟨"cn.constitution.art34.ethnicity"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN "种族" .conj =>
                model race : ObjectId := ⟨"cn.constitution.art34.race"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN "性别" .conj =>
                model sex : ObjectId := ⟨"cn.constitution.art34.sex"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN "职业" .conj =>
                model occupation : ObjectId := ⟨"cn.constitution.art34.occupation"⟩ =>
                  { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN .conj
              | NOUN "家庭" .compound =>
                  model family : ObjectId := ⟨"cn.constitution.art34.family"⟩ =>
                    { explanation := "限定不得作为条件的是家庭出身。" }
              | NOUN "出身" =>
                  model familyOrigin : ObjectId := ⟨"cn.constitution.art34.familyOrigin"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN .conj export_term religiousBeliefTerm
              | NOUN "宗教" .compound =>
                  model religion : ObjectId := ⟨"cn.constitution.art34.religion"⟩ =>
                    { explanation := "限定此处列举信仰的类型，不用于判断选举资格。" }
              | NOUN "信仰" =>
                  model religiousBelief : ObjectId := ⟨"cn.constitution.religiousBelief"⟩ =>
                    { explanation := "宗教信仰是本条不应区分的属性，不是取得选举资格的条件。" }
            | PUNCT "、"
            | NOUN .conj
              | NOUN "教育" .compound =>
                  model education : ObjectId := ⟨"cn.constitution.art34.education"⟩ =>
                    { explanation := "教育程度不同不改变本条资格。" }
              | NOUN "程度" =>
                  model educationLevel : ObjectId := ⟨"cn.constitution.art34.educationLevel"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN .conj
              | NOUN "财产" .compound =>
                  model property : ObjectId := ⟨"cn.constitution.art34.property"⟩ =>
                    { explanation := "财产状况不同不改变本条资格。" }
              | NOUN "状况" =>
                  model propertyStatus : ObjectId := ⟨"cn.constitution.art34.propertyStatus"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。" }
            | PUNCT "、"
            | NOUN .conj
              | VERB "居住" .acl =>
                  model residence : ObjectId := ⟨"cn.constitution.art34.residence"⟩ =>
                    { explanation := "居住期限不是年龄，也不是本条排除的依据。" }
              | NOUN "期限" =>
                  model residenceLength : ObjectId := ⟨"cn.constitution.art34.residenceLength"⟩ =>
                    { explanation := "不得据此区别本条两个权利的资格。" }
        | PUNCT "，"
        | ADV "都" .advmod =>
            model allEligible : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "符合本条条件的公民同受两项权利规则约束，仍须核对法定例外。" }
        | VERB "有" => model entitlementAscription : NormativeAscription := .ascribes => { explanation := "有两项权利，不由本条确认已完成选举。" }
        | NOUN .obj
          | NOUN export_term votingRightTerm
            | VERB "选举" .acl =>
                model votes : ObjectId := ⟨"cn.constitution.art34.actOfVoting"⟩ =>
                  { explanation := "主动选举与被选举角色有别。" }
            | NOUN "权" =>
                model voteRight : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.rightToVote"⟩, kind := .right } =>
                  { explanation := "与被选举权是不同权利。" }
          | CCONJ "和",
            { explanation := "两项权利共用本条的资格和例外。" }
          | NOUN .conj export_term candidacyRightTerm
            | AUX "被" .aux => model candidacyTheme : ArgumentStructure.ThetaRole := .theme => { explanation := "标明被选举权所对应的是被选举角色，不能复用主动投票动作。" }
            | VERB "选举" .acl =>
                model standsForElection : ObjectId := ⟨"cn.constitution.art34.actOfBeingElected"⟩ =>
                  { explanation := "被选举权不等同于有选票或已经当选。" }
            | NOUN "权" =>
                model candidacyRight : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.rightToStandForElection"⟩, kind := .right } =>
                  { explanation := "与选举权共用身份、周岁和法定例外条件。" }
      , { description := "两个权利适用同一年龄、身份和法定例外。列举的九项属性不属于资格条件；剥夺政治权利证据不明，不当作不存在例外。" }
    | PUNCT "；"
    | S .exception as exclusion
      | CCONJ "但是", { explanation := "限定前面两项权利。" }
      | NOUN .nsubj
        | S .adjunction .acl .all as deprivationScope
          | ADP .adjunction .obl condition deprivationBasis
            | ADP "依照" => model deprivationLegalBasis : NormativeBasis := .sourceRequired => { explanation := "采用同一具体剥夺的法律依据证据，不凭存在一般法律认定例外。" }
            | NOUN "法律" .obl =>
                use_term constitutionalSupremacy.nationalLawTerm as deprivationBasis =>
                    { explanation := "核对具体剥夺具有法律依据，并非证明某条法律存在即可。" }
          | AUX "被" .aux => model deprivationPatient : ArgumentStructure.ThetaRole := .theme => { explanation := "被剥夺的是接受资格判断的这一个人，不是作出决定的主体或其他人。" }
          | VERB "剥夺" =>
              model deprivationAct : ObjectId := ⟨"cn.constitution.art34.actualDeprivation"⟩ =>
                { explanation := "应核实实际剥夺且仍适用，不能仅凭受到调查或处罚。" }
          | NOUN .obj condition politicalRights export_term politicalRightsTerm
            | NOUN "政治" .compound =>
                model political : ObjectId := ⟨"cn.constitution.art34.politicalScope"⟩ =>
                  { explanation := "限定被依法剥夺的须是政治权利。" }
            | NOUN "权利" =>
                model politicalRights : ObjectId := ⟨"cn.constitution.politicalRights"⟩ =>
                  { explanation := "例外的剥夺对象是政治权利，而非任何权利。" }
          | PART "的", { explanation := "剥夺政治权利的受事是例外所指的人。", value := .term votingAndCandidacy.person }
        | NOUN "人" =>
            model person : ObjectId := ⟨"cn.constitution.art34.personFacingDeprivation"⟩ =>
              { explanation := "例外针对被依法剥夺权利的这个人，不从别人的情况推及。" }
      | VERB "除外", { explanation := "依法剥夺政治权利同时排除两项权利。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ElectoralRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.NominalEligibility

open CnLaw.Semantics.Constitution.Tests.Sources
namespace StaticElectoral34
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Quantitative
open CnLaw.Semantics.Constitution GeneralPrinciple RuleOfLaw PrivateProperty CitizenshipAndRights ElectoralRights
private def inputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article5,article13,article33,article34]
private def id34 (n : String) : ObjectId := ⟨"cn.constitution.art34." ++ n⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def law : ObjectId := ⟨"cn.legal.nationalLaw"⟩
private def vote : ObjectId := ⟨"cn.constitution.rightToVote"⟩
private def candidacy : ObjectId := ⟨"cn.constitution.rightToStandForElection"⟩
private def politicalRights : ObjectId := ⟨"cn.constitution.politicalRights"⟩
private def adultVoter : ObjectId := ⟨"case.citizen"⟩
private def anotherVoter : ObjectId := ⟨"case.another-citizen"⟩
private def states := [FactStatus.established,.negated,.undetermined]
private def sentences := (Tests.Sources.HistoricalCorpus.checkedSites inputs article34).getD []
private def countryAt (sources : List (Article Edition Label Bindings)) (key : ProvisionId)
    (name : Lean.Name) (e : Edition) : Option ObjectId := do
  let db ← (HistoricalCorpus.registryFor sources).toOption
  let s ← (db.atEdition key e).toOption
  let h ← (query s name).toOption
  h.cursor.objectId.toOption
-- As in Article33, only the actual name's Preamble/Article1 origin chain
-- and the selected article are required for these exact identity reads.
private def country34 := countryAt [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article34]
  (article34.key `votingAndCandidacy) `votingAndCandidacy.country
private def country33 := countryAt [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article33]
  (article33.key `defineCitizenship) `defineCitizenship.citizenshipState
example : country34 .enacted1982 = country33 .enacted1982 := by decide +kernel
#guard HistoricalCorpus.supportedEditions.all fun e => country34 e == some state && country33 e == some state &&
  countryAt inputs (article34.key `votingAndCandidacy) `votingAndCandidacy.country e == country34 e &&
  countryAt inputs (article33.key `defineCitizenship) `defineCitizenship.citizenshipState e == country33 e
#guard (countryAt [article1,article34] (article34.key `votingAndCandidacy) `votingAndCandidacy.country .enacted1982).isNone
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def rightsFrom34 (sources : List (Article Edition Label Bindings)) (e : Edition) :
    Option (List (ObjectId × ObjectId × NKind)) := do
  let db ← (HistoricalCorpus.registryFor sources).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) e).toOption
  let root ← (query s `votingAndCandidacy.eligibilityScope).toOption
  let positions ← root.cursor.ascriptions
  positions.mapM fun position => do
    let (head,attachments) ← position.nominal.nominalStructure.toOption
    let [actual] := attachments.filter (fun c => c.node.row.grammar.dependency == some .acl) | none
    let [relative] ← actual.relativePredications.toOption | none
    let auxiliaries := (position.nominal.children).getD [] |>.filter (fun c => c.node.row.grammar.dependency == some .aux)
    let identity ← head.objectId.toOption
    guard (position.kind == .right && relative.subject.isNone && relative.object.isNone &&
      (if identity == vote then auxiliaries.isEmpty else auxiliaries.length == 1 &&
        auxiliaries.all (fun c => c.binding.bind (·.meaning) == some (.participantRole .theme))))
    return (← head.objectId.toOption,← relative.predicate.objectId.toOption,position.kind)
-- The two ascribed positions and their distinct conduct/role markers are
-- written directly in Article34. No country or statute lookup is used here.
private def rights34 := rightsFrom34 [article34]
example : rights34 .enacted1982 = some [(vote,id34 "actOfVoting",.right),(candidacy,id34 "actOfBeingElected",.right)] := by decide +kernel
#guard HistoricalCorpus.supportedEditions.all fun e => rights34 e == some [(vote,id34 "actOfVoting",.right),(candidacy,id34 "actOfBeingElected",.right)] &&
  rightsFrom34 inputs e == rights34 e
private def roleForRight (right : ObjectId) := (rights34 .amended2018).bind (fun rows => (rows.find? (·.1 == right)).map (fun row => (row.2.2,row.2.1)))
private def caseKey (time : Nat) := toString time
private structure VoterCase where
  instant : Nat
  person : ObjectId
  deriving DecidableEq
private structure LossKeys where
  basis : FactKey VoterCase
  act : FactKey VoterCase
  right : FactKey VoterCase
  patient : SourceObjectOccurrence
  facet : SourceObjectOccurrence
private def lossKeys34 (time : Nat) (person : ObjectId) : Option LossKeys := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .amended2018).toOption
  let root ← (query s `votingAndCandidacy).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let [basis] := inputs.filter (·.name == `votingAndCandidacy.deprivationBasis) | none
  let [act] := inputs.filter (·.name == `votingAndCandidacy.deprivationAct) | none
  let [right] := inputs.filter (·.name == `votingAndCandidacy.politicalRights) | none
  let clause ← (query s `votingAndCandidacy.deprivationScope).toOption
  let personSource ← (query s `votingAndCandidacy.person).toOption
  let patientMarker ← (query s `votingAndCandidacy.deprivationPatient).toOption
  let [predicate] ← clause.cursor.relativePredications.toOption | none
  let target ← predicate.object
  let (obj,qualifications) ← target.qualifiedConditionObject.toOption
  let [facet] := qualifications | none
  let (marker,lawBody) ← basis.owner.adposition .obl
  let lawHead ← lawBody.nominalHead.toOption
  let source ← lawHead.objectId.toOption
  let pred ← predicate.predicate.predicateOccurrence.toOption
  let patient ← personSource.cursor.objectOccurrence.toOption
  guard (predicate.subject.isNone && patientMarker.cursor.binding.bind (·.meaning) == some (.participantRole .theme) &&
    marker.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) && source == law &&
    basis.binding.id == lawHead.id && act.owner.id == pred.occurrence && act.binding.id == pred.occurrence && clause.cursor.children.any (fun cs => cs.any (·.id == pred.occurrence)) && right.binding.id == obj.occurrence &&
    obj.identity == politicalRights && facet.member.identity == id34 "politicalScope" && facet.governor == obj.occurrence &&
    patient.identity == id34 "personFacingDeprivation" && plan.inputs.contains basis.name && plan.inputs.contains act.name && plan.inputs.contains right.name)
  let op ← pred.identity
  let k : VoterCase := ⟨time,person⟩
  return ⟨⟨s.record.site,basis.owner.id,k,.applicability source none op person obj.identity⟩,
    ⟨s.record.site,act.owner.id,k,.qualifiedCondition person pred obj qualifications⟩,
    ⟨s.record.site,right.owner.id,k,.association person facet.member.identity obj.identity⟩,patient,facet.member⟩
private def assessed34 (right : ObjectId) (time : Nat) (person : ObjectId) (scope membership : FactStatus) (age : Option Nat)
    (lossFacts : Observations VoterCase) : FactStatus := (show Option FactStatus from do
  let rows ← rights34 .amended2018
  if !(rows.any (·.1 == right)) then return .negated
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .amended2018).toOption
  let root ← (query s `votingAndCandidacy).toOption
  let main ← (query s `votingAndCandidacy.eligibilityScope).toOption
  let holder ← main.cursor.role .nsubj
  let nominal ← (holder.nominalEligibility (⟨time,person⟩ : VoterCase) person).toOption
  let [.quantity demand] := nominal.premises | none
  let ageBasis : Basis := ⟨person.key,"completed-years"⟩
  let samples := age.toList.map fun n => (demand.key,QuantitySample.mk n .completedYear ageBasis (caseKey time))
  let loss ← lossKeys34 time person
  let (plan,locations) ← root.conditionInputs.toOption
  guard (locations.length == 5 && plan.inputs == locations.map (·.name))
  let ageStatus := demand.assess (caseKey time) ageBasis samples
  let memberStatus := nominal.membership.read [(nominal.membership,membership)]
  return scope.and (plan.evaluate (fun name =>
    if name == `votingAndCandidacy.citizen then memberStatus
    else if name == `votingAndCandidacy.ageReached then ageStatus
    else if name == `votingAndCandidacy.deprivationBasis then loss.basis.read lossFacts
    else if name == `votingAndCandidacy.deprivationAct then loss.act.read lossFacts
    else if name == `votingAndCandidacy.politicalRights then loss.right.read lossFacts
    else .undetermined))).getD .undetermined
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) e).toOption
  let main ← (query s `votingAndCandidacy.eligibilityScope).toOption
  let holder ← main.cursor.role .nsubj
  let n ← (holder.nominalEligibility (⟨2018,adultVoter⟩ : VoterCase) adultVoter).toOption
  let [.quantity demand] := n.premises | none
  let basis : Basis := ⟨adultVoter.key,"completed-years"⟩
  let wrongBasis : Basis := ⟨anotherVoter.key,"completed-years"⟩
  let correct : QuantitySample := ⟨18,.completedYear,basis,"2018"⟩
  return demand.limit == 18 && demand.unit == .completedYear && demand.operation == .ge &&
    demand.assess "2018" basis [(demand.key,correct)] == .established &&
    demand.assess "2018" basis [(demand.key,{correct with amount := 17})] == .negated &&
    demand.assess "2018" basis [(demand.key,{correct with unit := .calendarYear})] == .undetermined &&
    demand.assess "2018" wrongBasis [(demand.key,correct)] == .undetermined &&
    demand.assess "2018" basis [({demand.key with instanceId := ⟨2017,adultVoter⟩},correct)] == .undetermined).getD false
private def lossFacts34 (time : Nat) (person : ObjectId) (basis conduct right : FactStatus) : Observations VoterCase :=
  (lossKeys34 time person).map (fun k => [(k.basis,basis),(k.act,conduct),(k.right,right)]) |>.getD []
private def eligible (right : ObjectId) (scope membership : FactStatus) (age : Option Nat) (a b c : FactStatus) :=
  assessed34 right 2018 adultVoter scope membership age (lossFacts34 2018 adultVoter a b c)
#guard states.all fun scope => states.all fun citizenship => states.all fun loss =>
  [vote,candidacy].all fun right => eligible right scope citizenship (some 18) loss loss loss == (scope.and citizenship).and loss.not
#guard eligible vote .established .established (some 17) .negated .negated .negated == .negated
#guard eligible candidacy .established .established none .negated .negated .negated == .undetermined
#guard eligible vote .established .established (some 18) .established .established .established == .negated
#guard eligible candidacy .established .established (some 18) .undetermined .established .established == .undetermined
#guard eligible vote .established .established (some 18) .established .established .negated == .established
#guard eligible candidacy .established .established (some 18) .established .negated .established == .established
#guard eligible ⟨"other-right"⟩ .established .established (some 18) .negated .negated .negated == .negated
#guard [vote,candidacy].all fun r => eligible r .established .established (some 18) .negated .negated .negated == .established
private def eligibleWith (age : Nat) (certified : ObjectId) (loss : FactStatus) :=
  assessed34 vote 2018 adultVoter .established .established (some age) (lossFacts34 2018 certified loss loss loss)
#guard eligibleWith 17 adultVoter .negated == .negated
#guard eligibleWith 18 adultVoter .negated == .established
#guard eligibleWith 18 adultVoter .established == .negated
#guard eligibleWith 18 anotherVoter .established == .undetermined
#guard roleForRight candidacy == some (.right,id34 "actOfBeingElected")
#guard roleForRight vote == some (.right,id34 "actOfVoting")
#guard roleForRight (id34 "actOfVoting") == none
#guard roleForRight (id34 "actOfBeingElected") == none
private def candidacyRecord34 (time : Nat) (basis : ObjectId) (status : FactStatus) :=
  let data := ((lossKeys34 time adultVoter).map (fun k =>
    let actual := {k.basis with role := .applicability basis none (id34 "actualDeprivation") adultVoter politicalRights}
    [(actual,status),(k.act,status),(k.right,status)])).getD []
  assessed34 candidacy 2018 adultVoter .established .established (some 18) data
#guard candidacyRecord34 2018 law .established == .negated
#guard candidacyRecord34 2018 law .negated == .established
#guard candidacyRecord34 2017 law .established == .undetermined
#guard candidacyRecord34 2018 (id34 "actualDeprivation") .established == .undetermined
private def criteria34 : Option (List (ObjectId × Option ObjectId)) := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .amended2018).toOption
  let criteria ← (query s `votingAndCandidacy.criteria).toOption
  let members ← criteria.cursor.nominalSelections.toOption
  members.mapM fun m => do
    guard (!m.collective && m.shared.isEmpty)
    let qualifier ← match m.dependents with
      | [] => some none
      | [q] => some (some (← q.objectId.toOption))
      | _ => none
    return (← m.head.objectId.toOption,qualifier)
private def ignored := ((criteria34.map (·.map Prod.fst)).getD [])
private def criterionAllowed (right facet : ObjectId) :=
  if [vote,candidacy].contains right && ignored.contains facet then FactStatus.negated else .undetermined
#guard ignored.eraseDups.length == 9
#guard criteria34 == some [(id34 "ethnicity",none),(id34 "race",none),(id34 "sex",none),(id34 "occupation",none),
  (id34 "familyOrigin",some (id34 "family")),(⟨"cn.constitution.religiousBelief"⟩,some (id34 "religion")),
  (id34 "educationLevel",some (id34 "education")),(id34 "propertyStatus",some (id34 "property")),(id34 "residenceLength",some (id34 "residence"))]
#guard [vote,candidacy].all fun r => ignored.all fun key => criterionAllowed r key == .negated
#guard criterionAllowed vote ⟨"unlisted-criterion"⟩ == .undetermined
#guard criterionAllowed ⟨"different-right"⟩ (id34 "residenceLength") == .undetermined
#guard [vote,candidacy].all fun right => ignored.all fun facet =>
  let base := lossFacts34 2018 adultVoter .negated .negated .negated
  match lossKeys34 2018 adultVoter with
  | none => false
  | some keys => assessed34 right 2018 adultVoter .established .established (some 18)
      (({keys.right with role := .state adultVoter facet},.established) :: base) == .established &&
    assessed34 right 2018 adultVoter .established .established (some 18)
      (({keys.right with role := .state adultVoter facet},.undetermined) :: base) == .established
#guard criterionAllowed candidacy (id34 "ageReached") == .undetermined
#guard (criteria34.getD []).filterMap Prod.snd |>.all (fun x => criterionAllowed vote x == .undetermined && criterionAllowed candidacy x == .undetermined)
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .enacted1982).toOption
  let h ← (query s `votingAndCandidacy.citizen).toOption
  let [ref] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let origin ← (h.cursor.resolve ref).toOption
  let t ← (s.term `votingAndCandidacy.candidacyRightTerm).toOption
  return origin.origin.spelling == "公民" && h.node.row.exports.isEmpty && t.spelling == "被选举权").getD false
private def voteRecord (person right : ObjectId) (status : FactStatus) : Option FactStatus := do
  let role ← roleForRight right
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .amended2018).toOption
  let field := if right == vote then `votingAndCandidacy.votes else `votingAndCandidacy.standsForElection
  let h ← (query s field).toOption
  let recorded ← (query s `votingAndCandidacy.votes).toOption
  let request : FactKey VoterCase := ⟨s.record.site,h.id,⟨2018,person⟩,.relation person role.2 right⟩
  let actual : FactKey VoterCase := ⟨s.record.site,recorded.id,⟨2018,adultVoter⟩,.relation adultVoter (id34 "actOfVoting") vote⟩
  return request.read [(actual,status)]
#guard states.all fun status => voteRecord adultVoter vote status == some status && voteRecord adultVoter candidacy status == some .undetermined
#guard voteRecord anotherVoter vote .established == some .undetermined
#guard voteRecord adultVoter politicalRights .established == none
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .amended2018).toOption
  let h ← (query s `votingAndCandidacy.standsForElection).toOption
  let r ← roleForRight candidacy
  let key : FactKey VoterCase := ⟨s.record.site,h.id,⟨2018,adultVoter⟩,.relation adultVoter r.2 candidacy⟩
  return key.read [(key,.established)] == .established && key.read [({key with instanceId := ⟨2017,adultVoter⟩},.established)] == .undetermined).getD false
#guard [vote,candidacy].all fun right => states.all fun loss =>
  eligible right .established .established (some 18) loss loss loss == loss.not &&
  assessed34 right 2018 anotherVoter .established .undetermined (some 18) (lossFacts34 2018 adultVoter loss loss loss) == .undetermined
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) e).toOption
  let h ← (query s `votingAndCandidacy.country).toOption
  let [ref] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let origin ← (h.cursor.resolve ref).toOption
  return origin.origin.identity == some state && (h.cursor.referents (some `differentCountry)).toOption.isNone).getD false
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .enacted1982).toOption
  let other ← (db.atEdition (article34.key `votingAndCandidacy) .amended1988).toOption
  let h ← (query s `votingAndCandidacy.country).toOption
  let [ref] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == h.id then {row with names := row.names ++ row.names} else row
  return (h.cursor.resolveIn ref db (.unique other.edition other.ref)).toOption.isNone && (prepare changed).isNone).getD false
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article34.key `votingAndCandidacy) .enacted1982).toOption
  let h ← (query s `votingAndCandidacy.deprivationScope).toOption
  return h.cursor.spelling == "依照法律被剥夺政治权利的").getD false

#guard (Tests.Sources.HistoricalCorpus.checkedSites inputs article34 (fun _ index =>
  (Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    groups.contains ["中华人民共和国", "年满十八周岁的", "公民"] &&
  groups.contains ["民族", "、", "种族", "、", "性别", "、", "职业", "、", "家庭出身", "、",
    "宗教信仰", "、", "教育程度", "、", "财产状况", "、", "居住期限"] &&
  groups.contains ["不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限",
    "，", "都", "有", "选举权和被选举权"] &&
  groups.contains ["选举权", "和", "被选举权"] && groups.contains ["被", "选举", "权"] &&
  groups.contains ["依照法律", "被", "剥夺", "政治权利", "的"] &&
  groups.contains ["但是", "依照法律被剥夺政治权利的人", "除外"])).isSome
end StaticElectoral34
CNLAW-END-TESTS -/
