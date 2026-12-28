import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»

/-!
# 全国人大常委会组成与组成人员

排印的冒号和四行职务属于同一领句；各行不是独立规范。职务席位的文义
数量不证明实际任职人数。适当名额需要对应常委会的认定，不借用第五十九条
「各少数民族都」的量化。选举事实、罢免权限和实际罢免分别核验。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeComposition

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.CongressStatus (standing)

formalized_article article65
  retained_from .enacted1982
  where
  | S offices source 65 "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会由下列人员组成：委员长，副委员长若干人，秘书长，委员若干人。
    | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as committee =>
        { explanation := "第五十七条所指全国人大常务委员会。" }
    | VERB  -- AI 层级原文：动词短语｜由下列人员组成：委员长，副委员长若干人，秘书长，委员若干人
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由下列人员
        | ADP "由", { explanation := "引出组成来源。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜下列人员
          , { description := "冒号后的职务说明此处人员。", syntaxRef := some `committeePersonnel
              confirmedApposition := some { supplement := `committeeMembers, reading := .specifies } }
          | DET "下列" .det, { explanation := "指向冒号后的完整明列。" }
          | NOUN "人员" =>
              model persons := CnLaw.Objects.RelationClaims.Category.personRef =>
                { explanation := "人员是类别而非已任职的个人；冒号后给出具体职务。" }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"cn.constitution.art65.compose"⟩ =>
            { explanation := "统领冒号后的四类职务；不是四次独立任命。" }
      | PUNCT "："
      | NOUN .appos  -- AI 层级原文：名词短语｜委员长，副委员长若干人，秘书长，委员若干人
        , { description := "冒号后是前面人员的职务列举。", syntaxRef := some `committeeMembers }
        | NOUN "委员长" export_term chairTerm =>
            model chair : ObjectId := ⟨"cn.constitution.art65.chair"⟩ =>
              { explanation := "全国人大常委会委员长这一职务；单数席位不证明已有人任职。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜副委员长若干人
          | NOUN "副委员长" export_term viceChairTerm =>
              model viceChair : ObjectId := ⟨"cn.constitution.art65.viceChair"⟩ =>
                { explanation := "全国人大常委会副委员长这一职务。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model viceCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "本处未定名额，不是零席。" }
            | NOUN "人" =>
                model viceUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "以人员计副委员长席位。" }
        | PUNCT "，"
        | NOUN "秘书长" .conj export_term secretaryTerm =>
            model secretary : ObjectId := ⟨"cn.constitution.art65.secretaryGeneral"⟩ =>
              { explanation := "本机关的秘书长；不与其他机关的同名职务混用。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜委员若干人
          | NOUN "委员" export_term ordinaryMemberTerm =>
              model ordinaryMember : ObjectId := ⟨"cn.constitution.art65.ordinaryMember"⟩ =>
                { explanation := "此处明列的一类职务，不泛指常委会全部组成人员。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model ordinaryCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "本处未定名额，不是零席。" }
            | NOUN "人" =>
                model ordinaryUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "以人员计委员席位。" }
    | PUNCT "。"
  | S representation source 65 "2"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表。
    | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会组成人员中
      | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
          { explanation := "名额义务的机关。" }
      | NOUN "组成人员",
        { explanation := "适当性认定以该届常委会实际组成为范围。", value := .term representation.requirement }
      | ADP "中"
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜应当有适当名额的少数民族代表
      | AUX "应当" => model obligation : NKind := .duty => { explanation := "对本常委会组成的规范要求，不等于已履行。" }
      | VERB "有", { explanation := "所要求的是本机关实际组成中的名额。", value := .term representation.standard }
      | NOUN  -- AI 层级原文：名词短语｜适当名额的少数民族代表
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜适当名额的
          | ADJ "适当" =>
              model standard : ObjectId := ⟨"cn.representation.appropriateQuota"⟩ =>
                { explanation := "不填具体数值；须有对本届常委会名额的适当性认定。" }
          | NOUN "名额",
            { explanation := "应核定实际代表名额是否适当；本款未定数值。", value := .term representation.standard }
          | PART "的"
        | NOUN  -- AI 层级原文：名词短语｜少数民族代表
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm as minorities =>
                { explanation := "沿用第四条的群体概念，不引入第五十九条的逐民族量化。" }
          | NOUN "代表",
            { explanation := "认定的是常委会组成中的少数民族代表名额。", value := .term representation.requirement }
      , { formalization := fun node =>
          model requirement :
              (NKind × CnLaw.Objects.ObjectRef × ObjectId × ObjectId) :=
            (representation.obligation, representation.committee, representation.minorities, representation.standard) =>
          model compliantAt :=
            (fun (term : ObjectId)
                (assessed : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              assessed term requirement.2.1 requirement.2.2.1 requirement.2.2.2) => node }
    | PUNCT "。"
  | S personnel source 65 "3"
    -- AI 层级原文：句子｜全国人民代表大会选举并有权罢免全国人民代表大会常务委员会的组成人员。
    | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as congress =>
        { explanation := "全国人大行使选举与罢免权，不是常委会自行任免。" }
    | VERB  -- AI 层级原文：动词短语｜选举并有权罢免全国人民代表大会常务委员会的组成人员
      | VERB  -- AI 层级原文：动词短语｜选举并有权罢免
        | VERB "选举" =>
            model elect : ObjectId := ⟨"cn.constitution.art65.electCommitteeMember"⟩ =>
              { explanation := "选举本条对象；不是第五十九条的代表选举。" }
        | CCONJ "并",
          { explanation := "两项行为共享后面的同一人员对象；有权只引出罢免。" }
        | VERB .conj  -- AI 层级原文：动词短语｜有权罢免
          | AUX "有权" .aux => model authorityKind : NKind := .power => { explanation := "明文罢免权限，不证明已罢免。" }
          | VERB "罢免" =>
              model remove : ObjectId := ⟨"cn.constitution.art65.removeCommitteeMember"⟩ =>
                { explanation := "准确指向常委会组成人员，不能借用对其他职务的罢免权。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的组成人员
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会的
          | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
              { explanation := "共同宾语所属机关。" }
          | PART "的"
        | NOUN "组成人员" =>
            use_term CnLaw.Semantics.Constitution.ProposalRights.proposal.committeeMemberTerm as members =>
              { explanation := "选举和罢免共用本常委会组成人员这一对象。" }
    | PUNCT "。"
  -- 2018 年只在职务所属机关的并列结构内增补「监察机关、」。
  | S incompatibility source 65 "4"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。
      ({ conclusion := "常委会组成人员不得兼任本版列明机关的职务。",
         scopeNote := "同一人在同一精确时点核对常委会成员与实际任职，不换算为日期。未列类别不等于其他法律准许。",
         value := incompatibilityAssessment committee membership })
    | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的组成人员
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会的
        | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
            { explanation := "限定主体是具体成员，不是该机关。" }
        | PART "的"
      | NOUN "组成人员" =>
          model membership : ((ObjectId → Int → CnLaw.Objects.ObjectRef → FactStatus) → ObjectId → Int → FactStatus) :=
            (fun verified person instant => verified person instant incompatibility.committee) =>
            { explanation := "在查询时点核定同一人是否为本常委会组成人员。" }
    | VERB model incompatibilityAssessment :=  -- AI 层级原文：动词短语｜不得担任国家行政机关、审判机关和检察机关的职务
        (fun (committee : ObjectRef)
            (membership : (ObjectId → Int → ObjectRef → FactStatus) → ObjectId → Int → FactStatus) =>
            let conflictAt := fun (person : ObjectId) (instant : Int) (category : Option ObjectRef)
                (member : ObjectId → Int → CnLaw.Objects.ObjectRef → FactStatus)
                (holds : ObjectId → Int → ObjectId → Option ObjectRef → FactStatus) =>
              let listed := match category with
                | none => FactStatus.undetermined
                | some kind => FactStatus.ofBool (categories.contains kind)
              (membership member person instant).and ((officeHeld holds person instant category).and listed)
            if categories.eraseDups.length == categories.length then
              some (ban, committee, holding, categories, conflictAt)
            else none)
      | AUX "不得" => model ban : NKind := .prohibition => { explanation := "本条明示的兼任禁止，不推定处罚。" }
      | VERB "担任" =>
          model holding : ObjectId := ⟨"cn.constitution.art65.holdOffice"⟩ =>
            { explanation := "核对实际担任的职务。" }
      | NOUN  -- AI 层级原文：名词短语｜国家行政机关、审判机关和检察机关的职务
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国家行政机关、审判机关和检察机关的
          | NOUN as categories  -- AI 层级原文：名词短语｜国家行政机关、审判机关和检察机关
            | NOUN "国家行政机关" =>
                model administration := stateOrganAccountability.administration =>
                  { explanation := "职务所属机关类别，不是具体国家行政机关。" }
            | PUNCT "、"
            | NOUN "监察机关" .conj retained_from .amended2018 =>
                model supervision := stateOrganAccountability.supervisionCommission =>
                  { explanation := spelling ++ "自 2018 年加入本条明列范围。" }
            | PUNCT "、" retained_from .amended2018
            | NOUN "审判机关" .conj =>
                model courts := stateOrganAccountability.court =>
                  { explanation := "职务所属机关类别，不是某一个具名人民法院。" }
            | CCONJ "和",
              { explanation := "检察机关与前列各类同为职务所属机关。", value := .term incompatibility.holding }
            | NOUN "检察机关" .conj =>
                model procuratorates := stateOrganAccountability.procuratorate =>
                  { explanation := "职务所属机关类别，不是某一个具名人民检察院。" }
          | PART "的"
        | NOUN "职务" =>
            model officeHeld :
                ((ObjectId → Int → ObjectId → Option ObjectRef → FactStatus) →
                  ObjectId → Int → Option ObjectRef → FactStatus) :=
              (fun verified person instant category =>
                verified person instant incompatibility.holding category) =>
              { explanation := "核定同一人同一时点实际担任该类机关的职务。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Measures
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.StandingCommitteeComposition

private def editions65 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows65 := article65.reviewProjection.get.sentences
#guard rows65.length == 24
#guard (rows65.map (·.source.provision.edition)).eraseDups.length == 6
#guard rows65.all fun row =>
  let p := row.source.provision
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if p.paragraph == "1" then
    q.contains ["委员长","，","副委员长若干人","，","秘书长","，","委员若干人"] &&
    q.contains ["副委员长","若干人"] && q.contains ["委员","若干人"] && q.contains ["若干","人"]
  else if p.paragraph == "2" then
    q.contains ["适当名额的","少数民族代表"] && q.contains ["少数民族","代表"]
  else if p.paragraph == "3" then
    q.contains ["选举","并","有权罢免"] && q.contains ["有权","罢免"] &&
      q.contains ["选举并有权罢免","全国人民代表大会常务委员会的组成人员"]
  else
    let agencies := if p.edition == "2018-03-11" then
        ["国家行政机关","、","监察机关","、","审判机关","和","检察机关"]
      else ["国家行政机关","、","审判机关","和","检察机关"]
    q.contains agencies &&
      row.tree.subtrees.any (fun phrase =>
        match phrase.children with
        | [modifier, office] =>
          (match modifier.value with | .phrase _ .adjunction => true | _ => false) &&
            String.join (Tree.tokens modifier) == String.join agencies ++ "的" &&
            String.join (Tree.tokens office) == "职务"
        | _ => false)

-- 独立 Norm 保留八个排印位置。前五个共属第一款，之后各为一款。
open CnLawNational.N.Constitution.S001 in
private def originalPrinting65 : List Item :=
  [i_138, i_139, i_140, i_141, i_142, i_143, i_144, i_145]

private def agreesAtPrintedPositions65 (old : List Item) : Bool :=
  let positions := (List.range 8).map fun i => (toString (i+1), some i)
  let current := rows65.filterMap fun row =>
    if row.source.provision.edition == "2018-03-11" then
      some (row.source.provision.paragraph, row.source.quotation)
    else none
  match old.mapM (fun item => match item.rules with
    | [record] => some record.quote
    | _ => none) with
  | some [lead, chair, viceChair, secretary, member, representation, personnel, incompatibility] =>
    old.all (fun item => item.loc.valid && item.loc.sec.articleId == .ordinary 65) &&
    old.map (fun item => (item.loc.path, item.loc.idx)) == positions &&
    current == [("1", lead ++ chair ++ viceChair ++ secretary ++ member),
      ("2", representation), ("3", personnel), ("4", incompatibility)]
  | _ => false

#guard agreesAtPrintedPositions65 originalPrinting65
#guard !agreesAtPrintedPositions65 (originalPrinting65.drop 1)
#guard !agreesAtPrintedPositions65 originalPrinting65.reverse

private def selected65? (edition : Edition) (key : Lean.Name) : Option NativeSentenceSource := do
  let [source] := (article65.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? key).isSome) | none
  if source.hasSelectedProvision && source.tree.matchesReading source.reading then some source else none

private def officeGeometry65? (edition : Edition) : Option (List SourceNominalMember) := do
  let some source := selected65? edition ``offices.compose | none
  let frame ← source.nativeFrameFor? ``offices.compose
  guard (frame.predicate == some offices.compose && (frame.argumentAt? .obj).isNone)
  let [committee] ← frame.memberBindingsAt? .nsubj | none
  guard (committee.reference? == some (.object npcscOrgId))
  let argument ← frame.argumentAt? .obl
  let [personnel] := argument.nominalStructure | none
  let head ← personnel.headBinding
  guard (head.reference? == some offices.persons)
  let members := personnel.attachments.filterMap fun edge => do
    guard (edge.role == .appos && edge.governedSource == head.source && edge.appositionScope.isSome)
    let some (.bound binding) := edge.facet | none
    binding.value
  guard (members == [offices.chair,offices.viceChair,offices.secretary,offices.ordinaryMember])
  -- The named nominal list is read from its actual source occurrence rather
  -- than an independent stored list. The apposition above proves its relation.
  -- The appositive group is the only actual source child with the marked endpoint.
  let [(path,_,_)] := (sourceOccurrences source.tree).filter (fun (_,_,label) =>
    label.cat.note.any (fun note => note.syntaxRef == some `committeeMembers)) | none
  source.tree.locatedNominalMembers? path

private def exactUnstated65 (member : SourceNominalMember) : Bool :=
  member.exactMeasures? == some [] && member.indefiniteMeasures? == some []

private def indefinite65 (member : SourceNominalMember) : Bool :=
  (member.indefiniteMeasures?).any fun measures =>
    match measures with
    | [measure] => measure.amount.value == .unspecified && measure.unit.value == .count &&
        measure.amount.source != measure.unit.source && member.exactMeasures?.isNone
    | _ => false

#guard editions65.all fun edition => (officeGeometry65? edition).any fun members =>
  match members with
  | [chair,vice,secretary,ordinary] =>
    (members.map (fun m => m.headBinding.bind (·.value))) ==
      [some offices.chair,some offices.viceChair,some offices.secretary,some offices.ordinaryMember] &&
    exactUnstated65 chair && exactUnstated65 secretary && indefinite65 vice && indefinite65 ordinary
  | _ => false
-- No number is written for chair or secretary. The old implicit some 1
-- was an interpretation, not a stated quantity; neither an exact one nor
-- a zero may be fabricated by the source reader.
#guard representation.model.expected.requirement ==
  (.duty,.object npcscOrgId,⟨"cn.constitution.art4.ethnicMinorities"⟩,⟨"cn.representation.appropriateQuota"⟩)
private def personnelGeometry65? (edition : Edition) :
    Option (ObjectRef × ObjectId × NKind × ObjectId × ObjectRef) := do
  let some source := selected65? edition ``personnel.elect | none
  let election ← source.nativeFrameFor? ``personnel.elect
  let removal ← source.nativeFrameFor? ``personnel.remove
  guard (election.headSource != removal.headSource && election.modality?.isNone)
  let a ← election.argumentAt? .nsubj
  let b ← removal.argumentAt? .nsubj
  let x ← election.argumentAt? .obj
  let y ← removal.argumentAt? .obj
  guard (a == b && x == y)
  let [actor] := a.bindings | none
  let [member] := x.nominalStructure | none
  guard (member.headBinding.any (·.value == some personnel.members))
  let owner ← (member.ownerAlong? [.nmod]).bind SourceBinding.reference?
  return (← actor.reference?, ← election.predicate, ← removal.modality?, ← removal.predicate, owner)

#guard editions65.all fun edition => personnelGeometry65? edition == some
  (.object npcOrgId,⟨"cn.constitution.art65.electCommitteeMember"⟩,.power,
   ⟨"cn.constitution.art65.removeCommitteeMember"⟩,.object npcscOrgId)

private def acts65 (edition : Edition) (event person : ObjectId)
    (observed : ObjectId → ObjectId → ObjectRef → ObjectId → ObjectRef → FactStatus) :
    Option (NKind × FactStatus × FactStatus) := do
  let (actor,elect,mode,remove,target) ← personnelGeometry65? edition
  return (mode,observed event person actor elect target,observed event person actor remove target)

private def event65 : ObjectId := ⟨"event"⟩
private def another65 : ObjectId := ⟨"different event"⟩
private def holder65 : ObjectId := ⟨"member"⟩
private def states65 := [FactStatus.established,.negated,.undetermined]

#guard states65.all fun election => states65.all fun removal =>
  let observed := fun (e person : ObjectId) (actor : CnLaw.Objects.ObjectRef) (action : ObjectId) (target : CnLaw.Objects.ObjectRef) =>
    if e == event65 && person == holder65 && actor == .object npcOrgId && target == .object npcscOrgId then
      if action == ⟨"cn.constitution.art65.electCommitteeMember"⟩ then election
      else if action == ⟨"cn.constitution.art65.removeCommitteeMember"⟩ then removal else .undetermined
    else .undetermined
  editions65.all fun edition =>
    acts65 edition event65 holder65 observed == some (.power,election,removal) &&
    acts65 edition another65 holder65 observed == some (.power,.undetermined,.undetermined)

#guard states65.all fun assessment =>
  let assess := fun (e : ObjectId) (organ : CnLaw.Objects.ObjectRef) (group : ObjectId)
      (standard : ObjectId) =>
    if e == event65 && organ == .object npcscOrgId &&
      group == ⟨"cn.constitution.art4.ethnicMinorities"⟩ && standard == ⟨"cn.representation.appropriateQuota"⟩ then assessment
    else .undetermined
  representation.compliantAt event65 assess == assessment &&
    representation.compliantAt another65 assess == .undetermined

private def stateAdministrativeClass65 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨stateAdministrativeType.key⟩
private def supervisionClass65 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨supervisionType.key⟩
private def peopleCourtClass65 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨peopleCourtType.key⟩
private def peopleProcuratorateClass65 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨peopleProcuratorateType.key⟩

#guard editions65.all fun e =>
  (incompatibility.modelAt e).any fun model =>
    let (kind, organ, hold, categories, query) := model.expected
    let current := e == .amended2018
    let expected := if current then
        [stateAdministrativeClass65, supervisionClass65, peopleCourtClass65, peopleProcuratorateClass65]
      else [stateAdministrativeClass65, peopleCourtClass65, peopleProcuratorateClass65]
    kind == .prohibition && organ == .object npcscOrgId && hold == ⟨"cn.constitution.art65.holdOffice"⟩ &&
    categories == expected &&
    states65.all (fun member => states65.all fun hasOffice =>
      let memberAt := fun person (moment : Int) body =>
        if person == holder65 && moment == 0 && body == .object npcscOrgId then member else .undetermined
      let holdsAt := fun person (moment : Int) act category =>
        if person == holder65 && moment == 0 && act == ⟨"cn.constitution.art65.holdOffice"⟩ && (category == some supervisionClass65 || category.isNone)
        then hasOffice else .undetermined
      query holder65 0 (some supervisionClass65) memberAt holdsAt ==
         (if current then member.and hasOffice else .negated) &&
      query holder65 0 none memberAt holdsAt == member.and (hasOffice.and .undetermined) &&
      query holder65 1 (some supervisionClass65) memberAt holdsAt ==
        (if current then .undetermined else .negated))

#guard editions65.all fun edition => editions65.all fun supplied =>
  ((incompatibility.retainedSyntax supplied).join).any fun tree =>
    (incompatibility.retainedSource.evaluate edition tree).isSome ==
      ((edition == .amended2018) == (supplied == .amended2018))


-- 兼容接口在旧法和现行法上的两种独立事实取值保持一致。
private def translatedClass65 (kind : CommitteeLists.OfficeClass) : ObjectRef :=
  match kind with
  | .administration => stateAdministrativeClass65
  | .supervision => supervisionClass65
  | .adjudication => peopleCourtClass65
  | .prosecution => peopleProcuratorateClass65
private def classes65 : List (Option CommitteeLists.OfficeClass) :=
  [none,some .administration,some .supervision,some .adjudication,some .prosecution]
private def comparedEditions65 : List (Edition × CommitteeLists.Edition) :=
  [(.amended2004, CnLaw.Edition.select .amended2004), (.amended2018, CnLaw.Edition.select .amended2018)]
#guard comparedEditions65.all fun (edition, previous) =>
  (incompatibility.modelAt edition).any fun model =>
    let (_, _, _, _, query) := model.expected
    classes65.all fun office =>
      states65.all fun isMember =>
        states65.all fun holdsOffice =>
          query holder65 0 (office.map translatedClass65) (fun _ _ _ => isMember) (fun _ _ _ _ => holdsOffice) ==
              CommitteeLists.expressIncompatibility previous office isMember holdsOffice

-- The two open quantities refer to different offices.
#guard (officeGeometry65? .amended2018).any fun members =>
  match members with
  | [_,vice,_,ordinary] => indefinite65 vice && indefinite65 ordinary &&
    vice.headBinding.map (·.source) != ordinary.headBinding.map (·.source)
  | _ => false

private def words65 (tree : ClauseTree LegalModel.ReviewTypeBinding) : List String :=
  tree.grammar.filterMap fun row =>
    match row.1 with
    | .inl text => some text
    | .inr _ => none

-- Making the office head a child of the modifier changes only governance.
#guard editions65.all fun edition =>
  (incompatibility.retainedSyntax edition).join.any fun tree =>
    let moved := tree.fold fun label (children : List (ClauseTree LegalModel.ReviewTypeBinding)) =>
      match children with
      | [modifier, office] =>
        if words65 office == ["职务"] && (words65 modifier).getLast? == some "的" then
          RoseTree.node label [RoseTree.node modifier.value (modifier.children ++ [office])]
        else RoseTree.node label children
      | _ => RoseTree.node label children
    words65 moved == words65 tree && ClauseTree.grammar moved != ClauseTree.grammar tree &&
      (incompatibility.retainedSource.evaluate edition moved).isNone

CNLAW-END-TESTS -/
