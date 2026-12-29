import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大常委会组成与组成人员

排印的冒号和四行职务属于同一领句；各行不是独立规范。职务席位的文义
数量不证明实际任职人数。适当名额需要对应常委会的认定，不借用第五十九条
「各少数民族都」的量化。选举事实、罢免权限和实际罢免分别核验。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeComposition
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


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
        { explanation := "适当性认定以该届常委会实际组成为范围。", value := .term representation.standard }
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
            { explanation := "认定的是常委会组成中的少数民族代表名额。", value := .term representation.standard }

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
      -- 常委会组成人员不得兼任本版列明机关的职务。；同一人在同一精确时点核对常委会成员与实际任职，不换算为日期。未列类别不等于其他法律准许。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的组成人员
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会的
        | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
            { explanation := "限定主体是具体成员，不是该机关。" }
        | PART "的"
      | NOUN "组成人员" => use_term CnLaw.Semantics.Constitution.ProposalRights.proposal.committeeMemberTerm as members =>
          { explanation := "在同一查询时点核定实际成员身份。" }
    | VERB  -- AI 层级原文：动词短语｜不得担任国家行政机关、审判机关和检察机关的职务
      | AUX "不得" .aux => model ban : NKind := .prohibition => { explanation := "本条明示的兼任禁止，不推定处罚。" }
      | VERB "担任" =>
          model holding : ObjectId := ⟨"cn.constitution.art65.holdOffice"⟩ =>
            { explanation := "核对实际担任的职务。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国家行政机关、审判机关和检察机关的职务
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
        | NOUN "职务", { explanation := "核定同一人同一时点实际担任所属机关的职务。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»

namespace CnLaw.Semantics.Constitution.Tests.CompositionContract065
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteeComposition
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def articles := [GeneralPrinciple.article1,GeneralPrinciple.article2,GeneralPrinciple.article3,EthnicRelations.article4,CongressStatus.article57,article65,ProposalRights.article72]
private def database := registryFor articles
private def rows65 := checkedSites articles article65 fun site index =>
  match childSpellings index with
  | none => false
  | some q =>
    let p := site.source.provision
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
        (List.range index.nodes.size).any fun i => (index.nodes[i]?).any fun node => match node.children with
          | [m,h] => (index.nodes[m]?).any (fun modifier => modifier.row.grammar.attachment == .adjunction) &&
              q[i]?.any (· == [String.join agencies ++ "的","职务"]) && h > m
          | _ => false

#guard rows65.any fun rows => rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6

open CnLawNational.N.Constitution.S001 in
private def originalPrinting65 : List Item :=
  [i_138,i_139,i_140,i_141,i_142,i_143,i_144,i_145]

private def agreesAtPrintedPositions65 (old : List CnLaw.Item) : Bool :=
  let positions := (List.range 8).map fun i => (toString (i+1),some i)
  match rows65 with
  | none => false
  | some rows =>
    let current := rows.filterMap fun row =>
      if row.source.provision.edition == "2018-03-11" then
        some (row.source.provision.paragraph,row.source.quotation) else none
    match old.mapM (fun item => match item.rules with | [record] => some record.quote | _ => none) with
    | some [lead,chair,viceChair,secretary,member,representation,personnel,incompatibility] =>
      old.all (fun item => item.loc.valid && item.loc.sec.articleId == .ordinary 65) &&
      old.map (fun item => (item.loc.path,item.loc.idx)) == positions &&
      current == [("1",lead ++ chair ++ viceChair ++ secretary ++ member),("2",representation),("3",personnel),("4",incompatibility)]
    | _ => false

#guard agreesAtPrintedPositions65 originalPrinting65
#guard !agreesAtPrintedPositions65 (originalPrinting65.drop 1)
#guard !agreesAtPrintedPositions65 originalPrinting65.reverse


private def congress65 : ObjectId := ⟨"cn-npc"⟩
private def committee65 : ObjectId := ⟨"cn-npcsc"⟩
private def checkComposition (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `offices) e | return false
  let .ok persons := query selected `offices.persons | return false
  let .ok a := persons.cursor.apposition | return false
  let .ok actor := query selected `offices.committee | return false
  let .ok compose := query selected `offices.compose | return false
  let .ok cid := actor.cursor.objectId | return false
  let some g := a.supplement.projectedGroup | return false
  let .ok heads := g.members.mapM Cursor.nominalHead | return false
  let .ok ids := heads.mapM Cursor.objectId | return false
  let .ok counts := g.members.mapM Cursor.indefiniteMeasure | return false
  let [none,some vc,none,some oc] := counts | return false
  let .ok personRef := persons.cursor.bound | return false
  let .ok chair := query selected `offices.chair | return false
  let .error _ := chair.cursor.apposition | return false
  return a.reading == .specifies && a.head.id == persons.id &&
    a.governor.node.children.contains compose.id && cid == committee65 &&
    compose.cursor.identity == some ⟨"cn.constitution.art65.compose"⟩ &&
    personRef.referent == some CnLaw.Objects.RelationClaims.Category.personRef &&
    ids == [⟨"cn.constitution.art65.chair"⟩,⟨"cn.constitution.art65.viceChair"⟩,
      ⟨"cn.constitution.art65.secretaryGeneral"⟩,⟨"cn.constitution.art65.ordinaryMember"⟩] &&
    vc.cardinality == .unspecified && vc.measure == .count && oc.cardinality == .unspecified && oc.measure == .count &&
    vc.number.id != oc.number.id && vc.unit.id != oc.unit.id && vc.number.id != vc.unit.id && oc.number.id != oc.unit.id

private def checkPersonnel (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `personnel) e | return false
  let .ok el := query selected `personnel.elect | return false
  let .ok rm := query selected `personnel.remove | return false
  let .ok p := el.cursor.predication | return false
  let .ok q := rm.cursor.predication | return false
  let .ok actor := p.subject.objectId | return false
  let .ok owner := p.object.nominalOwner | return false
  let .ok member := p.object.nominalHead | return false
  let .ok target := member.resolve `CnLaw.Semantics.Constitution.ProposalRights.proposal.committeeMemberTerm | return false
  return p.predicate.id != q.predicate.id && p.subject.id == q.subject.id && p.object.id == q.object.id &&
    p.modality.isNone && q.modality == some .power && actor == congress65 && owner == some committee65 &&
    target.targetKey == ProposalRights.article72.key `proposal &&
    el.cursor.identity == some ⟨"cn.constitution.art65.electCommitteeMember"⟩ &&
    rm.cursor.identity == some ⟨"cn.constitution.art65.removeCommitteeMember"⟩

private def checkRepresentation (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `representation) e | return false
  let .ok m := query selected `representation.minorities | return false
  let .ok c := query selected `representation.committee | return false
  let .ok o := query selected `representation.obligation | return false
  let .ok st := query selected `representation.standard | return false
  let .ok cid := c.cursor.objectId | return false
  let .ok minority := m.cursor.resolve `protectionAndRelations.minorityTerm | return false
  return cid == committee65 && o.cursor.modality == some .duty &&
    st.cursor.identity == some ⟨"cn.representation.appropriateQuota"⟩ &&
    minority.origin.identity == some ⟨"cn.constitution.art4.ethnicMinorities"⟩ &&
    minority.targetKey == EthnicRelations.article4.key `protectionAndRelations &&
    o.id < st.id && st.id < m.id

private def cls65 (category : String) : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨category⟩
private def categories65 (e : Edition) : List ObjectRef :=
  [cls65 "prc.state_administrative_organ"] ++
    (if e == .amended2018 then [cls65 "prc.supervision_organ"] else []) ++
    [cls65 "prc.people_court",cls65 "prc.people_procuratorate"]

private def checkProhibition (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `incompatibility) e | return false
  let .ok v := query selected `incompatibility.holding | return false
  let .ok p := v.cursor.predication | return false
  let .ok categories := query selected `incompatibility.categories | return false
  let some group := categories.cursor.projectedGroup | return false
  let some parts := p.object.children | return false
  let [qualifier,head] := parts | return false
  let .ok actor := query selected `incompatibility.committee | return false
  let .ok cid := actor.cursor.objectId | return false
  let .ok member := p.subject.nominalHead | return false
  let .ok origin := member.resolve `CnLaw.Semantics.Constitution.ProposalRights.proposal.committeeMemberTerm | return false
  let some refs := group.members.mapM (fun c => c.binding.bind (·.referent)) | return false
  return p.modality == some .prohibition && cid == committee65 &&
    v.cursor.identity == some ⟨"cn.constitution.art65.holdOffice"⟩ && refs == categories65 e &&
    qualifier.node.row.grammar.attachment == .adjunction && qualifier.node.start ≤ categories.id && categories.id ≤ qualifier.id &&
    head.node.children.isEmpty && head.id > qualifier.id &&
    p.subject.node.start ≤ actor.id && actor.id ≤ p.subject.id && origin.targetKey == ProposalRights.article72.key `proposal

#guard supportedEditions.all checkComposition
#guard supportedEditions.all checkPersonnel
#guard supportedEditions.all checkRepresentation
#guard supportedEditions.all checkProhibition


private def checkVersions (requested supplied : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some rr := articlePreparedWindows.referenceFor? requested | return false
  let some sr := articlePreparedWindows.referenceFor? supplied | return false
  let id := article65.key `incompatibility
  let .ok a := select db id (.unique requested rr) | return false
  let .ok b := select db id (.unique supplied sr) | return false
  return (validate a a.record.site b.record.tree.rows ==
      ((requested == .amended2018) == (supplied == .amended2018))) &&
    (select db id (.unique requested sr)).toOption.isSome == (requested == supplied)
#guard supportedEditions.all fun a => supportedEditions.all (checkVersions a)

private def checkMutations (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article65.key `incompatibility) e | return false
  let .ok h := query s `incompatibility.holding | return false
  let .ok p := h.cursor.predication | return false
  let some [qualifier,office] := p.object.children | return false
  let .branch arity := qualifier.node.row.shape | return false
  let .branch top := p.object.node.row.shape | return false
  let rows := s.record.tree.rows
  let moved := rows.zipIdx.flatMap fun (row,i) =>
    if i == qualifier.id then []
    else if i == office.id then [row,{qualifier.node.row with shape := .branch (arity+1)}]
    else if i == p.object.id then [{row with shape := .branch (top-1)}]
    else [row]
  let invalid := fun candidate => candidate != rows &&
    (prepare candidate).any (fun tree => tree.text == s.record.tree.index.text) &&
    !validate s s.record.site candidate
  return validate s s.record.site rows && invalid moved
#guard supportedEditions.all checkMutations


private def event65 : ObjectId := ⟨"event"⟩
private def another65 : ObjectId := ⟨"different event"⟩
private def holder65 : ObjectId := ⟨"member"⟩
private def anotherHolder65 : ObjectId := ⟨"other member"⟩
private def memberRole65 : ObjectId := ⟨"cn.constitution.art72.committeeMember"⟩
private def elect65 : ObjectId := ⟨"cn.constitution.art65.electCommitteeMember"⟩
private def remove65 : ObjectId := ⟨"cn.constitution.art65.removeCommitteeMember"⟩
private def hold65 : ObjectId := ⟨"cn.constitution.art65.holdOffice"⟩
private def minorities65 : ObjectId := ⟨"cn.constitution.art4.ethnicMinorities"⟩
private def standard65 : ObjectId := ⟨"cn.representation.appropriateQuota"⟩
private def states65 := [FactStatus.established,.negated,.undetermined]

private def checkActionFacts (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `personnel) e | return false
  let .ok el := query selected `personnel.elect | return false
  let .ok rm := query selected `personnel.remove | return false
  let .ok p := el.cursor.predication | return false
  let .ok q := rm.cursor.predication | return false
  let .ok ek := p.demand event65 holder65 | return false
  let .ok rk := q.demand event65 holder65 | return false
  let .ok otherEvent := p.demand another65 holder65 | return false
  let .ok otherPerson := p.demand event65 anotherHolder65 | return false
  let expected := fun verb => FactRole.action congress65 verb holder65 memberRole65 committee65
  let standard := decide (ek.role = expected elect65) && decide (rk.role = expected remove65) &&
    decide (ek.site = selected.record.site) && decide (rk.site = selected.record.site) &&
    ek.occurrence == p.predicate.id && rk.occurrence == q.predicate.id &&
    ek.occurrence != rk.occurrence && q.modality == some .power && p.modality.isNone
  let wrong := [otherEvent,otherPerson,
    {ek with role := .action committee65 elect65 holder65 memberRole65 committee65},
    {ek with role := .action congress65 remove65 holder65 memberRole65 committee65},
    {ek with role := .action congress65 elect65 holder65 memberRole65 congress65},
    {ek with role := .action congress65 elect65 holder65 ⟨"other role"⟩ committee65},
    {ek with occurrence := rk.occurrence}]
  return standard && states65.all (fun election => states65.all fun removal =>
      let facts : Observations ObjectId := [(ek,election),(rk,removal)]
      ek.read facts == election && rk.read facts == removal &&
      otherEvent.read facts == .undetermined && otherPerson.read facts == .undetermined) &&
    wrong.all (fun key => ek.read [(key,.established)] == .undetermined) &&
    ek.read [(ek,.established),(ek,.negated)] == .undetermined

private def checkAssessmentFacts (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `representation) e | return false
  let .ok m := query selected `representation.minorities | return false
  let .ok c := query selected `representation.committee | return false
  let .ok o := query selected `representation.obligation | return false
  let .ok st := query selected `representation.standard | return false
  let .ok key := o.cursor.assessment c.cursor m.cursor st.cursor event65 | return false
  let .ok another := o.cursor.assessment c.cursor m.cursor st.cursor another65 | return false
  let .error _ := o.cursor.assessment c.cursor st.cursor m.cursor event65 | return false
  return decide (key.role = .assessment committee65 minorities65 standard65) &&
    decide (key.site = selected.record.site) && key.occurrence == o.id &&
    states65.all (fun state => key.read [(key,state)] == state && another.read [(key,state)] == .undetermined) &&
    key.read [({key with role := .assessment congress65 minorities65 standard65},.established)] == .undetermined &&
    key.read [({key with role := .assessment committee65 ⟨"other group"⟩ standard65},.established)] == .undetermined &&
    key.read [({key with role := .assessment committee65 minorities65 ⟨"other standard"⟩},.established)] == .undetermined &&
    key.read [(key,.established),(key,.negated)] == .undetermined

private def checkQualifications (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok selected := db.atEdition (article65.key `incompatibility) e | return false
  let .ok v := query selected `incompatibility.holding | return false
  let .ok p := v.cursor.predication | return false
  let .ok rule := p.qualification | return false
  if rule.owner != committee65 || rule.role != memberRole65 || rule.verb != hold65 ||
      rule.classes != categories65 e then return false
  let member := rule.membership (0 : Int) holder65
  let named := [none,some (cls65 "prc.state_administrative_organ"),some (cls65 "prc.supervision_organ"),
    some (cls65 "prc.people_court"),some (cls65 "prc.people_procuratorate")]
  let exact := named.all fun category =>
    let held := rule.holding (0 : Int) holder65 category
    let scope := match category with | none => FactStatus.undetermined | some c => FactStatus.ofBool ((categories65 e).contains c)
    states65.all fun m => states65.all fun h =>
      let facts : Observations Int := [(member,m),(held,h)]
      rule.evaluate 0 holder65 category facts == m.and (h.and scope) &&
      rule.evaluate 1 holder65 category facts == FactStatus.undetermined.and (FactStatus.undetermined.and scope) &&
      rule.evaluate 0 anotherHolder65 category facts == FactStatus.undetermined.and (FactStatus.undetermined.and scope)
  let c := some (cls65 "prc.state_administrative_organ")
  let held := rule.holding (0 : Int) holder65 c
  return exact && member.occurrence == p.subject.id && held.occurrence == p.predicate.id &&
    decide (member.role = .membership holder65 committee65 memberRole65) &&
    decide (held.role = .holding holder65 hold65 c) &&
    rule.evaluate 0 holder65 c [(member,.established),({held with instanceId := 1},.established)] == .undetermined &&
    rule.evaluate 0 holder65 c [(member,.established),({held with role := .holding anotherHolder65 hold65 c},.established)] == .undetermined &&
    rule.evaluate 0 holder65 c [(member,.established),(held,.established),(held,.negated)] == .undetermined &&
    rule.evaluate 0 holder65 c [(member,.established),(held,.established)] == .established

#guard supportedEditions.all checkActionFacts
#guard supportedEditions.all checkAssessmentFacts
#guard supportedEditions.all checkQualifications

end CnLaw.Semantics.Constitution.Tests.CompositionContract065
CNLAW-END-TESTS -/
