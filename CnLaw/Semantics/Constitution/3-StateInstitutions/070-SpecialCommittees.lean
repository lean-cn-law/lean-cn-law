import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大的专门委员会

宪法修正案第四十四条第二款自 2018 年更改法律委员会名称。其他名列机关与两款
领导、议案规则沿用。具体职责的另行规定不进入本条模型。
-/

namespace CnLaw.Semantics.Constitution.SpecialCommittees
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article70
  retained_from .enacted1982
  where
  | S establishment source 70 "1"
    -- AI 层级原文：句子｜全国人民代表大会设立民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。
      -- 按当版设立所列专门委员会；其他委员会须有设立需要。；按版本选择名单。具体组织及需要均由事实核验。
    | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as issuer =>
        { explanation := "沿用第二条的全国人民代表大会。" }
    | VERB model mode : NKind := .power
      -- AI 层级原文：动词短语｜设立民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会
      | VERB "设立" =>
          model establish : ObjectId := ⟨"cn.constitution.art70.establish"⟩ =>
            { explanation := "授权全国人民代表大会设立。" }
      | NOUN
        -- AI 层级原文：名词短语｜民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会
        | NOUN as named
          -- AI 层级原文：名词短语｜民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会
          | PROPN "民族委员会" =>
              model ethnic : ObjectId := ⟨"cn-npc-ethnic-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。" }
          | PUNCT "、"
          | PROPN "法律委员会" .conj through .amended2004 =>
              model historicLaw : ObjectId := ⟨"cn-npc-constitution-law-committee"⟩ =>
                { explanation := "2018年更名之前的委员会名称。" }
          | PROPN "宪法和法律委员会" .conj retained_from .amended2018 =>
              model currentLaw : ObjectId := ⟨"cn-npc-constitution-law-committee"⟩ =>
                { explanation := "修正案改名，具体职责另由法律与相关决定规定。" }
          | PUNCT "、"
          | PROPN "财政经济委员会" .conj =>
              model finance : ObjectId := ⟨"cn-npc-finance-economy-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。" }
          | PUNCT "、"
          | PROPN "教育科学文化卫生委员会" .conj =>
              model education : ObjectId := ⟨"cn-npc-education-science-culture-health-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。" }
          | PUNCT "、"
          | PROPN "外事委员会" .conj =>
              model foreignAffairs : ObjectId := ⟨"cn-npc-foreign-affairs-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。" }
          | PUNCT "、"
          | PROPN "华侨委员会" .conj =>
              model overseasChinese : ObjectId := ⟨"cn-npc-overseas-chinese-committee"⟩ =>
                { explanation := "本项在所属版本由全国人大设立。" }
        | CCONJ "和", { explanation := "将依需要设立的委员会包括在设立范围内。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜其他需要设立的专门委员会
          | DET "其他" =>
              model otherExtent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                { explanation := "明列委员会以外的开放范围。" }
          | S .acl  -- AI 层级原文：从句｜需要设立的
            | VERB as qualification  -- AI 层级原文：动词短语｜需要设立
              | VERB "需要" =>
                  model necessary : ObjectId := ⟨"cn.constitution.art70.needToEstablishCommittee"⟩ =>
                    { explanation := "未列名的委员会须有设立需要。" }
              | VERB "设立" .xcomp =>
                  model requestedAction := establishment.establish =>
                    { explanation := "复指本句设立行为。" }
            | PART "的", { explanation := "把设立需要限定到其他专门委员会。" }
          | NOUN "专门委员会" export_term specialCommitteeTerm =>
              model category : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.npc-body"⟩ ⟨"prc.npc.special_committee"⟩) =>
                { explanation := "开放范围仍限于专门委员会。" }
      , { description := "在当版的专门委员会名单上行使设立权。" }
    | PUNCT "。"
  | S recessLeadership source 70 "1"
    -- AI 层级原文：句子｜在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。
    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
      | ADP "在", { explanation := "引出全国人大闭会时间范围。" }
      | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜全国人民代表大会闭会
          | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as sessionOf =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | VERB "闭会" =>
              model recess : ObjectId := ⟨"cn.constitution.art70.recess"⟩ =>
                { explanation := "条件取决于全国人大闭会。" }
        | NOUN "期间" => model timing : PredicativeNominalContent := .duringEvent => { explanation := "明确限制为本次闭会期间。" }
    | PUNCT "，"
    | NOUN .nsubj  -- AI 层级原文：名词短语｜各专门委员会
      | DET "各" .det =>
          model scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一适用于专门委员会。" }
      | NOUN "专门委员会" =>
          use_term establishment.specialCommitteeTerm as unit =>
              { explanation := "须核是否为专门委员会。" }
    | VERB as recessFrame  -- AI 层级原文：动词短语｜受全国人民代表大会常务委员会的领导
      | VERB "受" =>
          model under : ObjectId := ⟨"cn.constitution.art70.under"⟩ =>
            { explanation := "引出专门委员会所受的领导关系。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的领导
        | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
          | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as leader =>
              { explanation := "沿用第五十七条的全国人大常委会。" }
          | PART "的" .case, { explanation := "限定领导机关为全国人大常委会。" }
        | NOUN "领导" =>
            model direct : ObjectId := ⟨"cn.constitution.art70.leadership"⟩ =>
              { explanation := "本句规定常委会在全国人大闭会期间的领导关系。" }

    | PUNCT "。"
  | S billWork source 70 "2"
    -- AI 层级原文：句子｜各专门委员会在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜各专门委员会
      | DET "各" .det =>
          model scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一适用于专门委员会。" }
      | NOUN "专门委员会" =>
          use_term establishment.specialCommitteeTerm as unit =>
              { explanation := "承接前款专门委员会类别。" }
    | VERB model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会和全国人民代表大会常务委员会领导下
        , { description := "实际领导范围共同修饰三个动作。", adjunctDistribution := .distributive }
        | ADP "在", { explanation := "引出三个议案动作共同适用的领导关系。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会领导
          | NOUN .nmod  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
            | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congressLeader =>
                { explanation := "沿用第二条的全国人民代表大会。" }
            | CCONJ "和", { explanation := "两机关同属本款领导关系。" }
            | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as standingLeader =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
          | NOUN "领导" =>
              model leadership := recessLeadership.direct =>
                { explanation := "本款同时列全国人大和常委会。" }
        | ADP "下" .case, { explanation := "限定三个动作在领导关系下开展。" }
      | PUNCT "，" .punct
      | VERB  -- AI 层级原文：动词短语｜研究、审议和拟订有关议案
        | VERB  -- AI 层级原文：动词短语｜研究、审议和拟订
          | VERB "研究" =>
              model study : ObjectId := ⟨"cn.constitution.art70.study"⟩ =>
                { explanation := "三个动作之一，共用议案对象。" }
          | PUNCT "、", { explanation := "分隔研究与审议。" }
          | VERB "审议" .conj =>
              model consider : ObjectId := ⟨"cn.constitution.art70.consider"⟩ =>
                { explanation := "三个动作之一，共用议案对象。" }
          | CCONJ "和", { explanation := "连结拟订与其前的并列动作。" }
          | VERB "拟订" .conj =>
              model draft : ObjectId := ⟨"cn.constitution.art70.draft"⟩ =>
                { explanation := "三个动作之一，共用议案对象。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜有关议案
          | ADJ "有关" .amod =>
              model relevant : ObjectId := ⟨"cn.constitution.art70.relatedBill"⟩ =>
                { explanation := "议案须与专门委员会工作有关。" }
          | NOUN "议案" =>
              model bill : ObjectId := ⟨"cn.constitution.art70.bill"⟩ =>
                { explanation := "为三个动作共同指向的议案。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.SpecialCommittees

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.SpecialCommittees
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
  [article70] article70).getD []
private def reference := CnLawNational.N.Constitution.S001.i_152.rules ++ CnLawNational.N.Constitution.S001.i_153.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard reference.map (·.kind) == [.power,.procedure,.duty]
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation) ==
  reference.map (·.quote)
#guard rows.all fun row =>
  let modern := row.source.provision.edition == "2018-03-11"
  if row.source.quotation.startsWith "全国人民代表大会设立" then
    (row.source.quotation.splitOn (if modern then "宪法和法律委员会" else "、法律委员会、")).length == 2 &&
    (row.source.quotation.splitOn (if modern then "、法律委员会、" else "宪法和法律委员会")).length == 1
  else true

private def time : ObjectId := ⟨"time"⟩
private def unit : CnLaw.Objects.ObjectRef := .object ⟨"cn-npc-ethnic-committee"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
private def editions : List CnLaw.Semantics.Constitution.Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def listed : List ObjectId := [
  ⟨"cn-npc-ethnic-committee"⟩, ⟨"cn-npc-constitution-law-committee"⟩,
  ⟨"cn-npc-finance-economy-committee"⟩, ⟨"cn-npc-education-science-culture-health-committee"⟩,
  ⟨"cn-npc-foreign-affairs-committee"⟩, ⟨"cn-npc-overseas-chinese-committee"⟩]
private def additional : ObjectId := ⟨"not-listed"⟩
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (article1 article2)
open CnLaw.Semantics.Constitution.CongressStatus (article57)

private def database70 := History.registryFor [article1,article2,article57,article70]

private def qualificationGeometry70 (edition : Edition) : Bool := (show Option Bool from do
  let db ← database70.toOption
  let s ← (db.atEdition (article70.key `establishment) edition).toOption
  let q := (← (query s `establishment.qualification).toOption).cursor
  let clause ← q.parent?
  guard (clause.node.row.grammar.dependency == some .acl)
  let nominal ← clause.parent?
  let head ← nominal.nominalHead.toOption
  let category ← (query s `establishment.category).toOption
  let complement ← q.role .xcomp
  let requested ← (query s `establishment.requestedAction).toOption
  let needed ← (query s `establishment.necessary).toOption
  let action ← (query s `establishment.establish).toOption
  return head.id == category.id && head.node.row.shape == .token "专门委员会" &&
    complement.id == requested.id && complement.node.row.shape == .token "设立" &&
    complement.identity == action.cursor.identity && needed.cursor.identity.isSome
  ).getD false

private def sharedGeometry70 (edition : Edition) : Bool := (show Option Bool from do
  let db ← database70.toOption
  let s ← (db.atEdition (article70.key `billWork) edition).toOption
  let root ← Cursor.at? s (s.record.tree.index.nodes.size - 1)
  let predicate ← (← root.children)[1]?
  let direct ← predicate.children
  let modifier ← direct[0]?
  let phrase ← direct[2]?
  let verbGroup ← (← phrase.children)[0]?
  let group ← verbGroup.coordination
  let expected ← ([`billWork.study,`billWork.consider,`billWork.draft] : List Lean.Name).mapM
    (fun key => (query s key).toOption.map Hit.cursor)
  let children ← verbGroup.children
  let exact ← [0,2,4].mapM (fun i => children[i]?)
  guard (group.members.map (·.id) == expected.map (·.id) &&
    group.members.map (·.id) == exact.map (·.id))
  guard (modifier.node.row.grammar.dependency == some .advmod &&
    modifier.node.row.grammar.distribution == .distributive)
  let subject := (← (query s `billWork.unit).toOption).cursor
  let object := (← (query s `billWork.bill).toOption).cursor
  let frames ← expected.mapM fun v => v.predication.toOption
  return frames.length == 3 && frames.all (fun frame =>
    frame.distributed.map (·.id) == [modifier.id] &&
    (frame.subject.nominalHead.toOption.map (·.id)) == some subject.id &&
    (frame.object.nominalHead.toOption.map (·.id)) == some object.id &&
    frame.modality == some .duty)
  ).getD false

#guard editions.all qualificationGeometry70
#guard editions.all fun edition => (establishment.modelAt edition).any fun model =>
  let (issuer, kind, action, named, mayEstablish) := model.expected
  issuer == powerOrgans.npc && kind == .power && action == ⟨"cn.constitution.art70.establish"⟩ &&
    named == listed && states.all fun state =>
      let evidence := fun candidate matter category keys =>
        if candidate == additional && matter == time && category == (.category ⟨"cn.classification.npc-body"⟩ ⟨"prc.npc.special_committee"⟩) &&
            keys == (⟨"cn.constitution.art70.establish"⟩, ⟨"cn.constitution.art70.needToEstablishCommittee"⟩)
        then state else .undetermined
      (listed.all fun candidate => mayEstablish issuer candidate time evidence == .established) &&
      mayEstablish issuer additional time evidence == state &&
      mayEstablish standing.committee additional time evidence == .negated &&
      mayEstablish issuer additional ⟨"another-period"⟩ evidence == .undetermined
private def recessGeometry70 (edition : CnLaw.Semantics.Constitution.Edition) : Option (ObjectRef × ObjectRef × ObjectId × ObjectRef × ObjectId) := do
  let [source] := (article70.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? ``recessLeadership.under).isSome) | none
  let some [frame] := source.predicateFrames? | none
  let subject ← frame.argumentAt? .nsubj
  let [unit] := subject.nominalStructure | none
  let head ← unit.headBinding
  let category ← head.reference?
  let [scope] ← (unit.ownersAtChecked head .det).toOption | none
  guard (scope.meaning == some (.quantifier .universal))
  let object ← frame.argumentAt? .obj
  let [relation] := object.nominalStructure | none
  let act ← relation.headBinding.bind (·.value)
  let leader ← (relation.ownerAlong? [.nmod]).bind SourceBinding.reference?
  let [premise] ← source.tree.temporalNominalPremises? frame | none
  let [period] := premise.contents | none
  let session ← period.subjectBinding?.bind SourceBinding.reference?
  let closed ← period.predicate
  return (category,leader,act,session,closed)

private def leadershipAt70 (unit leader : ObjectRef) (period : ObjectId)
    (membership : ObjectRef → ObjectRef → FactStatus)
    (session : ObjectRef → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match recessGeometry70 .amended2018 with
  | some (category,director,_,sessionBody,closed) =>
      (FactStatus.ofBool (leader == director)).and
        ((membership unit category).and (session sessionBody period closed))
  | none => .undetermined

private def billGeometry70 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (List (ObjectId × ObjectRef × List ObjectRef × ObjectId × ObjectId × ObjectId)) := do
  let [source] := (article70.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | none
  let frames ← source.predicateFrames?
  frames.mapM fun frame => do
    guard ((frame.scopedModalities.map (·.value)).eraseDups == [.duty])
    let action ← frame.predicate
    let subject ← frame.argumentAt? .nsubj
    let [unit] := subject.nominalStructure | none
    let head ← unit.headBinding
    let category ← head.reference?
    let [scope] ← (unit.ownersAtChecked head .det).toOption | none
    guard (scope.meaning == some (.quantifier .universal))
    let direction ← frame.argumentAt? .advmod
    let [relation] := direction.nominalStructure | none
    let director ← relation.headBinding
    let leadership ← director.value
    let owners ← (relation.ownersAtChecked director .nmod).toOption
    let leaders ← owners.mapM SourceBinding.reference?
    let object ← frame.argumentAt? .obj
    let [bill] := object.nominalStructure | none
    let target ← bill.headBinding.bind (·.value)
    let relevant ← (bill.ownerAlong? [.amod]).bind (·.value)
    return (action,category,leaders,leadership,target,relevant)

-- The original shared modifier and each action retain the exact selected source occurrence.
#guard editions.all sharedGeometry70

private def billOperations70 := [billWork.study,billWork.consider,billWork.draft]

#guard editions.all fun edition =>
  recessGeometry70 edition == some (recessLeadership.unit,standing.committee,recessLeadership.direct,
    powerOrgans.npc,recessLeadership.recess) &&
  billGeometry70 edition == some (billOperations70.map fun action =>
    (action,billWork.unit,[powerOrgans.npc,standing.committee],billWork.leadership,billWork.bill,billWork.relevant))

private def billAt70 (unit : ObjectRef) (matter action : ObjectId)
    (membership : ObjectRef → ObjectRef → FactStatus)
    (directed : ObjectRef → List ObjectRef → ObjectId → ObjectId → FactStatus)
    (scope : ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match billGeometry70 .amended2018 with
  | some rows =>
    match rows.filter (fun row => row.1 == action) with
    | [(_,category,leaders,leadership,target,relevant)] =>
        ((membership unit category).and (directed unit leaders matter leadership)).and
          (scope unit matter target relevant)
    | _ => .negated
  | none => .undetermined

#guard states.all fun npc => states.all fun standingCommittee =>
  let membership := fun member category =>
    FactStatus.ofBool (member == unit && category == (.category ⟨"cn.classification.npc-body"⟩ ⟨"prc.npc.special_committee"⟩))
  let session := fun actor event state =>
    if event != time || state != ⟨"cn.constitution.art70.recess"⟩ then .undetermined
    else if actor == powerOrgans.npc then npc
    else if actor == standing.committee then standingCommittee else .undetermined
  leadershipAt70 unit standing.committee time membership session == npc &&
  leadershipAt70 unit powerOrgans.npc time membership session == .negated
#guard billOperations70 == [⟨"cn.constitution.art70.study"⟩, ⟨"cn.constitution.art70.consider"⟩,
  ⟨"cn.constitution.art70.draft"⟩]
#guard states.all fun scope =>
  let membership := fun _ _ => .established
  let directed := fun member leaders event action =>
    FactStatus.ofBool (member == unit && leaders == [powerOrgans.npc, standing.committee] &&
      event == time && action == ⟨"cn.constitution.art70.leadership"⟩)
  let relevant := fun member event target condition =>
    if member == unit && event == time && target == ⟨"cn.constitution.art70.bill"⟩ &&
        condition == ⟨"cn.constitution.art70.relatedBill"⟩ then scope else .undetermined
  billOperations70.all (fun act => billAt70 unit time act membership directed relevant == scope) &&
  billAt70 unit time ⟨"cn.constitution.art70.establish"⟩ membership directed relevant == .negated
-- The lexical open complement is an actual typed action, not a
-- positional tuple written by the author or a model copied from the issuer.
#guard editions.all fun edition =>
  (establishment.qualification.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.predicate == some establishment.necessary &&
      (selected.model.expected.singleBindingAt? .xcomp).bind (·.value) == some establishment.requestedAction

CNLAW-END-TESTS -/
