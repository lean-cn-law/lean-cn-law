import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大代表的履职义务

分别核验遵法、保密、协助实施、联系、听取、反映和服务。本人参与活动的限定只进入协助实施分句。
-/

namespace CnLaw.Semantics.Constitution.DeputyDuties
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article76
  retained_from .enacted1982
  where
  | S publicDuty source 76 "1"
    -- AI 层级原文：句子｜全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。
    | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as statusCongress =>
          { explanation := "沿用第二条的全国人民代表大会。" }
      | NOUN "代表" =>
          use_term composition.deputyTerm as statusDeputy =>
            { explanation := "沿用第五十九条的全国人大代表。" }
    | VERB
      -- AI 层级原文：动词短语｜必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施
      | ADV "必须" => model dutyKind : NKind := .duty => { explanation := "引出法定义务。" }
      | VERB  -- AI 层级原文：动词短语｜模范地遵守宪法和法律
        | ADV "模范地" =>
            model exemplary : ObjectId := ⟨"cn.constitution.art76.exemplary"⟩ =>
              { explanation := "规定守法行为的程度。" }
        | VERB "遵守" =>
            model observe : ObjectId := ⟨"cn.constitution.art76.observe"⟩ =>
              { explanation := "宪法和法律都是遵守的对象。" }
        | NOUN as provisions  -- AI 层级原文：名词短语｜宪法和法律
          | NOUN "宪法" =>
              use_term constitutionalSupremacy.constitutionTerm as constitution =>
                { explanation := "沿用第五条的宪法。" }
          | CCONJ "和", { explanation := "共同限定遵守动作。", value := .term publicDuty.provisions }
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm as statute =>
                { explanation := "与宪法同受遵守义务支配。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜保守国家秘密
        | VERB "保守" => model keep := civicDuties.keep => { explanation := "沿用第五十三条保守国家秘密的行为。" }
        | NOUN "国家秘密" =>
            use_term civicDuties.stateSecretTerm =>
              model secret := civicDuties.secret =>
                { explanation := "沿用第五十三条的国家秘密。" }
      | PUNCT "，"
      | CCONJ "并且", { explanation := "另起协助实施义务。", value := .term publicDuty.assist }
      | VERB .conj  -- AI 层级原文：动词短语｜在自己参加的生产、工作和社会活动中，协助宪法和法律的实施
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在自己参加的生产、工作和社会活动中
          | ADP "在", { explanation := "引出协助实施行为的活动范围。", value := .term publicDuty.participation }
          | NOUN  -- AI 层级原文：名词短语｜自己参加的生产、工作和社会活动中
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜自己参加的
              | PRON "自己" =>
                  model self : ObjectId := ⟨"cn.constitution.art76.self"⟩ =>
                    { explanation := "活动须是该代表本人参加的。" }
              | VERB "参加" =>
                  model participation : ObjectId := ⟨"cn.constitution.art76.participation"⟩ =>
                    { explanation := "针对本次活动核对代表自身的参与。" }
              | PART "的", { explanation := "后列三类活动均限本人参加。", value := .term publicDuty.participation }
            | NOUN as activities  -- AI 层级原文：名词短语｜生产、工作和社会活动
              | NOUN "生产" =>
                  model production : ObjectId := ⟨"cn.constitution.art76.production"⟩ =>
                    { explanation := "第一类活动。" }
              | PUNCT "、", { explanation := "并列生产与工作。", value := .term publicDuty.activities }
              | NOUN "工作" =>
                  model work : ObjectId := ⟨"cn.constitution.art76.work"⟩ =>
                    { explanation := "第二类活动。" }
              | CCONJ "和", { explanation := "接入社会活动。", value := .term publicDuty.activities }
              | NOUN "社会活动" =>
                  model socialActivity : ObjectId := ⟨"cn.constitution.art76.socialActivity"⟩ =>
                    { explanation := "第三类活动。" }
            | ADP "中", { explanation := "限定协助实施的实际活动。", value := .term publicDuty.participation }
        | PUNCT "，"
        | VERB "协助" =>
            model assist : ObjectId := ⟨"cn.constitution.art76.assist"⟩ =>
              { explanation := "协助宪法和法律的实施。" }
        | NOUN  -- AI 层级原文：名词短语｜宪法和法律的实施
          | NOUN .adjunction as implementationBasis  -- AI 层级原文：名词短语·修饰｜宪法和法律
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as applicableConstitution =>
                  { explanation := "沿用第五条的宪法。" }
            | CCONJ "和", { explanation := "两类实施依据并列。", value := .term publicDuty.implementationBasis }
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as applicableLaw =>
                  { explanation := "协助实施也包括法律。" }
          | PART "的", { explanation := "宪法和法律均限定实施。", value := .term publicDuty.implementationBasis }
          | NOUN "实施" =>
              model implementation : ObjectId := ⟨"cn.constitution.art76.implementation"⟩ =>
                { explanation := "须核对被协助的实施行为。" }

    | PUNCT "。"
  | S publicContact source 76 "2"
    -- AI 层级原文：句子｜全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。
    | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as contactCongress =>
          { explanation := "沿用第二条的全国人民代表大会。" }
      | NOUN "代表" =>
          use_term composition.deputyTerm as contactDeputy =>
            { explanation := "沿用第五十九条的全国人大代表。" }
    | VERB  -- AI 层级原文：动词短语｜应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务
      | ADV "应当" => model dutyKind : NKind := .duty => { explanation := "规定代表联系、听取、反映与服务义务。" }
      | VERB  -- AI 层级原文：动词短语｜同原选举单位和人民保持密切的联系
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同原选举单位和人民
          | ADP "同", { explanation := "引出联系的两个对象。", value := .term publicContact.contacts }
          | NOUN as contacts  -- AI 层级原文：名词短语｜原选举单位和人民
            | NOUN "原选举单位" export_term electingUnitTerm =>
                model electingUnit : ObjectId := ⟨"cn.constitution.art76.electingUnit"⟩ =>
                  { explanation := "指选出本代表的原单位，须查代表与单位的关系。" }
            | CCONJ "和", { explanation := "代表还应联系人民。", value := .term publicContact.contacts }
            | NOUN "人民" =>
                model peopleContact : ObjectId := ⟨"cn.constitution.art76.peopleContact"⟩ =>
                  { explanation := "另一类联系对象。" }
        | VERB "保持" =>
            model maintain : ObjectId := ⟨"cn.constitution.art76.maintain"⟩ =>
              { explanation := "保持联系。" }
        | NOUN  -- AI 层级原文：名词短语｜密切的联系
          | ADJ "密切" .amod =>
              model close : ObjectId := ⟨"cn.constitution.art76.close"⟩ =>
                { explanation := "联系须达到密切的程度。" }
          | PART "的", { explanation := "密切限定联系。", value := .term publicContact.close }
          | NOUN "联系" =>
              model contactRelation : ObjectId := ⟨"cn.constitution.art76.contactRelation"⟩ =>
                { explanation := "两类对象共用的联系义务。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜听取和反映人民的意见和要求
        | VERB as responseActions  -- AI 层级原文：动词短语｜听取和反映
          | VERB "听取" =>
              model hear : ObjectId := ⟨"cn.constitution.art76.hear"⟩ =>
                { explanation := "听取人民的意见和要求。" }
          | CCONJ "和", { explanation := "听取与反映分别成立。", value := .term publicContact.responseActions }
          | VERB "反映" =>
              model reflect : ObjectId := ⟨"cn.constitution.art76.reflect"⟩ =>
                { explanation := "反映人民的意见和要求。" }
        | NOUN  -- AI 层级原文：名词短语｜人民的意见和要求
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN "人民" =>
                model sourcePeople := publicContact.peopleContact =>
                  { explanation := "意见和要求均来自人民。" }
            | PART "的", { explanation := "限定意见和要求的来源。", value := .term publicContact.sourcePeople }
          | NOUN as feedback  -- AI 层级原文：名词短语｜意见和要求
            | NOUN "意见" =>
                model views : ObjectId := ⟨"cn.constitution.art76.views"⟩ =>
                  { explanation := "听取和反映的第一类内容。" }
            | CCONJ "和", { explanation := "连接意见与要求。", value := .term publicContact.feedback }
            | NOUN "要求" =>
                model requests : ObjectId := ⟨"cn.constitution.art76.requests"⟩ =>
                  { explanation := "听取和反映的第二类内容。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜努力为人民服务
        | ADV "努力" =>
            model effort : ObjectId := ⟨"cn.constitution.art76.effort"⟩ =>
              { explanation := "规定努力的行为要求。" }
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜为人民
          | ADP "为", { explanation := "引出服务对象。", value := .term publicContact.beneficiaries }
          | NOUN "人民" => model beneficiaries := publicContact.peopleContact => { explanation := "人民是服务对象。" }
        | VERB "服务" =>
            model serve : ObjectId := ⟨"cn.constitution.art76.serve"⟩ =>
              { explanation := "应努力为人民服务。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«053-CivicDuties»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»

namespace CheckScope76
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence DeputyDuties
private def registry76 := (History.registryFor [GeneralPrinciple.article2,RuleOfLaw.article5,CivicDuties.article53,CongressComposition.article59,DeputyDuties.article76]).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article76] article76).getD []
private def reference := CnLawNational.N.Constitution.S001.i_160.rules ++ CnLawNational.N.Constitution.S001.i_161.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def person : ObjectId := ⟨"person"⟩
private def event : ObjectId := ⟨"event"⟩

private def duties76 (e : Edition) (known heard : FactStatus) :
    Option (List (ObjectId × Bool) × List ObjectId × List FactStatus × List FactStatus) := do
  let db ← registry76
  let s ← (db.atEdition (article76.key `publicDuty) e).toOption
  let t ← (db.atEdition (article76.key `publicContact) e).toOption
  let first ← loc s `publicDuty
  let second ← loc t `publicContact
  let [subject,actions,_] ← first.children | none
  let [holder,contacts,_] ← second.children | none
  let [congress,deputy] ← subject.children | none
  let [body,member] ← holder.children | none
  let role ← idAt deputy
  let institution ← idAt congress
  guard (idAt member == some role && idAt body == some institution &&
    role == ⟨"cn.constitution.art59.deputy"⟩ && institution == ⟨"cn-npc"⟩)
  let [must,observe,_,keep,_,_,assist] ← actions.children | none
  let [should,maintain,_,respond,_,serve] ← contacts.children | none
  guard (must.modality == some .duty && should.modality == some .duty)
  let [exemplary,law,provisions] ← observe.children | none
  let [keepVerb,secret] ← keep.children | none
  let [activity,_,help,implementation] ← assist.children | none
  let [_,context] ← activity.children | none
  let [relative,activities,_] ← context.children | none
  let [self,participate,_] ← relative.children | none
  guard (idAt exemplary == some ⟨"cn.constitution.art76.exemplary"⟩ &&
    (← loc s `publicDuty.self).id == self.id &&
    (← loc s `publicDuty.participation).id == participate.id && (← loc s `publicDuty.provisions).id == provisions.id &&
    (← loc s `publicDuty.activities).id == activities.id && idAt secret == some ⟨"cn.constitution.art53.secret"⟩ &&
    idAt implementation == some ⟨"cn.constitution.art76.implementation"⟩)
  let seat : FactKey ObjectId := ⟨s.record.site,deputy.id,event,.membership person institution role⟩
  let involved : FactKey ObjectId := ⟨s.record.site,participate.id,event,
    .relation person (← idAt participate) (← idAt (← loc s `publicDuty.production))⟩
  let observations := [(seat,FactStatus.established),(involved,known)]
  let mut duties := []
  let mut applies := []
  for (host,verb) in [(observe,law),(keep,keepVerb),(assist,help)] do
    let inScope := host.node.start ≤ activity.id && activity.id < host.id
    duties := duties ++ [(← idAt verb,inScope)]
    let membership := seat.read observations
    applies := applies ++ [if inScope then membership.and (involved.read observations) else membership]
  let [_,preserve,_] ← maintain.children | none
  let [verbs,feedback] ← respond.children | none
  let [hear,_,reflect] ← verbs.children | none
  let [possessor,items] ← feedback.children | none
  let [people,_] ← possessor.children | none
  let [views,_,requests] ← items.children | none
  let [_,_,service] ← serve.children | none
  let owner ← idAt people
  guard (owner == (← idAt (← loc t `publicContact.peopleContact)) && views.id != requests.id)
  let request (v o : Cursor t) : Option (FactKey ObjectId) := do
    return (⟨t.record.site,v.id,event,.action role (← idAt v) person (← idAt o) owner⟩ : FactKey ObjectId)
  let specific ← request hear views
  let expected : FactKey ObjectId := ⟨t.record.site,hear.id,event,.action role
    ⟨"cn.constitution.art76.hear"⟩ person ⟨"cn.constitution.art76.views"⟩ ⟨"cn.constitution.art76.peopleContact"⟩⟩
  let contactSeat : FactKey ObjectId := ⟨t.record.site,member.id,event,.membership person institution role⟩
  let proof := [(contactSeat,FactStatus.established),(expected,heard)]
  let other : ObjectId := ⟨"other"⟩
  let wrongPerson := { expected with role := .action role (← idAt hear) other (← idAt views) owner }
  guard (decide (specific = expected) &&
    specific.read [({expected with instanceId := other},heard)] == .undetermined &&
    specific.read [(wrongPerson,heard)] == .undetermined &&
    specific.read (proof ++ [(expected,heard)]) == .undetermined)
  let results ← [(hear,views),(reflect,views),(hear,requests)].mapM fun (v,o) => do
    return (contactSeat.read proof).and ((← request v o).read proof)
  return (duties,← [preserve,hear,reflect,service].mapM idAt,applies,results)

#guard History.supportedEditions.all fun e => (duties76 e .established .established).any fun r =>
  r.1 == [(⟨"cn.constitution.art76.observe"⟩,false),(⟨"cn.constitution.art53.keep"⟩,false),
    (⟨"cn.constitution.art76.assist"⟩,true)]
#guard History.supportedEditions.all fun e => states.all fun known =>
  (duties76 e known .established).any fun r => r.2.2.1 == [.established,.established,known]
#guard History.supportedEditions.all fun e => (duties76 e .established .established).any fun r =>
  r.2.1 == [⟨"cn.constitution.art76.maintain"⟩,⟨"cn.constitution.art76.hear"⟩,
    ⟨"cn.constitution.art76.reflect"⟩,⟨"cn.constitution.art76.serve"⟩]
#guard History.supportedEditions.all fun e => states.all fun heard =>
  (duties76 e .established heard).any fun r => r.2.2.2 == [heard,.undetermined,.undetermined]
end CheckScope76
CNLAW-END-TESTS -/
