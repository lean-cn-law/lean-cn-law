import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 公民的守法及其他行为义务

「必须」统摄六组行为。遵守宪法和法律有两个并列对象，其他宾语各有自己的限定。
尊重社会公德是明文义务。评价个案须另核适用依据和事实，本条不直接给出违法、
主管机关或处罚结论。
-/

namespace CnLaw.Semantics.Constitution.CivicDuties
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article53
  retained_from .enacted1982
  where
  | S civicDuties source 53 "1"
    -- AI 层级原文：句子｜中华人民共和国公民必须遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定本句的公民身份。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "全部并列义务的主体。" }
    | VERB as clauses
      -- AI 层级原文：动词短语｜必须遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德
      | AUX "必须" .aux => model modality : NKind := .duty => { explanation := "六组行为均为一般法定义务。" }
      | VERB
        -- AI 层级原文：动词短语｜遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德
        | VERB  -- AI 层级原文：动词短语｜遵守宪法和法律
          | VERB "遵守" =>
              model comply := complianceDuty.compliance =>
                { explanation := "沿用第五条遵守宪法和法律的行为，不移入其组织主体范围。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜宪法和法律
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "遵守的第一个法源对象。" }
            | CCONJ "和", { explanation := "分别遵守两个法源，不能互相替代。", value := .term civicDuties.comply }
            | NOUN "法律" .conj =>
                model laws := complianceDuty.laws =>
                  { explanation := "沿用第五条遵守义务中的法律，不按规范位阶并列中的法律类别缩限。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜保守国家秘密
          | VERB "保守" =>
              model keep : ObjectId := ⟨"cn.constitution.art53.keep"⟩ =>
                { explanation := "保守秘密，不等同行使定密权。" }
          | NOUN .obj export_term stateSecretTerm  -- AI 层级原文：名词短语｜国家秘密
            | NOUN "国家" .nmod =>
                model state := stateNature.subject =>
                  { explanation := "国家秘密的范围，不能替换为通信秘密。" }
            | NOUN "秘密" =>
                model secret : ObjectId := ⟨"cn.constitution.art53.secret"⟩ =>
                  { explanation := "是否属于国家秘密须有依据。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜爱护公共财产
          | VERB "爱护" =>
              model care : ObjectId := ⟨"cn.constitution.art53.care"⟩ =>
                { explanation := "爱护公共财产与国家保护财产的职责分立。" }
          | NOUN .obj export_term publicPropertyTerm  -- AI 层级原文：名词短语｜公共财产
            | ADJ "公共" .amod =>
                model publicCharacter := inviolability.publicCharacter =>
                  { explanation := "沿用第十二条的公共性质。" }
            | NOUN "财产" =>
                model propertyDomain := inviolability.propertyDomain =>
                  { explanation := "沿用财产概念，不在此认定具体权属。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜遵守劳动纪律
          | VERB "遵守" =>
              model observeDiscipline : ObjectId := ⟨"cn.constitution.art53.observeDiscipline"⟩ =>
                { explanation := "遵守劳动纪律，不能只凭参加劳动推定履行。" }
          | NOUN .obj export_term laborDisciplineTerm  -- AI 层级原文：名词短语｜劳动纪律
            | NOUN "劳动" .nmod => use_term laborRights.laborTerm as labor => { explanation := "限定纪律适用的领域。" }
            | NOUN "纪律" =>
                model discipline := buildCivicCulture.discipline =>
                  { explanation := "沿用纪律概念，不引入第二十四条的教育义务。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜遵守公共秩序
          | VERB "遵守" =>
              model observeOrder : ObjectId := ⟨"cn.constitution.art53.observeOrder"⟩ =>
                { explanation := "遵守公共秩序，不移入国家维护社会秩序的职责。" }
          | NOUN .obj export_term publicOrderTerm  -- AI 层级原文：名词短语｜公共秩序
            | ADJ "公共" .amod =>
                model publicSphere : ObjectId := ⟨"cn.constitution.art53.publicSphere"⟩ =>
                  { explanation := "限定秩序的公共范围，与财产的公共性质有别。" }
            | NOUN "秩序" =>
                model order : ObjectId := ⟨"cn.constitution.art53.order"⟩ =>
                  { explanation := "是否符合具体秩序要求另行核对。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜尊重社会公德
          | VERB "尊重" =>
              model respect : ObjectId := ⟨"cn.constitution.art53.respect"⟩ =>
                { explanation := "明文规定尊重义务，不以道德评价直接判断具体违法。" }
          | NOUN .obj export_term socialMoralsTerm  -- AI 层级原文：名词短语｜社会公德
            | NOUN "社会" .nmod => model society := protectRetiredLife.society => { explanation := "公德的社会范围。" }
            | NOUN "公德" =>
                model morals := civicAdvocacy.civicVirtue =>
                  { explanation := "复用第二十四条的公德概念，不把国家提倡的内容直接当作违法判据。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«053-CivicDuties»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»

namespace CheckSelected53
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence CivicDuties
private def registry53 := (History.registryFor [GeneralPrinciple.article1,RuleOfLaw.article5,PublicProperty.article12,PrivateProperty.article13,CivicEducation.article24,LaborAndEmployment.article42,RetirementAndSupport.article44,CivicDuties.article53]).toOption
namespace SelectedScope53
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CivicDuties

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check53 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article53]).toOption
  let s ← (db.atEdition (article53.key `civicDuties) epoch).toOption
  let region ← (query s `civicDuties).toOption
  let endpoint ← (query s `civicDuties.modality).toOption
  guard (endpoint.cursor.modality == some .duty)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`civicDuties.citizen])
  guard (states.all fun a =>
    plan.evaluate (fun key =>
      if key == `civicDuties.citizen then a else
      .undetermined) == a)
  return true
#guard History.supportedEditions.all fun e => check53 e == some true
end SelectedScope53

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CivicDuties
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article53] article53).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6

-- i_120 只列一条合并义务。各分支的对应关系另以树形、类型和实际查询验证。
private def national53 := CnLawNational.N.Constitution.S001.i_120.rules
#guard national53.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard History.supportedEditions.all fun e =>
  ScopeEvidence.modalities article53 e [(`civicDuties,[`modality])] == some (national53.map (·.kind))

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article53] article53 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["必须","遵守宪法和法律，保守国家秘密，爱护公共财产，遵守劳动纪律，遵守公共秩序，尊重社会公德"] &&
    parts.contains ["遵守宪法和法律","，","保守国家秘密","，","爱护公共财产","，",
      "遵守劳动纪律","，","遵守公共秩序","，","尊重社会公德"] &&
    parts.contains ["遵守","宪法和法律"] && parts.contains ["宪法","和","法律"] &&
    parts.contains ["保守","国家秘密"] && parts.contains ["爱护","公共财产"] &&
    parts.contains ["遵守","劳动纪律"] && parts.contains ["遵守","公共秩序"] &&
    parts.contains ["尊重","社会公德"] &&
    [["国家","秘密"], ["公共","财产"], ["劳动","纪律"], ["公共","秩序"], ["社会","公德"]].all
      (fun words => parts.contains words)
)).isSome

private def branches53 : List (ObjectId × Option ObjectId × ObjectId) :=
  [((⟨"cn.constitution.art5.complyWithLaw"⟩ : ObjectId), none, (⟨"cn.constitution.art5.constitution"⟩ : ObjectId)),
   ((⟨"cn.constitution.art5.complyWithLaw"⟩ : ObjectId), none, (⟨"cn.constitution.art5.complianceLaws"⟩ : ObjectId)),
   ((⟨"cn.constitution.art53.keep"⟩ : ObjectId), some (⟨"cn-prc"⟩ : ObjectId),
     (⟨"cn.constitution.art53.secret"⟩ : ObjectId)),
   ((⟨"cn.constitution.art53.care"⟩ : ObjectId), some (⟨"cn.constitution.art12.publicCharacter"⟩ : ObjectId),
     (⟨"cn.constitution.art12.propertyDomain"⟩ : ObjectId)),
   ((⟨"cn.constitution.art53.observeDiscipline"⟩ : ObjectId), some (⟨"cn.constitution.art42.labor"⟩ : ObjectId),
     (⟨"cn.constitution.art24.discipline"⟩ : ObjectId)),
   ((⟨"cn.constitution.art53.observeOrder"⟩ : ObjectId), some (⟨"cn.constitution.art53.publicSphere"⟩ : ObjectId),
     (⟨"cn.constitution.art53.order"⟩ : ObjectId)),
   ((⟨"cn.constitution.art53.respect"⟩ : ObjectId), some (⟨"cn.constitution.art44.society"⟩ : ObjectId),
     (⟨"cn.constitution.art24.civicVirtue"⟩ : ObjectId))]

private abbrev DutyKey := ObjectId × Option ObjectId × ObjectId

private def readDuties {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option (ObjectId × ObjectId × List DutyKey) := do
  let root ← loc s `civicDuties
  let subject ← root.role .nsubj
  let country ← idAt (← subject.role .nmod)
  let citizen ← idAt subject
  let [_,actions] ← (← loc s `civicDuties.clauses).children | none
  let mut rows := []
  let mut seen := []
  for part in (← actions.coordination).members do
    let [verb,_] ← part.children | none
    let p ← verb.predication.toOption
    guard (p.subject.id == subject.id && p.modality == some .duty)
    seen := p.predicate.id :: seen
    for t in (← p.targets.toOption) do
      let attrs := (← t.member.children).filter fun c =>
        c.node.row.grammar.dependency == some .amod || c.node.row.grammar.dependency == some .nmod
      let facets ← attrs.mapM idAt
      guard (facets.length ≤ 1 && !(← t.member.children).any (·.node.row.grammar.dependency == some .obj))
      rows := rows ++ [(← idAt p.predicate,facets.head?,← idAt t.member)]
  guard (seen.eraseDups.length == 6 && seen.length == 6)
  return (country,citizen,rows)

private def dutiesAt53 (e : Edition) := do
  let db ← registry53
  readDuties (← (db.atEdition (article53.key `civicDuties) e).toOption)

#guard History.supportedEditions.all fun e => (dutiesAt53 e).any fun (_,_,rows) => rows == branches53
#guard History.supportedEditions.all fun e => (dutiesAt53 e).any fun (country,citizen,rows) =>
  country == ⟨"cn-prc"⟩ && citizen == ⟨"cn.constitution.citizen"⟩ && rows.length == 7
#guard (dutiesAt53 .amended2018).any fun (_,_,rows) =>
  rows.eraseDups.length == 7 && (rows[4]?).map (·.1) != (rows[5]?).map (·.1) &&
    (rows[6]?).map (·.1) != some ⟨"cn.constitution.art24.promoteCivicVirtue"⟩
#guard (dutiesAt53 .amended2018).any fun (_,_,rows) =>
  (rows[1]?).map (·.2.2) != some ⟨"cn.constitution.art5.nationalLaw"⟩ &&
    (rows[5]?).map (·.2.1) != (rows[3]?).map (·.2.1)
private def event53 : ObjectId := ⟨"event"⟩
private def person53 : ObjectId := ⟨"person"⟩
private def unrelated53 : ObjectId := ⟨"unrelated"⟩
private def statuses53 : List FactStatus := [.established,.negated,.undetermined]
private def evidence53 (e p : ObjectId) (key : ObjectId × Option ObjectId × ObjectId)
    (s : FactStatus) (event actor act : ObjectId) (modifier : Option ObjectId) (target : ObjectId) :=
  if event == e && actor == p && (act, modifier, target) == key then s else .undetermined
private def membership53 (s : FactStatus) (e p org group : ObjectId) :=
  if e == event53 && p == person53 && org == (⟨"cn-prc"⟩ : ObjectId) &&
      group == (⟨"cn.constitution.citizen"⟩ : ObjectId) then s else .undetermined
private def nativeDuties53 (event person : ObjectId) (scope : FactStatus)
    (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (basis observed : ObjectId → ObjectId → ObjectId → Option ObjectId → ObjectId → FactStatus) :
    Except ConditionError (List (ObjectId × Option ObjectId × ObjectId × FactStatus × FactStatus)) := do

  let some (country,citizen,rows) := dutiesAt53 .amended2018 | throw .invalidScope
  let general ← ScopeEvidence.assess article53 `civicDuties `civicDuties scope
    (fun _ id => if id == citizen then identity event person country id else .undetermined)
    [PrivateProperty.article13]
  return rows.map fun (act,facet,target) =>
    (act,facet,target,general.and (basis event person act facet target),observed event person act facet target)

#guard branches53.all fun key => statuses53.all fun member =>
  statuses53.all fun basis => statuses53.all fun observed =>
    (nativeDuties53 event53 person53 .established (membership53 member)
      (evidence53 event53 person53 key basis) (evidence53 event53 person53 key observed)).toOption ==
      some (branches53.map fun (act, modifier, obj) =>
        let hit := (act, modifier, obj) == key
        (act, modifier, obj, member.and (if hit then basis else .undetermined),
          if hit then observed else .undetermined))

#guard branches53.all fun key => [(event53,unrelated53),(unrelated53,person53)].all fun (e,p) =>
  (nativeDuties53 event53 person53 .established (membership53 .established)
    (evidence53 e p key .established) (evidence53 e p key .negated)).toOption.any (fun reports =>
      reports.length == branches53.length && reports.all
        (fun (_, _, _, applies, actual) => applies == .undetermined && actual == .undetermined))

-- 有负面评价但没有相应个案适用依据。不得据此认定具体违法。
#guard (nativeDuties53 event53 person53 .established (membership53 .established)
    (fun _ _ _ _ _ => .undetermined)
    (evidence53 event53 person53 ((⟨"cn.constitution.art53.respect"⟩ : ObjectId),
      some (⟨"cn.constitution.art44.society"⟩ : ObjectId),
      (⟨"cn.constitution.art24.civicVirtue"⟩ : ObjectId)) .negated)).toOption.bind List.getLast? ==
  some ((⟨"cn.constitution.art53.respect"⟩ : ObjectId), some (⟨"cn.constitution.art44.society"⟩ : ObjectId),
    (⟨"cn.constitution.art24.civicVirtue"⟩ : ObjectId), .undetermined, .negated)
#guard (nativeDuties53 event53 person53 .established (membership53 .established)
    (fun _ _ _ _ _ => .established)
    (evidence53 event53 person53 ((⟨"cn.constitution.art24.promoteCivicVirtue"⟩ : ObjectId),
      some (⟨"cn.constitution.art44.society"⟩ : ObjectId), (⟨"cn.constitution.art24.civicVirtue"⟩ : ObjectId))
      .established)).toOption.any (fun reports =>
        reports.length == branches53.length &&
        reports.all (fun (_, _, _, applies, actual) => applies == .established && actual == .undetermined))

#guard History.supportedEditions.all fun e => (do
  let db ← registry53
  let s ← (db.atEdition (article53.key `civicDuties) e).toOption
  changedLabel (← loc s `civicDuties.publicCharacter) (fun g => {g with dependency := some .obj})
    (fun edited => some (readDuties edited).isSome) : Option Bool) == some true
end CheckSelected53
CNLAW-END-TESTS -/
