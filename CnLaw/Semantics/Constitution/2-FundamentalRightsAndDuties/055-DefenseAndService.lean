import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 保卫祖国、抵抗侵略的职责和依法服兵役、参加民兵组织的义务

沿用第二十九条的行为及对象，不移入武装力量这一主体。第二款按「依照法律」
共同限定两个并列行为读取。一般义务不确定个人役别、履行事实或处罚。
-/

namespace CnLaw.Semantics.Constitution.DefenseAndService
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article55
  retained_from .enacted1982
  where
  | S defense source 55 "1"  -- AI 层级原文：句子｜保卫祖国、抵抗侵略是中华人民共和国每一个公民的神圣职责。
    | S .csubj as actions  -- AI 层级原文：动词短语｜保卫祖国、抵抗侵略
      | VERB  -- AI 层级原文：动词短语｜保卫祖国
        | VERB "保卫" =>
            model protect := constitutionalMissions.protectCountry =>
              { explanation := "行为同第二十九条，在本款归于每一个公民。" }
        | NOUN "祖国" .obj =>
            use_term safeguardHomeland.homelandTerm as homeland =>
              { explanation := "沿用第五十四条的祖国，不移用其维护行为。" }
      | PUNCT "、"
      | VERB .conj  -- AI 层级原文：动词短语｜抵抗侵略
        | VERB "抵抗" => model resist := constitutionalMissions.resistance => { explanation := "抵抗针对侵略。" }
        | NOUN "侵略" .obj =>
            model aggression := constitutionalMissions.resist =>
              { explanation := "不从职责断定侵略已经发生。" }
    | VERB  -- AI 层级原文：动词短语｜是中华人民共和国每一个公民的神圣职责
      | VERB "是" => model ascription : NormativeAscription := .ascribes => { explanation := "将前述两项行为归为公民的规范责任。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国每一个公民的神圣职责
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国每一个公民的
          | NOUN  -- AI 层级原文：名词短语｜中华人民共和国每一个公民
            | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
                { explanation := "限定公民身份。" }
            | NOUN condition citizen  -- AI 层级原文：名词短语｜每一个公民
              | DET "每一个" =>
                  model eachCitizen : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "逐一指向公民，不限于特定机构成员。" }
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model citizen := protectListedOwnership.citizen =>
                      { explanation := "两项行为的共同主体。" }
          | PART "的", { explanation := "标记规范责任的承担者。", value := .term defense.citizen }
        | NOUN  -- AI 层级原文：名词短语｜神圣职责
          | ADJ "神圣" .amod =>
              model attributeOfDuty : ObjectId := ⟨"cn.constitution.art55.sacred"⟩ =>
                { explanation := "保留原文评价，不以评价确定个案法律后果。" }
          | NOUN "职责" =>
              model responsibility : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.art55.defenseDuty"⟩, kind := .duty } =>
                { explanation := "保留本款规范名称。" }
    | PUNCT "。"
  | S legalService source 55 "2"  -- AI 层级原文：句子｜依照法律服兵役和参加民兵组织是中华人民共和国公民的光荣义务。
    | S .csubj  -- AI 层级原文：动词短语｜依照法律服兵役和参加民兵组织
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律
        | ADP "依照" => model serviceBasis : NormativeBasis := .sourceRequired => { explanation := "法律依据覆盖服兵役与参加民兵组织。" }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as law =>
              { explanation := "具体适用哪一规定须另行取证。" }
        , { description := "法律依据共同限定两个行为。", adjunctDistribution := .distributive }
      | VERB as actions  -- AI 层级原文：动词短语｜服兵役和参加民兵组织
        | VERB  -- AI 层级原文：动词短语｜服兵役
          | VERB "服" =>
              model serve : ObjectId := ⟨"cn.constitution.art55.serve"⟩ =>
                { explanation := "仅指服兵役这一行为。" }
          | NOUN "兵役" .obj export_term serviceTerm =>
              model service : ObjectId := ⟨"cn.constitution.art55.service"⟩ =>
                { explanation := "不在此区分役种或确定服役条件。" }
        | CCONJ "和", { explanation := "连接两个并列动宾短语。", value := .term legalService.actions }
        | VERB .conj  -- AI 层级原文：动词短语｜参加民兵组织
          | VERB "参加" =>
              model join : ObjectId := ⟨"cn.constitution.art55.join"⟩ =>
                { explanation := "参加的对象为民兵组织。" }
          | NOUN "民兵组织" .obj export_term militiaTerm =>
              model militia : ObjectId := ⟨"cn.constitution.art55.militia"⟩ =>
                { explanation := "指所参加的组织，区别于兵役。" }
    | VERB  -- AI 层级原文：动词短语｜是中华人民共和国公民的光荣义务
      | VERB "是" => model ascription : NormativeAscription := .ascribes => { explanation := "将前述两项行为归为公民的规范责任。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国公民的光荣义务
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
          | NOUN condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
            | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
                { explanation := "限定公民身份。" }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model citizen := protectListedOwnership.citizen =>
                    { explanation := "两项行为的共同主体。" }
          | PART "的", { explanation := "标记规范责任的承担者。", value := .term legalService.citizen }
        | NOUN  -- AI 层级原文：名词短语｜光荣义务
          | ADJ "光荣" .amod =>
              model attributeOfDuty : ObjectId := ⟨"cn.constitution.art55.honorable"⟩ =>
                { explanation := "保留原文评价，不以评价确定个案法律后果。" }
          | NOUN "义务" =>
              model responsibility : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.art55.obligation"⟩, kind := .duty } =>
                { explanation := "保留本款规范名称。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DefenseAndService

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«054-Motherland»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«055-DefenseAndService»
import CnLawNational.N.Constitution.S001.Part001

namespace CheckSelected55
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open DefenseAndService
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article55] article55).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def national55 := CnLawNational.N.Constitution.S001.i_122.rules ++
  CnLawNational.N.Constitution.S001.i_123.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national55.map (·.quote)
private def registry55 := (History.registryFor [GeneralPrinciple.article1, RuleOfLaw.article5,
  PrivateProperty.article13, NationalDefense.article29, Motherland.article54, article55]).toOption
private def event55 : ObjectId := ⟨"event"⟩
private def person55 : ObjectId := ⟨"person"⟩
private def other55 : ObjectId := ⟨"other"⟩
private def provision55 : LawSource.Provision := ⟨.registered "fixture.statute","fixture.edition",.ordinary 1,"1"⟩
private def states55 : List FactStatus := [.established,.negated,.undetermined]
private def statute55 : ObjectId := ⟨"cn.constitution.art5.nationalLaw"⟩
private def country55 : ObjectId := ⟨"cn-prc"⟩
private def citizen55 : ObjectId := ⟨"cn.constitution.citizen"⟩
private def defensePairs : List (ObjectId × ObjectId) :=
  [(⟨"cn.constitution.art29.protectCountryAction"⟩,⟨"cn.constitution.art29.protectHomeland"⟩),
   (⟨"cn.constitution.art29.constitutionalResistance"⟩,⟨"cn.constitution.art29.resistAggression"⟩)]
private def servicePairs : List (ObjectId × ObjectId) :=
  [(⟨"cn.constitution.art55.serve"⟩,⟨"cn.constitution.art55.service"⟩),
   (⟨"cn.constitution.art55.join"⟩,⟨"cn.constitution.art55.militia"⟩)]

private def read55 {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    {name : Lean.Name} (root : Hit s name) (verbs : List Lean.Name) :
    Option (List (AscribedAction s)) :=
  verbs.mapM fun name => do
    let h ← (query s name).toOption
    (root.cursor.ascribedAction h.cursor).toOption

private def defense55 (e : Edition) : Option Bool := do
  let db ← registry55
  let s ← (db.atEdition (article55.key `defense) e).toOption
  let root ← (query s `defense).toOption
  let actions ← read55 root [`defense.protect,`defense.resist]
  let [first,second] := actions | none
  guard (first.position.kind == .duty && second.position.kind == .duty &&
    first.position.holder.id == second.position.holder.id &&
    first.position.nominal.id == second.position.nominal.id &&
    first.position.nominal.identity == some ⟨"cn.constitution.art55.defenseDuty"⟩)
  let [modifier] := first.position.modifiers | none
  let quant ← (query s `defense.eachCitizen).toOption
  guard (modifier.identity == some ⟨"cn.constitution.art55.sacred"⟩ &&
    quant.cursor.binding.bind (·.meaning) == some (.quantifier .universal) &&
    first.position.holder.node.start <= quant.id && quant.id <= first.position.holder.id)
  let membership ← (first.qualifiedHolder event55 person55).toOption
  let keys ← actions.mapM fun a => (a.conductDemand event55 person55).toOption
  guard (membership.role == .membership person55 country55 citizen55 &&
    (keys.map (·.role)) == defensePairs.map (fun (a,t) => .relation person55 a t))
  guard (states55.all fun member => (defensePairs ++
      [((⟨"cn.constitution.art54.maintain"⟩ : ObjectId),(⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId))]).all fun pair =>
      let facts : Observations ObjectId := (membership, member) ::
        keys.filterMap (fun k => if k.role == .relation person55 pair.1 pair.2 then some (k,.established) else none)
      actions.all (fun a => (a.holderEligibility root event55 person55 .established facts).toOption == some member) &&
      (keys.map (fun k => k.read facts)) == defensePairs.map (fun p =>
        if p == pair then .established else .undetermined))
  return true

private def service55 (e : Edition) : Option Bool := do
  let db ← registry55
  let s ← (db.atEdition (article55.key `legalService) e).toOption
  let root ← (query s `legalService).toOption
  let actions ← read55 root [`legalService.serve,`legalService.join]
  let [first,second] := actions | none
  guard (first.position.kind == .duty && second.position.kind == .duty &&
    first.position.nominal.identity == some ⟨"cn.constitution.art55.obligation"⟩ &&
    first.position.holder.id == second.position.holder.id &&
    first.position.nominal.id == second.position.nominal.id)
  let [modifier] := first.position.modifiers | none
  guard (modifier.identity == some ⟨"cn.constitution.art55.honorable"⟩)
  let membership ← (first.qualifiedHolder event55 person55).toOption
  let demands ← actions.mapM fun a => do
    let obj ← a.object
    let target ← (← obj.nominalHead.toOption).objectId.toOption
    (a.statutoryConduct event55 person55 provision55 target).toOption
  guard (membership.role == .membership person55 country55 citizen55 &&
    demands.map (·.applicability.role) == servicePairs.map (fun (a,t) =>
      .applicability statute55 (some (.pinned provision55)) a person55 t) &&
    demands.map (·.performance.role) == servicePairs.map (fun (a,t) =>
      .statutoryPerformance statute55 provision55 person55 a t))
  guard (demands.all fun d => d.authority.role == match d.applicability.role with
    | .applicability law (some (.pinned rule)) _ _ target => .statutoryBasis law rule target
    | _ => .state other55 other55)
  guard (servicePairs.all fun pair => states55.all fun member => states55.all fun basis => states55.all fun fact =>
    let facts : Observations ObjectId := (membership,member) :: demands.flatMap (fun d =>
      let chosen := d.applicability.role == .applicability statute55 (some (.pinned provision55)) pair.1 person55 pair.2
      [(d.authority,.established),(d.applicability,if chosen then basis else .undetermined),
        (d.performance,if chosen then fact else .undetermined)])
    actions.all (fun a => (a.holderEligibility root event55 person55 .established facts).toOption == some member) &&
    (demands.zip servicePairs).all (fun (d,p) =>
      let due := member.and (if p == pair then basis else .undetermined)
      let r := d.evaluate member facts
      r.eligible == member && r.authority == .established &&
      r.applicability == (if p == pair then basis else .undetermined) &&
      r.performance == (if p == pair then fact else .undetermined) &&
      (Observation.fulfillment r.eligible (r.authority.and r.applicability) .established).2.2 == due &&
      r.fulfilled == due.and (if p == pair then fact else .undetermined)))
  guard (demands.zip servicePairs |>.all fun (d,pair) =>
    let good := [(d.authority,.established),(d.applicability,.established),(d.performance,.established)]
    let wrong :=
      [({d.applicability with instanceId := other55},{d.performance with instanceId := other55}),
       ({d.applicability with role := .applicability statute55 (some (.pinned provision55)) pair.1 other55 pair.2},
        {d.performance with role := .statutoryPerformance statute55 provision55 other55 pair.1 pair.2}),
       ({d.applicability with role := .applicability other55 (some (.pinned provision55)) pair.1 person55 pair.2},
        {d.performance with role := .statutoryPerformance other55 provision55 person55 pair.1 pair.2})] ++
      ([{provision55 with article := .ordinary 2},{provision55 with law := .registered "another.statute"},
        {provision55 with edition := "another.edition"}].map fun q =>
        ({d.applicability with role := .applicability statute55 (some (.pinned q)) pair.1 person55 pair.2},
         {d.performance with role := .statutoryPerformance statute55 q person55 pair.1 pair.2}))
    (d.evaluate .established good).fulfilled == .established &&
    (d.evaluate .established [(d.applicability,.established),(d.performance,.established)]).fulfilled == .undetermined &&
    wrong.all (fun (a,b) =>
      let wrongApplicability := d.evaluate .established
        [(d.authority,.established),(a,.established),(d.performance,.established)]
      let wrongPerformance := d.evaluate .established
        [(d.authority,.established),(d.applicability,.established),(b,.established)]
      wrongApplicability.applicability == .undetermined &&
      wrongApplicability.performance == .established &&
      (Observation.fulfillment wrongApplicability.eligible
        (wrongApplicability.authority.and wrongApplicability.applicability) .established).2.2 == .undetermined &&
      wrongApplicability.fulfilled == .undetermined &&
      wrongPerformance.applicability == .established &&
      wrongPerformance.performance == .undetermined &&
      wrongPerformance.fulfilled == .undetermined))
  return true

#guard national55.map (fun r => (r.kind,r.who,r.what)) ==
  [(NKind.duty,"中华人民共和国每一个公民","保卫祖国、抵抗侵略"),
   (NKind.duty,"中华人民共和国公民","依照法律服兵役和参加民兵组织")]
#guard History.supportedEditions.all fun e => defense55 e == some true
#guard History.supportedEditions.all fun e => service55 e == some true
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article55] article55 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    if site.source.provision.paragraph == "1" then
      parts.contains ["保卫祖国、抵抗侵略","是中华人民共和国每一个公民的神圣职责","。"] &&
      parts.contains ["保卫祖国","、","抵抗侵略"] && parts.contains ["保卫","祖国"] &&
      parts.contains ["抵抗","侵略"] && parts.contains ["每一个","公民"] &&
      parts.contains ["中华人民共和国每一个公民的","神圣职责"]
    else
      parts.contains ["依照法律服兵役和参加民兵组织","是中华人民共和国公民的光荣义务","。"] &&
      parts.contains ["依照法律","服兵役和参加民兵组织"] &&
      parts.contains ["服兵役","和","参加民兵组织"] && parts.contains ["服","兵役"] &&
      parts.contains ["参加","民兵组织"] && parts.contains ["中华人民共和国公民的","光荣义务"]
)).isSome

end CheckSelected55
CNLAW-END-TESTS -/
