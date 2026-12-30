import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：妇女平等、同工同酬及干部培养选拔

第一款的平等覆盖所列生活领域，其他方面须有适用依据。第二款分别
规定保护、同工同酬和干部培养选拔；同工是工酬比较的条件，不是其他
平等权利或措施的条件。个案不从相同岗位名称自动判断同工或同酬。
-/
namespace CnLaw.Semantics.Constitution.EqualRights
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel










formalized_article article48
  retained_from .enacted1982
  where
  | S equalLifeRights source 48 "1" model equalityRule
    -- AI 层级原文：句子｜中华人民共和国妇女在政治的、经济的、文化的、社会的和家庭的生活等各方面享有同男子平等的权利。
    | NOUN .nsubj condition women  -- AI 层级原文：名词短语｜中华人民共和国妇女
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "第一款所述范围，不把就业作为一般资格条件。" }
      | NOUN "妇女" export_term womenTerm =>
          model women : ObjectId := ⟨"cn.constitution.art48.women"⟩ =>
            { explanation := "本款平等权主体，不能用干部或在职工人范围替代。" }
    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在政治的、经济的、文化的、社会的和家庭的生活等各方面
      | ADP "在", { explanation := "引出适用方面。", value := .term equalLifeRights.dimensions }
      | NOUN .obl as aspectRange  -- AI 层级原文：名词短语｜政治的、经济的、文化的、社会的和家庭的生活等各方面
        | NOUN .nmod  -- AI 层级原文：名词短语｜政治的、经济的、文化的、社会的和家庭的生活
          | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜政治的、经济的、文化的、社会的和家庭的
            | NOUN  -- AI 层级原文：名词短语·修饰｜政治的
              | NOUN "政治" =>
                  model political : ObjectId := ⟨"cn.constitution.art48.political"⟩ =>
                    { explanation := "政治生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "政治修饰生活。", value := .term equalLifeRights.political }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜经济的
              | NOUN "经济" =>
                  model economic : ObjectId := ⟨"cn.constitution.art48.economic"⟩ =>
                    { explanation := "经济生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "经济修饰生活。", value := .term equalLifeRights.economic }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜文化的
              | NOUN "文化" =>
                  model cultural : ObjectId := ⟨"cn.constitution.art48.cultural"⟩ =>
                    { explanation := "文化生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "文化修饰生活。", value := .term equalLifeRights.cultural }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜社会的
              | NOUN "社会" =>
                  model social : ObjectId := ⟨"cn.constitution.art48.social"⟩ =>
                    { explanation := "社会生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "社会修饰生活。", value := .term equalLifeRights.social }
            | CCONJ "和", { explanation := "第五项与前四项并列。" }
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜家庭的
              | NOUN "家庭" =>
                  model family : ObjectId := ⟨"cn.constitution.art48.family"⟩ =>
                    { explanation := "家庭生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "家庭修饰生活。", value := .term equalLifeRights.family }
          | NOUN "生活" =>
              model life : ObjectId := ⟨"cn.constitution.art48.life"⟩ =>
                { explanation := "五项定语共用生活中心语。" }
        | PART "等" .det =>
            model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
              { explanation := "未列举的方面要另核依据。" }
        | NOUN  -- AI 层级原文：名词短语｜各方面
          | DET "各" .det =>
              model allAspects : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。" }
          | NOUN "方面" =>
              model dimensions : ObjectId := ⟨"cn.constitution.art48.dimensions"⟩ =>
                { explanation := "并列领域分别受保障，不限于经济生活。" }
    | VERB  -- AI 层级原文：动词短语｜享有同男子平等的权利
      | VERB "享有" =>
          model entitlement : NKind := .right =>
            { explanation := "确认本款权利，不推定具体待遇事实已经平等。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜同男子平等的权利
        | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜同男子平等的
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同男子
            | ADP "同", { explanation := "比较对象为男子。", value := .term equalLifeRights.men }
            | NOUN "男子" .obl =>
                model men : ObjectId := ⟨"cn.constitution.art48.men"⟩ =>
                  { explanation := "平等比较对象，不以个别男子的实际待遇直接代替法律标准。" }
          | ADJ "平等" =>
              model equality : ObjectId := ⟨"cn.constitution.art48.equality"⟩ =>
                { explanation := "确定权利的比较关系。" }
          | PART "的", { explanation := "平等修饰权利。", value := .term equalLifeRights.rights }
        | NOUN "权利" =>
            model rights : ObjectId := ⟨"cn.constitution.art48.rights"⟩ =>
              { explanation := "该权利涵盖各项列举生活领域。" }
    | PUNCT "。"
  | S stateEqualityMeasures source 48 "2"
    -- AI 层级原文：句子｜国家保护妇女的权利和利益，实行男女同工同酬，培养和选拔妇女干部。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护妇女的权利和利益，实行男女同工同酬，培养和选拔妇女干部
      | VERB as protectionRule  -- AI 层级原文：动词短语｜保护妇女的权利和利益
        | VERB "保护" => model protection : NKind := .duty => { explanation := "保护权利和利益为国家的单列职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜妇女的权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜妇女的
            | NOUN "妇女" =>
                use_term equalLifeRights.womenTerm as protectedWomen =>
                  { explanation := "保护对象与第一款权利主体相同。" }
            | PART "的" .case, { explanation := "权利和利益均属妇女。" }
            , { description := "共同归属修饰分别作用于权利与利益。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model womenRights : ObjectId := ⟨"cn.constitution.art48.womenRights"⟩ =>
                  { explanation := "权利与利益并列。" }
            | CCONJ "和", { explanation := "两类保护对象。" }
            | NOUN "利益" .conj =>
                model womenInterests : ObjectId := ⟨"cn.constitution.art48.womenInterests"⟩ =>
                  { explanation := "利益不能被权利范围吞并。" }
      | PUNCT "，"
      | VERB .conj as equalPayRule  -- AI 层级原文：动词短语｜实行男女同工同酬
        | VERB "实行" =>
            model implementPay : NKind := .duty =>
              { explanation := "国家实行同工同酬。其适用与个案是否真的同酬分别判断。" }
        | S .ccomp as compensationComparison  -- AI 层级原文：从句｜男女同工同酬
          | NOUN .nsubj as comparators  -- AI 层级原文：名词短语｜男女
            | NOUN "男" => model maleComparator := equalLifeRights.men => { explanation := "本次对照的男子。" }
            | NOUN "女" .conj => model femaleComparator := equalLifeRights.women => { explanation := "本次对照的妇女。" }
          | VERB export_term equalWorkPayTerm  -- AI 层级原文：动词短语｜同工同酬
            | VERB .adjunction .advcl as workComparison condition  -- AI 层级原文：动词短语｜同工
              | ADJ "同" =>
                  model sameWork : ObjectId := ⟨"cn.constitution.art48.sameWork"⟩ =>
                    { explanation := "所比较的实际工作是否相同，不能仅据岗位名称。" }
              | NOUN "工" .obj => model work := laborRights.labor => { explanation := "工作证据与同一对照双方对应。" }
              , { description := "同工限定同酬的适用范围。" }
            | VERB  -- AI 层级原文：动词短语｜同酬
              | ADJ "同" =>
                  model samePay : ObjectId := ⟨"cn.constitution.art48.samePay"⟩ =>
                    { explanation := "同酬是应达到的结果；报酬无证不能推出相等。" }
              | NOUN "酬" .obj =>
                  model pay := employmentMeasures.remuneration =>
                    { explanation := "报酬与同一对照范围对应。" }
      | PUNCT "，"
      | VERB .conj as cadreRule model cadreDuty : NKind := .duty  -- AI 层级原文：动词短语｜培养和选拔妇女干部
        | VERB  -- AI 层级原文：动词短语｜培养和选拔
          | VERB "培养" =>
              model training : ObjectId := ⟨"cn.constitution.art48.training"⟩ =>
                { explanation := "培养与选拔分别是国家措施。" }
          | CCONJ "和", { explanation := "培养、选拔并列。" }
          | VERB "选拔" .conj =>
              model selection : ObjectId := ⟨"cn.constitution.art48.selection"⟩ =>
                { explanation := "选拔不等于任何特定人自动任职。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜妇女干部
          | NOUN "妇女" .compound =>
              use_term equalLifeRights.womenTerm as cadreWomen =>
                { explanation := "与第一款妇女概念相同；这里限定干部。" }
          | NOUN "干部" =>
              model cadres : ObjectId := ⟨"cn.constitution.art48.cadres"⟩ =>
                { explanation := "培养和选拔共享妇女干部对象。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EqualRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Comparison
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«048-EqualRights»
import CnLawNational.N.Constitution.S001.Part001
namespace StaticEqualRights48
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.LaborAndEmployment CnLaw.Semantics.Constitution.EqualRights
open CnLaw.Semantics.Constitution.Tests.Sources
private def inputs := [article1,article4,article42,article48]
private def id48 (n : String) : ObjectId := ⟨"cn.constitution.art48." ++ n⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def states := [FactStatus.established,.negated,.undetermined]
private def sites := (HistoricalCorpus.checkedSites inputs article48).getD []
private def national := CnLawNational.N.Constitution.S001.i_111.rules ++ CnLawNational.N.Constitution.S001.i_112.rules
#guard sites.length == 12
#guard (sites.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites.map (·.source.quotation)).eraseDups == national.map (·.quote)
private def areas := [id48 "political",id48 "economic",id48 "cultural",id48 "social",id48 "family"]
private structure EqualPayKey where
  atTime : Nat
  woman : ObjectId
  man : ObjectId
  workComparison : ObjectId
  payComparison : ObjectId
  deriving DecidableEq
private def pair : EqualPayKey := ⟨0,⟨"woman"⟩,⟨"man"⟩,⟨"work-pair"⟩,⟨"pay-pair"⟩⟩
private def comparison48 (edition : Edition) (k : EqualPayKey) : Option (ComparisonDemand EqualPayKey) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `stateEqualityMeasures) edition).toOption
  let gov ← (query s `stateEqualityMeasures.implementPay).toOption
  let frame ← gov.cursor.comparisonFrame.toOption
  let work ← (query s `stateEqualityMeasures.work).toOption
  let pay ← (query s `stateEqualityMeasures.pay).toOption
  guard (frame.requirement.predicate.identity == some (id48 "sameWork") && frame.result.predicate.identity == some (id48 "samePay") &&
    frame.requirement.object.any (·.id == work.id) && frame.result.object.any (·.id == pay.id) &&
    frame.comparators.map (·.identity) == [some (id48 "men"),some (id48 "women")] &&
    work.cursor.objectId.toOption == some (⟨"cn.constitution.art42.labor"⟩ : ObjectId) &&
    pay.cursor.objectId.toOption == some (⟨"cn.constitution.art42.remuneration"⟩ : ObjectId))
  (frame.demands k (fun category => if category.identity == id48 "women" then some k.woman else if category.identity == id48 "men" then some k.man else none)).toOption
private def comparisonFacts (d : ComparisonDemand EqualPayKey) (roles : ObjectId → FactStatus) (work pay : FactStatus) : Option (Observations EqualPayKey) := do
  let facts ← d.categories.mapM fun key => do
    let .qualifiedMembership _ category _ := key.role | none
    return (key,roles category.identity)
  return facts ++ [(d.requirement,work),(d.result,pay)]
private def comparisonRows (k : EqualPayKey) (roles : ObjectId → FactStatus) (work pay : FactStatus) (freshPremises : Bool) : Option (FactStatus × FactStatus) := do
  let d ← comparison48 .enacted1982 k
  let recorded ← comparison48 .enacted1982 pair
  let facts ← comparisonFacts (if freshPremises then d else recorded) roles work pay
  let observations := if freshPremises then facts.filter (fun row => row.1 != d.result) ++ [(recorded.result,pay)] else facts
  let report := d.assess state .established observations
  return (report.applicability,report.breach)
private def payAssessment (k : EqualPayKey) (work pay : FactStatus) := comparisonRows k (fun _ => .established) work pay true
private def comparisonRoles (woman man : FactStatus) := comparisonRows pair (fun id => if id == id48 "women" then woman else if id == id48 "men" then man else .negated) .established .negated true
#guard History.supportedEditions.all fun e => (comparison48 e pair).isSome
#guard (show Option Bool from do
  let d ← comparison48 .enacted1982 pair
  let .comparisonObservation source := d.requirement.role | none
  let wrong := {d.requirement with role := .comparisonObservation {source with predicate := {source.predicate with identity := some source.object.identity}, object := {source.object with identity := (id48 "sameWork")}}}
  let facts := d.categories.map (fun k => (k,FactStatus.established)) ++ [(wrong,.established),(d.result,.negated)]
  let report := d.assess state .established facts
  return report.applicability == .undetermined && report.breach == .undetermined).getD false
#guard payAssessment pair .established .negated == some (.established,.established)
#guard payAssessment pair .established .established == some (.established,.negated)
#guard payAssessment pair .established .undetermined == some (.established,.undetermined)
#guard payAssessment pair .negated .negated == some (.negated,.negated)
#guard payAssessment pair .undetermined .negated == some (.undetermined,.undetermined)
#guard payAssessment {pair with payComparison := ⟨"other-pay"⟩} .established .negated == some (.established,.undetermined)
#guard payAssessment {pair with woman := ⟨"other-worker"⟩} .established .negated == some (.established,.undetermined)
#guard payAssessment {pair with atTime := 1} .established .negated == some (.established,.undetermined)
#guard states.all fun w => states.all fun m => comparisonRoles w m == some (w.and m,w.and m)
#guard states.all fun man => states.all fun woman => states.all fun work =>
  (comparisonRows pair (fun role => if role == id48 "men" then man else if role == id48 "women" then woman else .undetermined) work .negated true).map Prod.fst == some ((man.and woman).and work)
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `stateEqualityMeasures) .enacted1982).toOption
  let root ← (query s `stateEqualityMeasures.equalPayRule).toOption
  let (plan,locations) ← root.conditionInputs.toOption
  let work ← (query s `stateEqualityMeasures.workComparison).toOption
  let [location] := locations | none
  guard (plan.inputs == [`stateEqualityMeasures.workComparison] && location.name == `stateEqualityMeasures.workComparison &&
    location.owner.id == work.id && location.binding.id == work.id)
  return [`stateEqualityMeasures.protectionRule,`stateEqualityMeasures.cadreRule].all (fun name => (query s name).toOption.any fun h => match interpret h with | .error .missingRoot => true | _ => false)).getD false
private def comparisonRead (k : EqualPayKey) (woman man work pay : FactStatus) :=
  if k.woman == k.man then some (FactStatus.undetermined,FactStatus.undetermined) else
    comparisonRows k (fun c => if c == id48 "women" then woman else if c == id48 "men" then man else .undetermined) work pay false
#guard states.all fun w => states.all fun m => states.all fun job => states.all fun wages =>
  let applies := (w.and m).and job
  comparisonRead pair w m job wages == some (applies,applies.and wages.not)
#guard [{pair with atTime := 1},{pair with workComparison := pair.payComparison},{pair with payComparison := pair.workComparison}].all fun other =>
  comparisonRead other .established .established .established .negated == some (.undetermined,.undetermined)
#guard [{pair with woman := pair.man},{pair with man := pair.woman}].all fun invalid =>
  comparisonRead invalid .established .established .established .negated == some (.undetermined,.undetermined) &&
    (comparison48 .enacted1982 invalid).isNone
private def equality48 (domain person event : ObjectId) (scope membership extra actual : FactStatus) : Option (FactStatus × FactStatus) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `equalLifeRights) .enacted1982).toOption
  let verb ← (query s `equalLifeRights.entitlement).toOption
  let p ← verb.cursor.predication.toOption
  let frame ← p.scopedNominalComparison.toOption
  guard (frame.fields.map (·.identity) == areas && frame.range.identity == id48 "dimensions" && frame.extent == .nonExhaustive &&
    frame.head.identity == id48 "rights" && frame.reference.identity == id48 "men" && frame.relation.identity == id48 "equality" &&
    frame.holder.identity == id48 "women" && frame.holderQualifications.map (·.member.identity) == [state])
  let demand := frame.demands event person domain
  let facts := [(demand.membership,membership)] ++ (demand.inclusion.toList.map (fun k => (k,extra))) ++
    (if event == pair.workComparison && person == pair.woman then [(demand.observation,actual)] else [])
  return demand.assess scope facts
#guard areas.all fun domain => equality48 domain pair.woman pair.workComparison .established .established .negated .undetermined == some (.established,.undetermined)
#guard equality48 ⟨"other"⟩ pair.woman pair.workComparison .established .established .undetermined .undetermined == some (.undetermined,.undetermined)
#guard equality48 ⟨"other"⟩ pair.woman pair.workComparison .established .established .negated .undetermined == some (.negated,.undetermined)
#guard equality48 ⟨"other"⟩ pair.woman pair.workComparison .established .established .established .undetermined == some (.established,.undetermined)
#guard areas.all fun domain => states.all fun actual => equality48 domain pair.woman pair.workComparison .established .established .negated actual == some (.established,actual)
#guard equality48 (id48 "political") pair.woman pair.payComparison .established .established .negated .established == some (.established,.undetermined)
#guard equality48 (id48 "political") pair.man pair.workComparison .established .negated .negated .established == some (.negated,.undetermined)
private def measures48 (e : Edition) (name : Lean.Name) (a b : FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `stateEqualityMeasures) e).toOption
  let duty ← (query s `stateEqualityMeasures.cadreDuty).toOption
  let actions := if name == `protection then [`stateEqualityMeasures.protection] else [`stateEqualityMeasures.training,`stateEqualityMeasures.selection]
  let groups ← actions.mapM fun key => do
    let lexical ← (query s key).toOption
    let p ← lexical.cursor.predication.toOption
    guard (p.modality == some .duty && (name == `protection ||
      (lexical.cursor.modality.isNone && p.modal.any (·.id == duty.id))))
    let demands ← (p.participationDemands (0 : Nat)).toOption
    demands.mapM fun d => do
      let .participation actual := d.role | none
      guard (actual.subject.identity == .object state && actual.qualifiers.map (·.identity) == [id48 "women"] &&
        (name == `protection || actual.target.identity == id48 "cadres"))
      let member ← if name == `protection then some actual.target.identity else actual.predicate.identity
      let value := if [id48 "womenRights",id48 "training"].contains member then a else b
      let report ← d.participationReport .established [(d,value)]
      guard (report.applicability == .established)
      return (member,report.observed)
  return groups.flatten
#guard History.supportedEditions.all fun e => (measures48 e `protection .established .established).any (fun rows => rows.map Prod.fst == [id48 "womenRights",id48 "womenInterests"])
#guard History.supportedEditions.all fun e => (measures48 e `cadre .established .established).any (fun rows => rows.map Prod.fst == [id48 "training",id48 "selection"])
#guard states.all fun a => states.all fun b => measures48 .enacted1982 `protection a b == some [(id48 "womenRights",a),(id48 "womenInterests",b)] && measures48 .enacted1982 `cadre a b == some [(id48 "training",a),(id48 "selection",b)]
#guard (id48 "womenRights") != id48 "womenInterests" && id48 "training" != id48 "selection"
#guard (id48 "women") != id48 "men"
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let first ← (db.atEdition (article48.key `equalLifeRights) .enacted1982).toOption
  let second ← (db.atEdition (article48.key `stateEqualityMeasures) .enacted1982).toOption
  let a ← (query first `equalLifeRights.entitlement).toOption
  let b ← (query second `stateEqualityMeasures.protection).toOption
  let c ← (query second `stateEqualityMeasures.implementPay).toOption
  let d ← (query second `stateEqualityMeasures.cadreDuty).toOption
  return national.map (·.kind) == [← a.cursor.modality,← b.cursor.modality] && c.cursor.modality == some .duty && d.cursor.modality == some .duty).getD false
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `equalLifeRights) .enacted1982).toOption
  let term ← (s.term `equalLifeRights.womenTerm).toOption
  return term.spelling == "妇女").getD false
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key `stateEqualityMeasures) .enacted1982).toOption
  let term ← (s.term `stateEqualityMeasures.equalWorkPayTerm).toOption
  return term.spelling == "同工同酬").getD false
private def mutations (owner field : Lean.Name) (change : Row Label Bindings → Row Label Bindings) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article48.key owner) .enacted1982).toOption
  let hit ← (query s field).toOption
  let changedId := if field == `equalLifeRights.men then (hit.cursor.parent?.map (·.id)).getD hit.id else hit.id
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == changedId then change row else row
  let cert ← certify changed
  return cert.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false
#guard mutations `equalLifeRights `equalLifeRights.allAspects (fun row => {row with value := row.value.map (List.map fun b => {b with meaning := some (.quantifier .existential)})})
#guard mutations `equalLifeRights `equalLifeRights.men (fun row => {row with grammar := {row.grammar with dependency := some .advmod}})
#guard mutations `stateEqualityMeasures `stateEqualityMeasures.work (fun row => {row with grammar := {row.grammar with dependency := some .advmod}})
#guard mutations `stateEqualityMeasures `stateEqualityMeasures.workComparison (fun row => {row with input := none})
-- Authenticity and the interpretation of an independently selected malformed
-- tree are distinct tests. This new fixture-only archive registers the changed
-- tree, with the same independent published quotation, as its own record.
-- It never passes a changed row list off as the original selected tree.
private def malformedSelected48 (owner field : Lean.Name)
    (change : Row Label Bindings → Row Label Bindings)
    (check : ∀ {db : Registry Edition} {key : ProvisionId}, Selected db key → Bool) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let original ← (db.atEdition (article48.key owner) .enacted1982).toOption
  let fieldHit ← (query original field).toOption
  let changedId := if field == `equalLifeRights.men then (fieldHit.cursor.parent?.map (·.id)).getD fieldHit.id else fieldHit.id
  let changed := original.record.tree.rows.zipIdx.map fun (row,i) => if i == changedId then change row else row
  let tree ← certify changed
  guard (tree.index.text == original.record.tree.index.text && changed != original.record.tree.rows &&
    !validate original original.record.site changed)
  let originalKey := article48.key owner
  let modified (k : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if k == originalKey && e == .enacted1982 then .ok ⟨original.record.site,tree⟩
    else db.record k e
  let archive : Registry Edition := {db with record := modified}
  let selected ← (CnLaw.Syntax.Static.select archive (article48.key owner) (.unique .enacted1982 original.ref)).toOption
  guard (validate selected original.record.site changed)
  return check selected).getD false

private def rejectsScopedComparison48 {db : Registry Edition} {key : ProvisionId}
    (selected : Selected db key) : Bool := (show Option Bool from do
  let head ← (query selected `equalLifeRights.entitlement).toOption
  let actual ← head.cursor.predication.toOption
  return actual.scopedNominalComparison.toOption.isNone).getD false
#guard malformedSelected48 `equalLifeRights `equalLifeRights.allAspects
  (fun row => {row with value := row.value.map (List.map fun b => {b with meaning := some (.quantifier .existential)})}) rejectsScopedComparison48
#guard malformedSelected48 `equalLifeRights `equalLifeRights.men
  (fun row => {row with grammar := {row.grammar with dependency := some .advmod}}) rejectsScopedComparison48

private def rejectsConditionalComparison48 {db : Registry Edition} {key : ProvisionId}
    (selected : Selected db key) : Bool := (show Option Bool from do
  let head ← (query selected `stateEqualityMeasures.implementPay).toOption
  return head.cursor.comparisonFrame.toOption.isNone).getD false
#guard malformedSelected48 `stateEqualityMeasures `stateEqualityMeasures.work
  (fun row => {row with grammar := {row.grammar with dependency := some .advmod}})
  (fun selected => rejectsConditionalComparison48 selected && (show Option Bool from do
    let localHit ← (query selected `stateEqualityMeasures.workComparison).toOption
    match localHit.cursor.conditionalPredications with
    | .error _ => some true
    | .ok [p] => some (p.object.isNone && (p.observationDemand pair).toOption.isNone)
    | .ok _ => some false).getD false)
-- Keep the condition input intact while moving its host to a wrong role.
-- Dropping the input alone is already tested by mutations, but is not this
-- malformed attachment case from the original test.
#guard malformedSelected48 `stateEqualityMeasures `stateEqualityMeasures.workComparison
  (fun row => {row with grammar := {row.grammar with dependency := some .obj}}) rejectsConditionalComparison48

-- On a valid selected frame, evidence about the result's actual occurrence
-- cannot stand in for the condition, even if the semantic IDs are copied.
#guard (show Option Bool from do
  let d ← comparison48 .enacted1982 pair
  let wrong := {d.requirement with occurrence := d.result.occurrence}
  let observations := d.categories.map (fun k => (k,.established)) ++ [(wrong,.established),(d.result,.negated)]
  let report := d.assess state .established observations
  return d.requirement.occurrence != d.result.occurrence && d.requirement.read observations == .undetermined &&
    report.applicability == .undetermined && report.breach == .undetermined).getD false

#print axioms ComparisonDemand.assess
#print axioms comparisonRead

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article48 (fun site index =>
  if site.source.provision.paragraph == "1" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun life =>
      geo.text life == "政治的、经济的、文化的、社会的和家庭的生活" &&
      ["政治的", "经济的", "文化的", "社会的", "家庭的"].all (fun topic =>
        geo.positions.any (fun scope =>
          geo.text scope == topic && scope.parent.isSome &&
          scope.first ≥ life.first && scope.stop ≤ life.stop))
  else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article48 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    let p := site.source.provision
    if p.paragraph == "1" then
      parts.contains ["政治的、经济的、文化的、社会的和家庭的", "生活"] &&
      parts.contains ["政治的", "、", "经济的", "、", "文化的", "、", "社会的", "和", "家庭的"] &&
      parts.contains ["同男子", "平等", "的"]
    else parts.contains ["保护妇女的权利和利益", "，", "实行男女同工同酬", "，", "培养和选拔妇女干部"] &&
      parts.contains ["妇女的", "权利和利益"] && parts.contains ["同工", "同酬"] &&
      parts.contains ["培养和选拔", "妇女干部"]
)).isSome
end StaticEqualRights48
CNLAW-END-TESTS -/
