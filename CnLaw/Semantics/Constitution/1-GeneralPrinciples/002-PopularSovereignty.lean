import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel



/-! ## 第2条：人民主权、国家权力机关与依法管理事务

三款各保留原句及句法层级。第一款说明国家权力的来源；第二款列出人民行使
国家权力的机关；第三款的「依照法律规定」「通过各种途径和形式」共同限定
三项管理。权力来源、行使机关与个案授权分开：本条不单独认定具体职权、程序或诉权。 -/

formalized_article article2
  retained_from .enacted1982
  where
  | S popularSovereignty source 2 "1"
    | NOUN
      | NOUN .adjunction
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm as state =>
                  { explanation := "复用第一条对中华人民共和国的组织标识；这里只标识权力归属所系的国家。"
                    scopeFacets := [⟨"主体", "只标识同一国家，不另认定成立、存续或其具体职权。"⟩] }
        | PART "的"
      | NOUN export_term allPowerTerm
        | DET "一切" =>
            model quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "「一切」限定权力归属的全称范围，不是逐项列举具体职权。"
                scopeFacets := [⟨"量化", "覆盖本款所称的一切权力；不表示每个公民逐一享有全部具体职权。"⟩] }
        | NOUN "权力" =>
            model power : CnLaw.Objects.ObjectId :=
              ⟨"cn.constitution.allPower"⟩ =>
                { explanation := "「一切权力」是本款归属原则的对象总体，不列举某一项具体职权。"
                  scopeFacets := [⟨"对象范围", "具体机关如何取得并行使职权，须依宪法其他条文及法律另核。"⟩] }
    | VERB model modality : CnLaw.NKind := .purpose
      | VERB "属于" =>
          model relation : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.art2.belongsToPeople"⟩ =>
              { explanation := "「属于」表示国家权力归属人民这一宪法来源关系，不直接授予个案请求权。"
                scopeFacets := [⟨"规范性质", "权力归属的宪法原则；不等同于具体机关职权、具体诉权或可强制执行规则。"⟩] }
      | NOUN "人民" export_term peopleTerm =>
          model holder : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.people"⟩ =>
              { explanation := "「人民」是本款权力归属的主体，不是单个公民、组织或某个具体机关。"
                scopeFacets := [⟨"主体范围", "作为整体政治主体使用；成员、代表和行使程序不在本款展开。"⟩] }
      , { description := "「属于」连接一切权力与归属主体人民，说明权力来源原则。" }
    | PUNCT "。"

  | S powerOrgans source 2 "2"
    | NOUN .nsubj as exercise
      , { description := "「人民行使国家权力的」限定中心词「机关」；「人民」是行使的主语，「国家权力」是行使的对象。" }
      | VERB .adjunction .acl
        | NOUN "人民" .nsubj =>
            use_term popularSovereignty.peopleTerm as actor =>
                { explanation := "本款「人民」沿用前款同一政治主体身份，不另设人民或公民名单。"
                  scopeFacets := [⟨"主体范围", "与第一款同一人民；本款不由此认定具体个人或组织可直接行使国家权力。"⟩] }
        | VERB "行使" =>
            model action : CnLaw.Objects.ObjectId :=
              ⟨"cn.constitution.art2.exerciseStatePower"⟩ =>
                { explanation := "「行使」在本款指通过机关行使国家权力，与第三款一般管理公共事务的动作分开。"
                  scopeFacets := [⟨"动作范围", "只界定本款所称的权力行使关系，不单独证明具体权限或程序。"⟩] }
        | NOUN .obj export_term statePowerTerm
          | NOUN "国家" .compound =>
              model powerState := stateNature.subject =>
                { explanation := "国家限定权力的归属范围，不是本款行使动作的主体。" }
          | NOUN "权力" =>
              model statePower : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.statePower"⟩ =>
                  { explanation := "「国家权力」是本款行使关系的对象，区别于前款概括的「一切权力」。"
                    scopeFacets := [⟨"对象范围", "本款说明其行使机关，不另列举权力的具体内容或配置。"⟩] }
        | PART "的"
      | NOUN "机关" =>
          model organKind : CnLaw.Objects.ObjectId :=
            ⟨"cn.constitution.statePowerOrgan"⟩ =>
              { explanation := "「机关」是中心词；本款以右侧的全国人大和地方各级人大限定其外延。"
                scopeFacets := [⟨"类别限定", "本款只处理国家权力机关这一类别，不把其他国家机关或社会组织纳入。"⟩] }
    | VERB "是" =>
        model identification : NKind := .definition =>
          { explanation := "列明两类行使机关，不授予个案权限。" }
    | NOUN .obj as organs
      | PROPN "全国人民代表大会" export_term npcTerm =>
          model npc : CnLaw.Objects.ObjectId :=
            ⟨"cn-npc"⟩ =>
            { explanation := "全国人民代表大会是具名中央机关；「全国人民代表大会」沿用既有机关身份。"
              scopeFacets := [⟨"机关身份", "只引用既有机关标识，不在此核查某一届组成或现实记录。"⟩] }
      | CCONJ "和"
      | NOUN .conj export_term localCongressTerm model localCongress : CnLaw.Objects.ObjectRef :=
          (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩)
        | NOUN .adjunction export_term localLevelsTerm
          | NOUN "地方" export_term localLevelTerm =>
              model localLevel : CnLaw.Objects.ObjectId := ⟨"cn.constitution.localLevel"⟩ =>
                { explanation := "相对于中央的地方层级；本节点不指一个具名地区，也不枚举具体行政层级。" }
          | NOUN
            | DET "各" =>
                model levelQuantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "覆盖相关的各个层级，不由这个量词枚举层级。" }
            | NOUN "级" =>
                model level : ObjectId := ⟨"cn.constitution.art2.organLevel"⟩ =>
                  { explanation := "层级是范围的一部分；不凭该词枚举具体辖级。" }
          , { description := "以地方为范围，覆盖被修饰的机关实际具有的各个层级；不固定为人大的层级清单。" }
        | NOUN "人民代表大会" =>
            model localCongressHead : ObjectId := ⟨"prc.local_people_congress"⟩ =>
              { explanation := "中心词为人大，地方各级限定类别，不指某一现实机关。" }
        , { description := "地方各级限定机关类别，不指一个具名机关。" }
      , { description := "「是」界定机关范围。两类人大同为人民行使国家权力的机关，不据此断定个案发生或合法。" }
    | PUNCT "。"

  | S publicManagement source 2 "3"
    | NOUN "人民" .nsubj =>
        use_term popularSovereignty.peopleTerm as actor =>
            {
              scopeFacets := [⟨"主体范围", "与第一款同一人民；本款不把它缩减为任何单一机关或个人。"⟩] }
    | VERB model management := NKind.right
      | ADP .adjunction .obl condition legalBasis
        , { description := "以法律规定为依据。", adjunctDistribution := .distributive }
        | ADP "依照" , { explanation := "引出三个管理分支共同适用的法律依据。具体适用方式须另有解释依据，不由「依照」推定类推或授权。" }
        | NOUN .obl
          | NOUN "法律" .compound =>
              model statute : ObjectId := ⟨"cn.constitution.art2.statute"⟩ =>
                { explanation := "法律限定具体规定的来源，不把任意文件作为法律。" }
          | NOUN "规定" =>
              model legalBasis : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.art2.legalBasis"⟩ =>
                  { explanation := "此处按名词性「规定」理解。「法律规定了什么」也可能省略宾语，具体依据与程序须另查适用法律。"
                    scopeFacets := [⟨"适用条件", "人民管理事务须依照法律规定，不能由本句直接推出无法律依据的授权或权利。"⟩] }
      | PUNCT "，" .punct
      | ADP .adjunction .obl condition channels
        , { description := "说明管理采用的途径和形式。", adjunctDistribution := .distributive }
        | ADP "通过" , { explanation := "引出管理活动的实际途径和形式，不把原文的开放范围当成已给证据。" }
        | NOUN .obl
          , { description := "「各种」限定并列的「途径和形式」；该短语整体是「通过」的宾语。" }
          | DET "各种" =>
              model openMeansScope : ObjectId := ⟨"cn.constitution.art2.openMeansScope"⟩ =>
                { explanation := "「各种」未穷举途径和形式。核查具体管理行为时，法律依据须适用于所采用的方式。" }
          | NOUN
            | NOUN "途径" =>
                model channel : ObjectId := ⟨"cn.constitution.art2.channel"⟩ =>
                  { explanation := "表示人民参与管理的途径，不替代法律依据。" }
            | CCONJ "和"
            | NOUN "形式" .conj =>
                model channels : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.channelsAndForms"⟩ =>
                    { explanation := "「各种途径和形式」是开放的方式限定，不是一份穷尽清单，也不豁免「依照法律规定」。"
                      scopeFacets := [⟨"开放范围", "没有在宪法本款中固定渠道、组织或程序的名单；具体形式由法律规定及个案事实另核。"⟩] }
      | PUNCT "，" .punct
      | VERB as actions
        | VERB
          | VERB "管理" =>
              model action : CnLaw.Objects.ObjectId :=
                ⟨"cn.constitution.art2.managePublicAffairs"⟩ =>
                  { explanation := "「管理」在本款是一般公共事务参与和管理，不等同于第二款通过国家权力机关行使国家权力。"
                    scopeFacets := [⟨"动作范围", "本词本身不授予具体职权。"⟩] }
          | NOUN .obj
            , { description := "「国家」限定「事务」；本短语是第一次「管理」的宾语。" }
            | NOUN "国家" .compound =>
                model stateDomain := stateNature.subject =>
                  { explanation := "限定国家事务是国家层面的管理对象，不指行使者。" }
            | NOUN "事务" =>
                model stateAffairs : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.stateAffairs"⟩ =>
                    { explanation := "「国家事务」是本款第一项管理对象类别，不自行列举具体事项。"
                      scopeFacets := [⟨"事项范围", "具体哪些事项属于国家事务，须依相应法律和实际职权另核。"⟩] }
        | PUNCT "，"
        | VERB .conj
          | VERB "管理" => model manageEconomy := publicManagement.action
          | NOUN .obj export_term economyAffairs ["经济", "事业"] export_term culturalAffairs ["文化", "事业"]
            , { description := "「经济」和「文化」并列，不互相替代，共用「事业」这一词叶。" }
            | NOUN .adjunction as domains
              | NOUN "经济" =>
                  model economyFacet : ObjectId := ⟨"cn.constitution.art2.economicAffairsFacet"⟩ =>
                    { explanation := "有别于文化方面，共用事业的中心词。" }
              | CCONJ "和"
              | NOUN "文化" .conj =>
                  model cultureFacet : ObjectId := ⟨"cn.constitution.art2.culturalAffairsFacet"⟩ =>
                    { explanation := "有别于经济方面，共用事业的中心词。" }
            | NOUN "事业" =>
                model economyCulture : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.economyCultureAffairs"⟩ =>
                    { explanation := "「经济和文化事业」是本款第二项管理对象类别，不能读成经济权或文化权已获直接授权。"
                      scopeFacets := [⟨"事项范围", "包含经济事业和文化事业两类；具体边界和法定程序另核。"⟩] }
        | PUNCT "，"
        | VERB .conj
          | VERB "管理" => model manageSociety := publicManagement.action
          | NOUN .obj
            , { description := "「社会事务」是本款第三项管理对象，与「国家事务」「经济和文化事业」并列。" }
            | NOUN "社会" .compound =>
                model socialFacet : ObjectId := ⟨"cn.constitution.art2.socialAffairsFacet"⟩ =>
                  { explanation := "限制社会事务范围，不将社会与国家机关混同。" }
            | NOUN "事务" =>
                model socialAffairs : CnLaw.Objects.ObjectId :=
                  ⟨"cn.constitution.socialAffairs"⟩ =>
                    { explanation := "「社会事务」是本款第三项管理对象类别，与前两项并列且同样受到依法及方式限定。"
                      scopeFacets := [⟨"事项范围", "具体范围和法定管理程序另依法查核，不由本款创设具体权限。"⟩] }
      , { description := "本款按人民参与管理的权利理解。三项管理均须核实法律依据和具体方式，缺证不否定权利本身，也不授予机关职权。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

open CnLaw.Semantics.Constitution.Tests.Sources


namespace Source2
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple Tests.Sources
private def quotations : List String :=
  ["中华人民共和国的一切权力属于人民。",
   "人民行使国家权力的机关是全国人民代表大会和地方各级人民代表大会。",
   "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"]

private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]
private def source2 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1,article2]).toOption
  let sites ← HistoricalCorpus.indexed article2 e
  guard (sites.map (·.source.quotation) == quotations)
  guard (sites.map (·.source.provision.paragraph) == ["1","2","3"])
  let [first,second,third] := sites | none
  for site in sites do
    let s ← (db.atEdition site.identity e).toOption
    let v ← Geometry.ofIndex s.record.tree.index
    guard (s.record.site == site && String.join v.tokens == site.source.quotation)
  let s ← (db.atEdition first.identity e).toOption
  let root := (← (query s `popularSovereignty).toOption).cursor
  let [actor,_,_] ← root.children | none
  let [national,allPower] ← actor.children | none
  guard (national.node.row.grammar.adjunction && national.spelling == "中华人民共和国的" &&
    (← allPower.children).map Cursor.spelling == ["一切","权力"] &&
    (← national.children).getLast?.map Cursor.spelling == some "的")
  let t ← (db.atEdition second.identity e).toOption
  for independent in [first,second] do
    let selected ← (db.atEdition independent.identity e).toOption
    guard (selected.record.tree.rows.all (·.grammar.distribution != .distributive))
  let root := (← (query t `powerOrgans).toOption).cursor
  let [subject,_,organs,_] ← root.children | none
  let [modifier,head] ← subject.children | none
  let [npc,conjunction,localBody] ← organs.children | none
  let [level,congress] ← localBody.children | none
  let [locality,levels] ← level.children | none
  guard (modifier.node.row.grammar.adjunction && modifier.spelling == "人民行使国家权力的" &&
    (← modifier.children).getLast?.map Cursor.spelling == some "的" && head.spelling == "机关" &&
    [npc,conjunction,localBody].map Cursor.spelling == ["全国人民代表大会","和","地方各级人民代表大会"] &&
    localBody.node.row.grammar.dependency == some .conj && level.node.row.grammar.adjunction &&
    [locality,congress].map Cursor.spelling == ["地方","人民代表大会"] &&
    (← levels.children).map Cursor.spelling == ["各","级"])
  let v ← Geometry.ofIndex t.record.tree.index
  guard (v.siblings "机关" "人民行使国家权力的" &&
    ["地方","各","级","人民代表大会"].all v.tokens.contains && !v.tokens.contains "地方各级人民代表大会")
  for (name,node) in [(`powerOrgans.npcTerm,npc),(`powerOrgans.localCongressTerm,localBody),
      (`powerOrgans.localLevelsTerm,level),(`powerOrgans.localLevelTerm,locality)] do
    let term ← (t.term name).toOption
    guard (term.origin.id == node.id && term.spelling == node.spelling)
  let u ← (db.atEdition third.identity e).toOption
  let scope := (← (query u `publicManagement.management).toOption).cursor
  let [basis,c1,channels,c2,actions] ← scope.children | none
  let [law,_] ← basis.children | none
  let [via,means] ← channels.children | none
  let [quantifier,forms] ← means.children | none
  let [way,join,form] ← forms.children | none
  guard ([law,via,quantifier,way,join,form].map Cursor.spelling == ["依照","通过","各种","途径","和","形式"] &&
    form.node.row.grammar.dependency == some .conj &&
    [c1,c2].all (fun c => c.node.row.grammar.dependency == some .punct))
  let [one,comma,two,comma',three] ← actions.children | none
  guard ([one,two,three].map Cursor.spelling == ["管理国家事务","管理经济和文化事业","管理社会事务"] &&
    [comma,comma'].all (fun c => c.spelling == "，" && c.node.row.grammar.dependency.isNone))
  let [_,object] ← two.children | none
  let [domain,shared] ← object.children | none
  let [economy,andWord,culture] ← domain.children | none
  guard (domain.node.row.grammar.adjunction && culture.node.row.grammar.dependency == some .conj &&
    [economy,andWord,culture,shared].map Cursor.spelling == ["经济","和","文化","事业"])
  guard (domain.id == (← (query u `publicManagement.domains).toOption).id &&
    economy.id == (← (query u `publicManagement.economyFacet).toOption).id &&
    culture.id == (← (query u `publicManagement.cultureFacet).toOption).id &&
    economy.identity != culture.identity && [basis,channels].map Cursor.spelling ==
      ["依照法律规定","通过各种途径和形式"])
  let terms := [`publicManagement.economyAffairs,`publicManagement.culturalAffairs]
  guard (u.record.tree.rows.flatMap (·.exports) == terms)
  for (name,leaf) in terms.zip [economy,culture] do
    let term ← (u.term name).toOption
    guard (term.spelling == leaf.spelling ++ "事业" && term.segments.map Cursor.id == [leaf.id,shared.id])
  for branch in [one,two,three] do
    let [verb,patient] ← branch.children | none
    let frame ← verb.predication.toOption
    let [target] ← frame.targets.toOption | none
    guard (target.member.id == patient.id && target.modifiers.map Cursor.id == [basis.id,channels.id] &&
      target.modifiers.all (fun x => x.node.row.grammar.distribution == .distributive))
  let [_,_,sentence] := article2.sentences | none
  let keys := [`publicManagement.legalBasis,`publicManagement.channels]
  let plan ← (interpret (← (query u `publicManagement.management).toOption)).toOption
  guard (plan.inputs == keys && plan.inputs != keys.reverse && plan.inputs != keys.take 1 &&
    plan.evaluate (fun k => if k == keys.head! then .established else .undetermined) == .undetermined)
  for both in [false,true] do
    let moved := if both then 4 else 2
    let middle ← sentence.rows[scope.id]?
    let initial ← sentence.rows[one.id]?
    let rows := (sentence.rows.set scope.id {middle with row := {middle.row with shape := .branch (5-moved)}}).set
      one.id {initial with row := {initial.row with shape := .branch (2+moved)}}
    let bad := {article2 with sentences := article2.sentences.set 2 {sentence with rows}}
    let alt ← (HistoricalCorpus.registryFor [article1,bad]).toOption
    let wrong ← (alt.atEdition third.identity e).toOption
    guard (wrong.record.site == third && wrong.record.tree.index.text == u.record.tree.index.text &&
      !validate u third wrong.record.tree.rows)
    let verbs := (← (query wrong `publicManagement.actions).toOption).cursor
    let branches := (← verbs.children).filter (·.node.row.grammar.category == .lex .VERB)
    guard (branches.length == 3)
    let mut sharedEdges := 0
    for (branch,i) in branches.zipIdx do
      let [verb] := (← branch.children).filter (·.node.row.grammar.category == .lex .VERB) | none
      let frame ← verb.predication.toOption
      let [target] ← frame.targets.toOption | none
      let shared := target.modifiers.filter (fun m => m.parent?.map Cursor.id == some scope.id)
      sharedEdges := sharedEdges + shared.length
      guard (shared.map Cursor.id == (if both then [] else [basis.id]))
      guard (target.modifiers.length == (if i == 0 then 2 else shared.length))
      let status := target.evaluate .established fun item _ _ =>
        if item.id == channels.id then .negated else .established
      guard (status == (if i == 0 then .negated else .established))
    guard (sharedEdges == if both then 0 else 3)
  let r ← (db.atEdition (article1.key `prohibitUndermine) e).toOption
  let ban ← Geometry.ofIndex r.record.tree.index
  return ban.siblings "任何组织或者个人" "破坏社会主义制度" &&
    ban.siblings "禁止" "任何组织或者个人破坏社会主义制度" &&
    !ban.siblings "禁止" "任何组织或者个人" && String.join ban.tokens == "禁止任何组织或者个人破坏社会主义制度。"

#guard (HistoricalCorpus.supportedEditions.filterMap fun e => (HistoricalCorpus.metadata e).map (·.1.key)) == editions
#guard HistoricalCorpus.supportedEditions.all fun e => source2 e == some true
end Source2

namespace Management2
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple

private def article2Tokens : List String :=
  ["人民", "依照", "法律", "规定", "，", "通过", "各种", "途径", "和", "形式", "，",
   "管理", "国家", "事务", "，", "管理", "经济", "和", "文化", "事业", "，", "管理", "社会", "事务", "。"]

private def article2Text : String :=
  "人民依照法律规定，通过各种途径和形式，管理国家事务，管理经济和文化事业，管理社会事务。"


private def management2 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1,article2]).toOption
  let u ← (db.atEdition (article2.key `publicManagement) e).toOption
  let rows := u.record.tree.rows
  let view ← Tests.Sources.Geometry.ofIndex u.record.tree.index
  guard (view.tokens == article2Tokens && view.tokens.length == 25 &&
    u.record.tree.index.text == article2Text && !validate u u.record.site rows.reverse &&
    !validate u u.record.site rows.dropLast)
  let some last := rows.getLast? | none
  let join := {last with shape := .branch 2, names := [], exports := []}
  guard ((prepare (rows ++ rows ++ [join])).isNone)
  -- The longer text fixture has no repeated declaration names.
  let bare := rows.map fun r => {r with names := [], exports := []}
  let doubled ← prepare (bare ++ bare ++ [join])
  let both ← Tests.Sources.Geometry.ofIndex doubled
  guard (both.tokens == article2Tokens ++ article2Tokens && both.tokens.length == 50 &&
    doubled.text == article2Text ++ article2Text)
  let law : ObjectId := ⟨"cn.constitution.art2.legalBasis"⟩
  let means : ObjectId := ⟨"cn.constitution.channelsAndForms"⟩
  let statute : ObjectId := ⟨"cn.constitution.art2.statute"⟩
  let channel : ObjectId := ⟨"cn.constitution.art2.channel"⟩
  let states := [FactStatus.established,.negated,.undetermined]
  let reading : LegalModel.ConceptReading := {
    source := u.record.site.source, methods := [.literal], conclusion := "管理", scopeNote := "第三款" }
  let event : ObjectId := ⟨"fixture.event"⟩
  let other : ObjectId := ⟨"fixture.other"⟩
  let method : ObjectId := ⟨"fixture.method"⟩
  let verbs := [`publicManagement.action,`publicManagement.manageEconomy,`publicManagement.manageSociety]
  for (key,subject) in verbs.zip ["stateAffairs","economyCultureAffairs","socialAffairs"] do
    let verb := (← (query u key).toOption).cursor
    let f ← verb.predication.toOption
    let [t] ← f.targets.toOption | none
    let a ← t.qualifiedAction.toOption
    guard (a.requirements.map (·.modifier.id) == t.modifiers.map Cursor.id &&
      (a.requirements.map (·.modifier.id)).eraseDups.length == 2)
    guard (f.modality == some .right && a.actor.key == "cn.constitution.people" &&
      a.action.key == "cn.constitution.art2.managePublicAffairs" &&
      a.matter.key == "cn.constitution." ++ subject &&
      a.requirements.map (fun r => (r.context,r.property)) == [(statute,law),(channel,means)])
    for x in states do
      for y in states do
        let read := fun (matter context property : ObjectId) =>
          if matter != a.matter then FactStatus.negated
          else if context == statute && property == law then x
          else if context == channel && property == means then y else .negated
        guard (a.assess a.actor a.action a.matter read == some (x.and y) &&
          (a.assess other a.action a.matter read).isNone && (a.assess a.actor other a.matter read).isNone &&
          (a.assess a.actor a.action other read).isNone)
    let record (e way key : ObjectId) (answer : Bool) :
        CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
      let id : ObjectId := ⟨"fixture.observation"⟩
      let roles : List (ObjectId × ObjectId) :=
        [(⟨"role.method"⟩, way), (⟨"role.actor"⟩, a.actor), (⟨"role.action"⟩, a.action),
         (⟨"role.matter"⟩, a.matter), (⟨"role.event"⟩, e)]
      ⟨(fun role => roles.lookup role),
        ⟨id, [], [⟨id, key, answer, ⟨fun day => day == 20201201⟩, .recorded reading.source⟩]⟩⟩
    let request : CnLaw.Syntax.RelationClaims.ActionCase :=
      ⟨event,a.actor,a.action,a.matter,[(⟨"role.method"⟩,method)]⟩
    let data : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
      ⟨20201201,[⟨law,[reading],[]⟩,⟨means,[reading],[]⟩],[],fun _ _ => true⟩
    let check := fun rows => a.assessAt {data with records := rows} request
    let legal := record event method law true
    let used := record event method means true
    guard (check [legal,used] == some .established &&
      check [record event other law true,used] == some .undetermined &&
      check [record other method law true,used] == some .undetermined &&
      check [legal,record event other means true] == some .undetermined &&
      check [record event method law false,used] == some .negated &&
      check [legal,record event method law false,used] == some .undetermined &&
      (a.assessAt data {request with additionalRoles := [(⟨"role.actor"⟩,other)]}).isNone &&
      a.assessAt {data with instant := 20201202, records := [legal,used]} request == some .undetermined)
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => management2 e == some true
#print axioms QualifiedAction.outside
#print axioms QualifiedAction.localEvidence
#print axioms QualifiedAction.pair
end Management2

namespace Channels2
open CnLaw.Objects.RelationClaims
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution GeneralPrinciple CnLaw.Semantics.OrganizationAuthority

private def channelInputs := [Preamble.Paragraph06.preamble,article1,article2]

private def exactAllianceSource (e : Edition) : Option Bool := do
  let missing ← (HistoricalCorpus.registryFor [article1,article2]).toOption
  let nature ← (missing.atEdition (article1.key `stateNature) e).toOption
  let alliance := (← (query nature `stateNature.alliance).toOption).cursor
  let head := (← (query nature `stateNature.allianceHead).toOption).cursor
  let .error .missingEvidence := alliance.resolve `preamble.paragraph6.sentence3.workerPeasantAllianceTerm | none
  let .error .missingEvidence := head.resolve `preamble.paragraph6.sentence3.workerPeasantAllianceTerm | none
  guard (alliance.objectId.toOption.isNone && head.objectId.toOption.isNone)
  let db ← (HistoricalCorpus.registryFor channelInputs).toOption
  let nature ← (db.atEdition (article1.key `stateNature) e).toOption
  let alliance := (← (query nature `stateNature.alliance).toOption).cursor
  let head := (← (query nature `stateNature.allianceHead).toOption).cursor
  let first ← (db.atEdition (Preamble.Paragraph06.preamble.key `paragraph6.sentence3) e).toOption
  let term ← (first.term `paragraph6.sentence3.workerPeasantAllianceTerm).toOption
  let original ← (alliance.resolve `preamble.paragraph6.sentence3.workerPeasantAllianceTerm).toOption
  let lexical ← (head.resolve `preamble.paragraph6.sentence3.workerPeasantAllianceTerm).toOption
  return original.targetKey == first.record.site.identity && lexical.targetKey == original.targetKey &&
    original.target.record.site == first.record.site && lexical.target.record.site == first.record.site &&
    original.origin.id == term.origin.id && lexical.origin.id == term.origin.id &&
    original.target.ref == nature.ref && lexical.target.ref == nature.ref &&
    term.spelling == "工农联盟" && alliance.objectId.toOption == some ⟨"cn.constitution.workerPeasantAlliance"⟩ &&
    head.objectId.toOption == alliance.objectId.toOption

#guard HistoricalCorpus.supportedEditions.all fun e => exactAllianceSource e == some true

private def channels2 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor channelInputs).toOption
  let nature ← (db.atEdition (article1.key `stateNature) e).toOption
  let worker := (← (query nature `stateNature.workerClassHead).toOption).cursor
  let alliance := (← (query nature `stateNature.alliance).toOption).cursor
  let head := (← (query nature `stateNature.allianceHead).toOption).cursor
  guard ((← worker.binding).referent == some CnLaw.Objects.RelationClaims.Category.socialClassRef &&
    (← alliance.objectId.toOption) == (← head.objectId.toOption))
  let ban ← (db.atEdition (article1.key `prohibitUndermine) e).toOption
  let reading := (← (query ban `prohibitUndermine.systemReading).toOption).cursor
  guard (!(reading.resolve `stateNature.prcTerm).isOk &&
    (reading.resolve `fundamentalSystem.socialistSystemTerm).isOk)
  let first ← (db.atEdition (article2.key `popularSovereignty) e).toOption
  let people ← (← (query first `popularSovereignty.holder).toOption).cursor.objectId.toOption
  let s ← (db.atEdition (article2.key `powerOrgans) e).toOption
  let root := (← (query s `powerOrgans).toOption).cursor
  let route ← root.mediatedDefinition.toOption
  let categoryId : ObjectId := ⟨"prc.local_people_congress"⟩
  let localRef := ObjectRef.category ⟨"cn.classification.state-organ"⟩ categoryId
  let channels := [ObjectRef.object npcOrgId,localRef]
  let action : ObjectId := ⟨"cn.constitution.art2.exerciseStatePower"⟩
  let target : ObjectId := ⟨"cn.constitution.statePower"⟩
  guard (people.key == "cn.constitution.people" && route.actor == people &&
    route.channels == channels && channels.all (route.matchesRoles people action target) &&
    !(route.via? (.object stateCouncilOrgId)).isSome && !(route.via? .unidentified).isSome &&
    !route.matchesRoles ⟨"case.person"⟩ action target (.object npcOrgId) &&
    !route.matchesRoles people ⟨"cn.constitution.art2.managePublicAffairs"⟩ target (.object npcOrgId) &&
    !route.matchesRoles people action ⟨"cn.constitution.allPower"⟩ (.object npcOrgId))
  let npc ← (s.term `powerOrgans.npcTerm).toOption
  guard (npcNames.decode npc.spelling == some npcOrgId)
  let model : LegalModel (MediatedAction ObjectRef) :=
    ⟨{source := s.record.site.source, methods := [.literal], conclusion := "行使机关", scopeNote := "第二款"},route⟩
  let .requires request := MediatedAction.occurrence model id "vote-1" (.object npcOrgId) | none
  let .excluded := MediatedAction.occurrence model id "vote-1" (.object stateCouncilOrgId) | none
  guard (request.event == "vote-1" && request.channel == .object npcOrgId &&
    request.reading.source == s.record.site.source && request.relation.participants true == people &&
    request.relation.participants false == target && request.relation.property == action)
  let localBody : ObjectId := ⟨"fixture.local-congress"⟩
  let otherSystem : ObjectId := ⟨"cn.classification.administrative-division"⟩
  let period : PropertyPeriod Nat := ⟨fun day => 1 ≤ day && day < 3⟩
  let basis : PropertyBasis String := .recorded "synthetic channel evidence"
  let facts :=
    [existenceRecord ⟨"fixture.local-life"⟩ localBody period basis true,
     existenceRecord ⟨"fixture.national-life"⟩ npcOrgId period basis true,
     classificationRecord ⟨"fixture.local-class"⟩
       ⟨"cn.classification.state-organ"⟩ localBody categoryId period basis true,
     classificationRecord ⟨"fixture.other-class"⟩ otherSystem
       localBody categoryId period basis false]
  let resolves (ref : CnLaw.Objects.ObjectRef) (object : ObjectId) (day : Nat) :=
    ref.matchesAt object facts (fun _ _ => false) day
  let classify (system : ObjectId) (range : PropertyPeriod Nat) :=
    localRef.matchesAt localBody
      [existenceRecord ⟨"fixture.local-life"⟩ localBody period basis true,
       classificationRecord ⟨"fixture.local-class"⟩ system localBody categoryId range basis true]
      (fun _ _ => false) 2
  return classify ⟨"cn.classification.state-organ"⟩ period == some true &&
    classify otherSystem period == none &&
    classify ⟨"cn.classification.state-organ"⟩ ⟨fun day => day < 2⟩ == none &&
    route.channels.map (fun ref => resolves ref localBody 2) == [some false, some true] &&
    route.channels.map (fun ref => resolves ref npcOrgId 2) == [some true, none] &&
    resolves (.category otherSystem categoryId) localBody 2 == some false &&
    resolves localRef localBody 0 == none &&
    resolves localRef npcOrgId 2 == none
#guard HistoricalCorpus.supportedEditions.all fun e => channels2 e == some true
#print axioms MediatedAction.needsEvidence
#print axioms MediatedAction.sameScope
end Channels2

namespace Norm2
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple
open CnLaw.Semantics.Constitution.Tests.Adapters ConstitutionSovereignty
open CnLawNormVerify CnLawNormVerify.ArticleAlignment

private def snapshot : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

private def norm2 : Option Bool := do
  let rows := [holder,organs,matters]
  let report := reviewedVerdicts article2
  guard (report rows snapshot == [.agrees,.differs,.agrees])
  for b in rows do
    guard ((CheckedSentence.regressions b snapshot).all id)
  let unavailable := List.replicate 3 Result.unavailable
  guard (report [] snapshot == unavailable && report (rows ++ rows) snapshot == unavailable &&
    report rows {snapshot with edition := "2004-03-14"} == unavailable &&
    report rows {snapshot with items := []} == unavailable)
  for effects in [fun (_ : List Lean.Name) => [],fun xs => xs ++ xs] do
    let bad := rows.map fun b => {b with review := {b.review with effects := effects b.review.effects}}
    guard (report bad snapshot == unavailable)
  let wrong := {organs with review := {organs.review with kind := .power}}
  guard (report [holder,wrong,matters] snapshot == [.agrees,.unavailable,.agrees])
  for e in HistoricalCorpus.supportedEditions do
    if e != .amended2018 then
      let sites ← HistoricalCorpus.indexed article2 e
      guard (sites.all fun site => align snapshot site.source == .positionUnavailable .unavailableEdition)
  let .aligned [original] := align snapshot organs.source | none
  let .aligned [management] := align snapshot matters.source | none
  guard (original.kind == .power && organs.review.kind == .definition &&
    management.kind == .right && management.cond == ["依照法律规定"])
  let db ← (HistoricalCorpus.registryFor [article1,article2]).toOption
  let s ← (db.atEdition organs.review.site.identity .amended2018).toOption
  let root := (← (query s `powerOrgans).toOption).cursor
  let [subject,copula,channels,_] ← root.children | none
  let definition : Norm := {
    kind := .definition, who := subject.spelling, what := copula.spelling ++ channels.spelling,
    quote := organs.source.quotation }
  let edited := fun (n : Norm) => {snapshot with items := snapshot.items.map fun item =>
    {item with rules := item.rules.map fun r => if r.quote == definition.quote then n else r}}
  guard (compareRecord (edited definition) organs.source definition == .agrees)
  for altered in [{definition with kind := original.kind},{definition with who := original.who},
      {definition with what := original.what},{definition with cond := ["无关条件"]}] do
    guard (compareRecord (edited altered) organs.source definition == .differs)
  let [_,sentence,_] := article2.sentences | none
  let [clause,_] ← subject.children | none
  let [actor,_,_,_] ← clause.children | none
  let [national,_,localBody] ← channels.children | none
  for member in [actor,national,localBody] do
    let item ← sentence.rows[member.id]?
    let changed := {item with row := {item.row with value := none, grammar := {item.row.grammar with references := []}}}
    let alt := {article2 with sentences := article2.sentences.set 1 {sentence with rows := sentence.rows.set member.id changed}}
    let .error _ := organs.review.check alt | none
  return true

#guard norm2 == some true
end Norm2
CNLAW-END-TESTS -/
