import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：维护社会秩序

1999 年修改句中第一组行为类别，不把旧版类别当成新版犯罪的别名。
本条表达国家职责和规范分工，不认定具体违法犯罪、处罚种类或执行权限。
-/
namespace CnLaw.Semantics.Constitution.PublicOrder
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article28
  retained_from .enacted1982
  where
  | S maintainPublicOrder source 28 "1"
    -- AI 层级原文：句子｜国家维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子。
      ({ conclusion := "国家维护社会秩序，区分当版列明的行为类别和已认定犯罪主体的处理。",
         scopeNote := "1999 年改变安全活动的分类，本条不能据名称直接确定个案罪责或执法权限。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "本条职责的国家主体，不推出某个机构拥有具体执法措施。" }
    | VERB as orderAssessment model modality : NKind := .duty
      -- AI 层级原文：动词短语｜维护社会秩序，镇压叛国和其他反革命的活动，制裁危害社会治安、破坏社会主义经济和其他犯罪的活动，惩办和改造犯罪分子
      | VERB  -- AI 层级原文：动词短语｜维护社会秩序
        | VERB "维护" =>
            model maintain : ObjectId := ⟨"cn.constitution.art28.maintainOrder"⟩ =>
                { explanation := "维护社会秩序是一项独立职责，不以个案有罪为发生条件。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜社会秩序
          | NOUN "社会" .compound =>
              model publicSphere : ObjectId := ⟨"cn.constitution.art28.publicSphere"⟩ =>
                { explanation := "秩序的社会范围，不是个别机构内部秩序。" }
          | NOUN "秩序" =>
              model order : ObjectId := ⟨"cn.constitution.art28.publicOrder"⟩ =>
                  { explanation := "维护的社会秩序对象。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜镇压叛国和其他反革命的活动
        | VERB "镇压" =>
            model security : ObjectId := ⟨"cn.constitution.art28.suppressSecurityActivity"⟩ =>
                { explanation := "查询本组的法定分类范围，不由此推断任何具体处置权或处置手段。" }
        | NOUN .obj as securityScope  -- AI 层级原文：名词短语｜叛国和其他反革命的活动
          | NOUN .adjunction .any as securityAlternatives  -- AI 层级原文：名词短语·修饰｜叛国和其他反革命的
            | VERB condition treason
              | VERB "叛国" =>
                  model treason : ObjectId := ⟨"cn.constitution.art28.treason"⟩ =>
                      { explanation := "列举类型，不能用指控代替经认定的犯罪事实。" }
            | CCONJ "和" ,
                  { explanation := "命中叛国或该版的其他活动之一。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他反革命的
              | DET "其他" .det =>
                  model securityResidual : ObjectId := ⟨"cn.constitution.art28.securityResidual"⟩ =>
                    { explanation := "这是第一分支的剩余类别，必须按所选版次核对应适用范围。" }
              | NOUN through .amended1993 condition historicalClass  -- AI 层级原文：名词短语｜反革命的
                | NOUN "反革命" =>
                    model historicalClass : ObjectId := ⟨"cn.constitution.art28.historicalClass"⟩ =>
                        { explanation := "仅沿用旧版所说的历史分类。" }
                | PART "的", { explanation := "旧版分类限定活动。" }
              | S .acl retained_from .amended1999  -- AI 层级原文：从句｜危害国家安全的
                | VERB as threat condition securityHarm  -- AI 层级原文：动词短语｜危害国家安全
                  | VERB "危害" =>
                      model securityHarm : ObjectId := ⟨"cn.constitution.art28.securityHarm"⟩ =>
                          { explanation := "危害国家安全只是现代分类的一部分。" }
                  | NOUN .obj use_term nationalSecurityTerm  -- AI 层级原文：名词短语｜国家安全
                    | NOUN "国家" .compound =>
                        model securityCountry := stateNature.subject =>
                          { explanation := "国家安全中的归属方，并非个案行为主体。" }
                    | NOUN "安全" =>
                        model nationalSecurity := noCommunicationInterference.nationalSecurity =>
                          { explanation := "现代分支的安全客体，须另有犯罪证据。" }
                | PART "的", { explanation := "危害关系以国家安全为客体。" }
          | NOUN through .amended1993  -- AI 层级原文：名词短语｜活动
            | NOUN "活动" =>
                model historicalActivity : ObjectId := ⟨"cn.constitution.art28.historicalSecurityActivity"⟩ =>
                    { explanation := "只指旧版所述活动类别。" }
          | NOUN retained_from .amended1999 as crime condition modernClass
            -- AI 层级原文：名词短语｜犯罪活动
            | NOUN "犯罪" .compound =>
                model modernClass : ObjectId := ⟨"cn.constitution.art28.modernCrime"⟩ =>
                    { explanation := "新版两项都以犯罪活动为中心；不能仅凭危害描述确认犯罪。" }
            | NOUN "活动" =>
                model modernActivity : ObjectId := ⟨"cn.constitution.art28.modernSecurityActivity"⟩ =>
                  { explanation := "以犯罪活动为中心，原始标签不是依法认定。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜制裁危害社会治安、破坏社会主义经济和其他犯罪的活动
        | VERB "制裁" =>
            model sanctions : ObjectId := ⟨"cn.constitution.art28.sanctionActivity"⟩ =>
                { explanation := "按「其他犯罪」作同组犯罪限定来核对；危害描述不直接证明罪责，具体制裁依法另查。" }
        | NOUN .obj .all as sanctionScope  -- AI 层级原文：名词短语｜危害社会治安、破坏社会主义经济和其他犯罪的活动
          | VERB .adjunction .any as sanctionAlternatives  -- AI 层级原文：动词短语·修饰｜危害社会治安、破坏社会主义经济和其他犯罪的
            | VERB condition publicOrderHarm  -- AI 层级原文：动词短语｜危害社会治安
              | VERB "危害" =>
                  model publicOrderHarm : ObjectId := ⟨"cn.constitution.art28.publicOrderHarm"⟩ =>
                      { explanation := "制裁分支的治安危害；尚须有犯罪证据。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜社会治安
                | NOUN "社会" .compound =>
                    model socialPublicOrder : ObjectId := ⟨"cn.constitution.art28.publicSphere"⟩ =>
                      { explanation := "限定第二分支的治安。" }
                | NOUN "治安" =>
                    model publicSecurity : ObjectId := ⟨"cn.constitution.art28.publicSecurity"⟩ =>
                      { explanation := "与维护一般社会秩序有所区分。" }
            | PUNCT "、"
            | VERB .conj condition economicHarm  -- AI 层级原文：动词短语｜破坏社会主义经济
              | VERB "破坏" =>
                  model economicHarm : ObjectId := ⟨"cn.constitution.art28.economicHarm"⟩ =>
                      { explanation := "制裁分支的社会经济破坏；尚须核犯罪。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜社会主义经济
                | NOUN "社会主义" .compound =>
                    model socialistEconomyCharacter := stateNature.ideology =>
                      { explanation := "限定被破坏的经济类型。" }
                | NOUN "经济" =>
                    model economicDomain := publicOwnershipFoundation.economicDomain =>
                      { explanation := "在依法认定外，还须核对是否指向该类经济。" }
            | CCONJ "和" ,
                  { explanation := "各活动分别取证，命中一类即可。" }
            | NOUN .conj condition separateCrime  -- AI 层级原文：名词短语｜其他犯罪
              | ADJ "其他" =>
                  model sanctionResidual : ObjectId := ⟨"cn.constitution.art28.otherCriminalActivity"⟩ =>
                    { explanation := "开放列举不意味着可以未经认定制裁。" }
              | NOUN "犯罪" =>
                  model separateCrime : ObjectId := ⟨"cn.constitution.art28.separateCrime"⟩ =>
                      { explanation := "其他犯罪类别，不把此标签当作个案有罪。" }
            | PART "的" ,
                  { explanation := "本读法要求该组活动另有犯罪证据。" }
          | NOUN condition sanctionActivity
            | NOUN "活动" =>
                model sanctionActivity : ObjectId := ⟨"cn.constitution.art28.sanctionClassifiedActivity"⟩ =>
                  { explanation := "此处须核同一活动的分类和犯罪证据。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜惩办和改造犯罪分子
        | VERB as responses  -- AI 层级原文：动词短语｜惩办和改造
          | VERB "惩办" =>
              model punish : ObjectId := ⟨"cn.constitution.art28.punish"⟩ =>
                  { explanation := "只绑定行动类别，不给出处罚或权限。" }
          | CCONJ "和" ,
                  { explanation := "惩办和改造共享对象资格，各自列出，不证明实际执行。" }
          | VERB "改造" .conj =>
              model rehabilitate : ObjectId := ⟨"cn.constitution.art28.rehabilitate"⟩ =>
                  { explanation := "与惩办分开，不认定任何具体措施。" }
        | NOUN .obj as responseScope condition convicted  -- AI 层级原文：名词短语｜犯罪分子
          | NOUN "犯罪" .compound =>
              model convicted : ObjectId := ⟨"cn.constitution.art28.convicted"⟩ =>
                  { explanation := "犯罪分子须已有相应依法认定，不能把被指控者当作罪犯。" }
          | NOUN "分子" ,
                  { explanation := "这两项的共同对象是依法认定的犯罪主体，不把被指控者当作罪犯。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicOrder

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Reference.Selected

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.Tests
open CnLaw.Semantics.Constitution.PublicOrder
private def articles28 := [GeneralPrinciple.article1,EthnicRelations.article4,EconomicSystem.article6,article28,CommunicationsProtection.article40]
private def sites28 := (HistoricalCorpus.checkedSites articles28 article28).getD []
#guard sites28.length == 6
#guard (sites28.map (·.source.provision.edition)).eraseDups.length == 6
#guard sites28.all (·.source.provision.paragraph == "1")
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article28] article28 (fun site index => if ["1999-03-15", "2004-03-14", "2018-03-11"].contains site.source.provision.edition then
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    groups.contains ["叛国和其他危害国家安全的", "犯罪活动"]
  else true)).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article28] article28 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    groups.contains ["维护", "社会秩序"] &&
    groups.contains ["危害", "社会治安"] && groups.contains ["破坏", "社会主义经济"] &&
    groups.contains ["危害社会治安", "、", "破坏社会主义经济", "和", "其他犯罪", "的"] &&
    groups.contains ["惩办和改造", "犯罪分子"] &&
    (if ["1982-12-04", "1988-04-12", "1993-03-29"].contains site.source.provision.edition then
      groups.contains ["叛国和其他反革命的", "活动"]
    else groups.contains ["危害", "国家安全"] &&
        groups.contains ["危害国家安全", "的"] && groups.contains ["犯罪", "活动"] &&
        (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
          geo.positions.any fun node =>
            (index.nodes[node.id]?).any (fun occurrence => occurrence.row.grammar.dependency == some .acl) &&
            geo.text node == "危害国家安全的" &&
            geo.positions.any (fun target => (index.nodes[target.id]?).any
              (fun occurrence => occurrence.row.grammar.dependency == some .obj) &&
              geo.text target == "国家安全" && target.first >= node.first && target.stop <= node.stop && target.id < node.id))
)).isSome

private def field28 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key owner) e).toOption
  let q ← (query s name).toOption
  q.cursor.identity.orElse (fun _ => q.cursor.objectId.toOption)
private def present28 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term28 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged28 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false

private def old28 : List Edition := [.enacted1982,.amended1988,.amended1993]
private def new28 : List Edition := [.amended1999,.amended2004,.amended2018]
#guard damaged28 .amended1999 `maintainPublicOrder `maintainPublicOrder.modernClass
#guard old28.all fun e => !present28 e `maintainPublicOrder `maintainPublicOrder.crime &&
  !present28 e `maintainPublicOrder `maintainPublicOrder.threat && !present28 e `maintainPublicOrder `maintainPublicOrder.nationalSecurity
#guard new28.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key `maintainPublicOrder) e).toOption
  let crime := (← (query s `maintainPublicOrder.crime).toOption).cursor
  let head ← crime.nominalHead.toOption
  let some mod ← (crime.nominalModifier .compound).toOption | none
  let threat := (← (query s `maintainPublicOrder.threat).toOption).cursor
  let [verb,obj] ← threat.children | none
  let target ← obj.nominalHead.toOption
  let some country ← (obj.nominalModifier .compound).toOption | none
  return head.identity == field28 e `maintainPublicOrder `maintainPublicOrder.modernActivity &&
    mod.identity == field28 e `maintainPublicOrder `maintainPublicOrder.modernClass &&
    verb.identity == field28 e `maintainPublicOrder `maintainPublicOrder.securityHarm &&
    target.identity == field28 e `maintainPublicOrder `maintainPublicOrder.nationalSecurity &&
    country.identity == field28 e `maintainPublicOrder `maintainPublicOrder.securityCountry &&
    obj.node.row.grammar.dependency == some .obj).getD false
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let key := article28.key `maintainPublicOrder
  let s ← (db.atEdition key e).toOption
  let prior ← (db.atEdition key (if old28.contains e then .amended1999 else .amended1993)).toOption
  return validate s s.record.site s.record.tree.rows && !validate s prior.record.site prior.record.tree.rows).getD false


-- Requires the exact 028 source-condition marker candidate. The two actual
-- noun scopes carry their own OR alternatives and the independent legal
-- recognition premise. The selected condition fold decides their composition.
private def state28 : ObjectId := ⟨"cn-prc"⟩
private def event28 : ObjectId := ⟨"case.reviewed-record"⟩
private def otherEvent28 : ObjectId := ⟨"case.other-record"⟩
private def person28 : ObjectId := ⟨"case.person"⟩
private def id28 (s : String) : ObjectId := ⟨"cn.constitution.art28." ++ s⟩
private def orderCases28 (e : Edition) (scope : FactStatus) (actor incident person : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus)
    (recognizedCrime : ObjectId → ObjectId → FactStatus)
    (recognizedStatus : ObjectId → ObjectId → FactStatus) :
    Option (FactStatus × FactStatus × List (ObjectId × FactStatus) × (NKind × ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key `maintainPublicOrder) e).toOption
  let field := fun name => (query s (`maintainPublicOrder ++ name)).toOption.map (·.cursor)
  let security ← field `security
  let sanctions ← field `sanctions
  let maintain ← field `maintain
  let punish ← field `punish
  let rehabilitate ← field `rehabilitate
  let securityFrame ← security.predication.toOption
  let sanctionFrame ← sanctions.predication.toOption
  let maintainFrame ← maintain.predication.toOption
  let punishFrame ← punish.predication.toOption
  let rehabilitateFrame ← rehabilitate.predication.toOption
  let securityScope ← (query s `maintainPublicOrder.securityScope).toOption
  let sanctionScope ← (query s `maintainPublicOrder.sanctionScope).toOption
  let responseScope ← (query s `maintainPublicOrder.responseScope).toOption
  guard (securityFrame.object.id == securityScope.id && sanctionFrame.object.id == sanctionScope.id &&
    punishFrame.object.id == responseScope.id && rehabilitateFrame.object.id == responseScope.id)
  let issuer ← maintainFrame.subject.objectId.toOption
  guard ([securityFrame,sanctionFrame,maintainFrame,punishFrame,rehabilitateFrame].all
    (fun f => f.subject.id == maintainFrame.subject.id && f.modality == some .duty))
  let (splan,sinputs) ← securityScope.conditionInputs.toOption
  let (cplan,cinputs) ← sanctionScope.conditionInputs.toOption
  let (rplan,rinputs) ← responseScope.conditionInputs.toOption
  let securityAlternatives ← field `securityAlternatives
  let sanctionAlternatives ← field `sanctionAlternatives
  guard (securityAlternatives.node.row.group == some .any && sanctionAlternatives.node.row.group == some .any)
  let site := s.record.site
  -- This test data-provider classifies an actual named occurrence and checks
  -- the actual selected target and its qualifiers. It does not combine the
  -- alternatives; interpret's plan owns their grouping/AND.
  let status := fun (input : ConditionInput s) => do
    let binding := input.binding
    let id ← binding.objectId.toOption
    let marker := input.name
    let value ← if marker == `maintainPublicOrder.modernClass || marker == `maintainPublicOrder.sanctionActivity then
      pure (recognizedCrime incident id)
    else if marker == `maintainPublicOrder.convicted then pure (recognizedStatus person incident)
    else if marker == `maintainPublicOrder.historicalClass || marker == `maintainPublicOrder.separateCrime then do
      let host ← binding.parent?
      let enclosing ← if marker == `maintainPublicOrder.historicalClass then host.parent? else some host
      let residual ← (enclosing.children.bind (List.find? fun node => node.identity == field28 e `maintainPublicOrder
        (if marker == `maintainPublicOrder.historicalClass then `maintainPublicOrder.securityResidual else `maintainPublicOrder.sanctionResidual)))
      let target ← residual.objectId.toOption
      pure ((classify incident id).and (observe incident id target))
    else if marker == `maintainPublicOrder.treason then pure (classify incident id)
    else do
      let parent ← binding.parent?
      let some target := parent.role .obj | none
      let (head,edges) ← target.qualifiedConditionObject.toOption
      let qualification ← if marker == `maintainPublicOrder.securityHarm then do
        let country ← field `securityCountry
        guard (edges.any (fun edge => edge.member.occurrence == country.id && edge.relation == .compound))
        pure .established
      else pure (FactStatus.all (edges.map (fun edge => observe incident id edge.member.identity)))
      pure ((classify incident id).and ((observe incident id head.identity).and qualification))
    let evidence : FactKey ObjectId := ⟨site,input.owner.id,incident,.state person id⟩
    pure (input.name,evidence.read [(evidence,value)])
  let sb ← sinputs.mapM status
  let cb ← cinputs.mapM status
  let rb ← rinputs.mapM status
  let effective := scope.and (.ofBool (actor == issuer))
  let a ← ScopeEvidence.observe splan effective sb
  let b ← ScopeEvidence.observe cplan effective cb
  let c ← ScopeEvidence.observe rplan effective rb
  let p ← punish.objectId.toOption
  let h ← rehabilitate.objectId.toOption
  let maintainId ← maintain.objectId.toOption
  let maintainTarget ← (← maintainFrame.object.nominalHead.toOption).objectId.toOption
  return (a,b,[(p,c),(h,c)],(.duty,maintainId,maintainTarget,effective))

private def named28 (e : Edition) (named : ObjectId) (crime sanction : FactStatus) :=
  orderCases28 e .established state28 event28 person28
    (fun _ id => .ofBool (id == named))
    (fun _ action _ => .ofBool (action == named))
    (fun _ scopeId => if scopeId == id28 "sanctionClassifiedActivity" then sanction else crime)
    (fun _ _ => .ofBool (named == id28 "convicted"))
#guard (named28 .amended1993 (id28 "historicalClass") .negated .negated).any (·.1 == .established)
#guard (named28 .amended1999 (id28 "historicalClass") .established .negated).any (·.1 == .negated)
#guard (named28 .amended2018 (id28 "treason") .undetermined .negated).any (·.1 == .undetermined)
#guard (named28 .amended2018 (id28 "treason") .established .negated).any (·.1 == .established)
#guard (named28 .amended2018 (id28 "publicOrderHarm") .negated .undetermined).any
  (fun r => r.2.1 == .undetermined && r.2.2.1.all (·.2 == .negated))
#guard (named28 .amended2018 (id28 "convicted") .negated .undetermined).any
  (fun r => r.2.2.1 == [(id28 "punish",.established),(id28 "rehabilitate",.established)])
#guard (named28 .amended2018 (id28 "publicOrderHarm") .negated .undetermined).any
  (fun r => r.2.2.2 == (.duty,id28 "maintainOrder",id28 "publicOrder",.established))

private def reviewed28 (classified : ObjectId) (crime : FactStatus) :=
  orderCases28 .amended2018 .established state28 event28 person28
    (fun incident cls => .ofBool (incident == event28 && [id28 "publicOrderHarm",id28 "securityHarm",id28 "modernSecurityActivity"].contains cls))
    (fun incident action target => .ofBool (incident == classified &&
      ((action == id28 "publicOrderHarm" && [id28 "publicSecurity",id28 "publicSphere"].contains target) ||
       (action == id28 "securityHarm" && field28 .amended2018 `maintainPublicOrder `maintainPublicOrder.nationalSecurity == some target) ||
       (action == id28 "securityHarm" && field28 .amended2018 `maintainPublicOrder `maintainPublicOrder.securityCountry == some target))))
    (fun incident _ => if incident == event28 then crime else .negated)
    (fun _ _ => .undetermined)
#guard (reviewed28 event28 .established).any (fun row => row.1 == .established && row.2.1 == .established && row.2.2.1.all (·.2 == .undetermined))
#guard (reviewed28 event28 .undetermined).any (fun row => row.1 == .undetermined && row.2.1 == .undetermined)
#guard (reviewed28 otherEvent28 .established).any (fun row => row.1 == .negated && row.2.1 == .negated)

#guard History.supportedEditions.all fun edition =>
  let modern := new28.contains edition
  let run := fun actor category action target =>
    orderCases28 edition .established actor event28 person28
      (fun incident key => .ofBool (incident == event28 && [category,action].contains key))
      (fun incident act obj => .ofBool (incident == event28 && act == action && obj == target))
      (fun _ _ => .established)
      (fun who incident => .ofBool (who == person28 && incident == event28))
  let secure := field28 edition `maintainPublicOrder `maintainPublicOrder.nationalSecurity
  let oldSecurity := run state28 (id28 "historicalSecurityActivity") (id28 "historicalClass") (id28 "securityResidual")
  let currentSecurity := secure.map (fun target => run state28 (id28 "modernSecurityActivity") (id28 "securityHarm") target)
  oldSecurity.any (fun row => row.1 == (if modern then .negated else .established)) &&
  (if modern then currentSecurity.any (fun r => r.any (·.1 == .established)) else secure.isNone) &&
  (run state28 (id28 "modernSecurityActivity") (id28 "securityHarm") (id28 "publicSecurity")).any (·.1 == .negated) &&
  (run state28 (id28 "sanctionClassifiedActivity") (id28 "separateCrime") (id28 "otherCriminalActivity")).any (fun row =>
    row.2.1 == .established && row.2.2.1 == [(id28 "punish",.established),(id28 "rehabilitate",.established)]) &&
  (run ⟨"other"⟩ (id28 "sanctionClassifiedActivity") (id28 "separateCrime") (id28 "otherCriminalActivity")).any (fun row =>
    row.1 == .negated && row.2.1 == .negated && row.2.2.1.all (·.2 == .negated) && row.2.2.2.2.2.2 == .negated)
#guard [FactStatus.established,.undetermined,.negated].all fun proof =>
  (orderCases28 .amended2018 .established state28 event28 person28
    (fun _ key => .ofBool (key == id28 "economicHarm"))
    (fun _ act obj => if act != id28 "economicHarm" then .negated
      else if field28 .amended2018 `maintainPublicOrder `maintainPublicOrder.economicDomain == some obj then .established
      else if field28 .amended2018 `maintainPublicOrder `maintainPublicOrder.socialistEconomyCharacter == some obj then proof else .negated)
    (fun _ _ => .established) (fun _ _ => .negated)).any (fun row => row.2.1 == proof)
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key `maintainPublicOrder) e).toOption
  let uses ← s.termUses.toOption
  let entries := uses.filter (·.spelling == "国家安全")
  if old28.contains e then return entries.isEmpty
  let other ← (db.atEdition (CommunicationsProtection.article40.key `noCommunicationInterference) e).toOption
  let origin ← (query other `noCommunicationInterference.nationalSecurity).toOption
  let defs ← other.declarations.toOption
  let [canonical] := defs.filter (·.spelling == "国家安全") | none
  let q ← (query s `maintainPublicOrder.nationalSecurity).toOption
  return entries.length == 1 && entries.all (fun row => !row.declaresTerm &&
    row.term == canonical.term && row.source.provision.edition == s.record.site.source.provision.edition) &&
      q.cursor.objectId.toOption == origin.cursor.objectId.toOption).getD false

-- Direct old status combinations use one actual typed condition plan per scope.
private def rawStatus28 (e : Edition) (key : Lean.Name) (facts : Lean.Name → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key `maintainPublicOrder) e).toOption
  let hit ← (query s (`maintainPublicOrder ++ key)).toOption
  (evaluate hit facts).toOption
#guard rawStatus28 .amended1993 `securityScope
  (fun n => if n == `maintainPublicOrder.historicalClass then .established else .negated) == some .established
#guard rawStatus28 .amended1999 `securityScope
  (fun n => if n == `maintainPublicOrder.historicalClass || n == `maintainPublicOrder.modernClass then .established else .negated) == some .negated
#guard [FactStatus.established,.undetermined,.negated].all fun status =>
  rawStatus28 .amended2018 `securityScope
    (fun n => if n == `maintainPublicOrder.securityHarm then .established
      else if n == `maintainPublicOrder.modernClass then status else .negated) == some status &&
  rawStatus28 .amended2018 `sanctionScope
    (fun n => if n == `maintainPublicOrder.publicOrderHarm then .established
      else if n == `maintainPublicOrder.sanctionActivity then status else .negated) == some status &&
  rawStatus28 .amended2018 `responseScope (fun _ => status) == some status


-- Exact author condition operands: the actual nominal head and residual
-- determiner are context, not additional legal facts.
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles28).toOption
  let s ← (db.atEdition (article28.key `maintainPublicOrder) e).toOption
  let get := fun key => do
    let hit ← (query s (`maintainPublicOrder ++ key)).toOption
    let (plan,inputs) ← hit.conditionInputs.toOption
    return plan.inputs == inputs.map (·.name) &&
      inputs.all (fun row => row.owner.node.row.input == some row.name &&
        row.owner.node.start ≤ row.binding.id && row.binding.id ≤ row.owner.id)
  let names := fun key => do
    let hit ← (query s (`maintainPublicOrder ++ key)).toOption
    let (plan,_) ← hit.conditionInputs.toOption
    return plan.inputs
  let a ← get `securityScope
  let b ← get `sanctionScope
  let c ← get `responseScope
  return a && b && c &&
    names `securityScope == some (if old28.contains e then
      [`maintainPublicOrder.treason,`maintainPublicOrder.historicalClass] else
      [`maintainPublicOrder.treason,`maintainPublicOrder.securityHarm,`maintainPublicOrder.modernClass]) &&
    names `sanctionScope == some [`maintainPublicOrder.publicOrderHarm,`maintainPublicOrder.economicHarm,
      `maintainPublicOrder.separateCrime,`maintainPublicOrder.sanctionActivity] &&
    names `responseScope == some [`maintainPublicOrder.convicted]).getD false

CNLAW-END-TESTS -/
