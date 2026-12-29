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
          | NOUN "社会" =>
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
        | NOUN .obj  -- AI 层级原文：名词短语｜叛国和其他反革命的活动
          | NOUN .adjunction .any  -- AI 层级原文：名词短语·修饰｜叛国和其他反革命的
            | VERB "叛国" =>
                model treason : ObjectId := ⟨"cn.constitution.art28.treason"⟩ =>
                    { explanation := "列举类型，不能用指控代替经认定的犯罪事实。" }
            | CCONJ "和" ,
                  { explanation := "命中叛国或该版的其他活动之一。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他反革命的
              | ADJ "其他" =>
                  model securityResidual : ObjectId := ⟨"cn.constitution.art28.securityResidual"⟩ =>
                    { explanation := "这是第一分支的剩余类别，必须按所选版次核对应适用范围。" }
              | NOUN through .amended1993  -- AI 层级原文：名词短语｜反革命的
                | NOUN "反革命" =>
                    model historicalClass : ObjectId := ⟨"cn.constitution.art28.historicalClass"⟩ =>
                        { explanation := "仅沿用旧版所说的历史分类。" }
                | PART "的", { explanation := "旧版分类限定活动。" }
              | S .acl retained_from .amended1999  -- AI 层级原文：从句｜危害国家安全的
                | VERB as threat  -- AI 层级原文：动词短语｜危害国家安全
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
          | NOUN retained_from .amended1999 as crime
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
        | NOUN .obj  -- AI 层级原文：名词短语｜危害社会治安、破坏社会主义经济和其他犯罪的活动
          | VERB .adjunction .any  -- AI 层级原文：动词短语·修饰｜危害社会治安、破坏社会主义经济和其他犯罪的
            | VERB  -- AI 层级原文：动词短语｜危害社会治安
              | VERB "危害" =>
                  model publicOrderHarm : ObjectId := ⟨"cn.constitution.art28.publicOrderHarm"⟩ =>
                      { explanation := "制裁分支的治安危害；尚须有犯罪证据。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜社会治安
                | NOUN "社会" =>
                    model socialPublicOrder : ObjectId := ⟨"cn.constitution.art28.publicSphere"⟩ =>
                      { explanation := "限定第二分支的治安。" }
                | NOUN "治安" =>
                    model publicSecurity : ObjectId := ⟨"cn.constitution.art28.publicSecurity"⟩ =>
                      { explanation := "与维护一般社会秩序有所区分。" }
            | PUNCT "、"
            | VERB .conj  -- AI 层级原文：动词短语｜破坏社会主义经济
              | VERB "破坏" =>
                  model economicHarm : ObjectId := ⟨"cn.constitution.art28.economicHarm"⟩ =>
                      { explanation := "制裁分支的社会经济破坏；尚须核犯罪。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜社会主义经济
                | NOUN "社会主义" =>
                    model socialistEconomyCharacter := stateNature.ideology =>
                      { explanation := "限定被破坏的经济类型。" }
                | NOUN "经济" =>
                    model economicDomain := publicOwnershipFoundation.economicDomain =>
                      { explanation := "在依法认定外，还须核对是否指向该类经济。" }
            | CCONJ "和" ,
                  { explanation := "各活动分别取证，命中一类即可。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他犯罪
              | ADJ "其他" =>
                  model sanctionResidual : ObjectId := ⟨"cn.constitution.art28.otherCriminalActivity"⟩ =>
                    { explanation := "开放列举不意味着可以未经认定制裁。" }
              | NOUN "犯罪" =>
                  model separateCrime : ObjectId := ⟨"cn.constitution.art28.separateCrime"⟩ =>
                      { explanation := "其他犯罪类别，不把此标签当作个案有罪。" }
            | PART "的" ,
                  { explanation := "本读法要求该组活动另有犯罪证据。" }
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
          | VERB "改造" =>
              model rehabilitate : ObjectId := ⟨"cn.constitution.art28.rehabilitate"⟩ =>
                  { explanation := "与惩办分开，不认定任何具体措施。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜犯罪分子
          | NOUN "犯罪" =>
              model convicted : ObjectId := ⟨"cn.constitution.art28.convicted"⟩ =>
                  { explanation := "犯罪分子须已有相应依法认定，不能把被指控者当作罪犯。" }
          | NOUN "分子" ,
                  { explanation := "这两项的共同对象是依法认定的犯罪主体，不把被指控者当作罪犯。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicOrder

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PublicOrder

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article28] article28).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard (maintainPublicOrder.modelAt .amended1993).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .negated) == .established)
#guard (maintainPublicOrder.modelAt .amended1999).any (fun m =>
  m.expected.2.1 (.established, .negated, .established, .negated, .established) == .negated)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .undetermined) == .undetermined)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.1 (.established, .negated, .negated, .established, .established) == .established)
#guard (maintainPublicOrder.modelAt .amended2018).any (fun m =>
  m.expected.2.2.1 (.established, .established, .negated, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.2.1 (.established, .undetermined) == .undetermined)

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article28] article28 (fun site index => if ["1999-03-15", "2004-03-14", "2018-03-11"].contains site.source.provision.edition then
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    groups.contains ["叛国和其他危害国家安全的", "犯罪活动"]
  else true)).isSome
private def securityQuery (e : Edition) (named : ObjectId) (criminalStatus sanctionCrime : FactStatus) :=
  (maintainPublicOrder.modelAt e).map fun m =>
    m.expected.2.2.2.2.1 .established maintainPublicOrder.state (fun id =>
      if id == maintainPublicOrder.modernClass then criminalStatus
      else if id == named then .established else .negated) sanctionCrime

#guard (securityQuery .amended1993 maintainPublicOrder.historicalClass .negated .negated).any
  (fun r => r.1 == .established)
#guard (securityQuery .amended1999 maintainPublicOrder.historicalClass .established .negated).any
  (fun r => r.1 == .negated)
#guard (securityQuery .amended2018 maintainPublicOrder.treason .undetermined .negated).any
  (fun r => r.1 == .undetermined)
#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.1 == .undetermined && r.2.2.1.all (·.2 == .negated))
#guard (securityQuery .amended2018 maintainPublicOrder.convicted .negated .undetermined).any
  (fun r => r.2.2.1 == [(maintainPublicOrder.punish, .established),
                     (maintainPublicOrder.rehabilitate, .established)])

#guard (securityQuery .amended2018 maintainPublicOrder.publicOrderHarm .negated .undetermined).any
  (fun r => r.2.2.2 == (.duty, maintainPublicOrder.maintain, maintainPublicOrder.order, .established))

private def eraseCrimeModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == `modernClass) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node result children
#guard ((maintainPublicOrder.retainedSyntax .amended1999).join).any fun tree =>
  let bad := eraseCrimeModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (maintainPublicOrder.retainedSource.evaluate .amended1999 bad).isNone
#guard !(maintainPublicOrder.termOccurrencesAt .amended1993).any (·.spelling == "国家安全")
#guard (maintainPublicOrder.termOccurrencesAt .amended1999).any (fun t =>
  !t.declaresTerm && t.spelling == "国家安全")

private def caseId : ObjectId := ⟨"case.reviewed-record"⟩
private def misalignedCase : ObjectId := ⟨"case.other-record"⟩
private def namedPerson : ObjectId := ⟨"case.person"⟩

private def orderDutiesOn (edition : Edition) (scope : FactStatus) (who : ObjectId) (incident person : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (object : ObjectId → ObjectId → ObjectId → FactStatus)
    (recognizedCrime : ObjectId → FactStatus)
    (recognizedStatus : ObjectId → ObjectId → FactStatus) :=
  (maintainPublicOrder.modelAt edition).map fun m =>
    m.expected.2.2.2.2.2 scope who incident person classify object recognizedCrime recognizedStatus

private def reviewedCase (classified : ObjectId) (conviction : FactStatus) :=
  orderDutiesOn .amended2018 .established maintainPublicOrder.state caseId namedPerson
    (fun incident cls => if incident == caseId &&
      [maintainPublicOrder.publicOrderHarm, maintainPublicOrder.securityHarm, maintainPublicOrder.modernActivity].contains cls
      then .established else .negated)
    (fun incident act target =>
      if incident == classified &&
        ((act == maintainPublicOrder.publicOrderHarm && [maintainPublicOrder.publicSecurity, maintainPublicOrder.socialPublicOrder].contains target) ||
         (act == maintainPublicOrder.securityHarm && target == maintainPublicOrder.nationalSecurity))
      then .established else .negated)
    (fun incident => if incident == caseId then conviction else .negated)
    (fun _ _ => .undetermined)

#guard (reviewedCase caseId .established).any (fun row =>
  row.1 == .established && row.2.1 == .established && row.2.2.1.all (·.2 == .undetermined))
#guard (reviewedCase caseId .undetermined).any (fun row =>
  row.1 == .undetermined && row.2.1 == .undetermined)
#guard (reviewedCase misalignedCase .established).any (fun row =>
  row.1 == .negated && row.2.1 == .negated)

private def orderEditions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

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

open maintainPublicOrder in
#guard orderEditions.all fun e =>
  let modern := orderEditions.drop 3 |>.contains e
  ((retainedSyntax e).join).any fun tree =>
    (retainedSource.evaluate e tree).isSome &&
    (retainedSource.evaluate (if modern then .amended1993 else .amended1999) tree).isNone &&
    ((termOccurrencesAt e).any fun entry =>
      !entry.declaresTerm && entry.spelling == "国家安全") == modern

open maintainPublicOrder in
#guard orderEditions.all fun e =>
  let modern := orderEditions.drop 3 |>.contains e
  let run := fun actor category action target =>
    orderDutiesOn e .established actor caseId namedPerson
      (fun incident key => if incident == caseId && [category, action].contains key then .established else .negated)
      (fun incident act obj => if incident == caseId && act == action && obj == target then .established else .negated)
      (fun _ => .established) (fun who incident => if who == namedPerson && incident == caseId then .established else .negated)
  (run state historicalActivity historicalClass securityResidual).any (fun row =>
    row.1 == (if modern then .negated else .established)) &&
  (run state modernActivity securityHarm nationalSecurity).any (fun row =>
    row.1 == (if modern then .established else .negated)) &&
  (run state modernActivity securityHarm publicSecurity).any (fun row => row.1 == .negated) &&
  (run state sanctionActivity separateCrime sanctionResidual).any (fun row =>
    row.2.1 == .established && row.2.2.1 == [(punish, .established), (rehabilitate, .established)]) &&
  (run ⟨"other"⟩ sanctionActivity separateCrime sanctionResidual).any (fun row =>
    row.1 == .negated && row.2.1 == .negated && row.2.2.1.all (·.2 == .negated) && row.2.2.2.2.2.2 == .negated)

open maintainPublicOrder in
#guard ([.established, .undetermined, .negated] : List FactStatus).all fun proof =>
  (orderDutiesOn .amended2018 .established state caseId namedPerson
    (fun _ key => if key == economicHarm then .established else .negated)
    (fun _ act obj => if act != economicHarm then .negated
      else if obj == economicDomain then .established else if obj == socialistEconomyCharacter then proof else .negated)
    (fun _ => .established) (fun _ _ => .negated)).any fun row => row.2.1 == proof

-- 第二十八条沿用第四十条定义的概念。声明名保留历史命名空间。
#guard maintainPublicOrder.nationalSecurity ==
  CommunicationsProtection.noCommunicationInterference.nationalSecurity
#guard ([.enacted1982, .amended1988, .amended1993] : List Edition).all fun edition =>
  !(maintainPublicOrder.termOccurrencesAt edition).any (·.spelling == "国家安全")
#guard ([.amended1999, .amended2004, .amended2018] : List Edition).all fun edition =>
  let entries := (maintainPublicOrder.termOccurrencesAt edition).filter (·.spelling == "国家安全")
  entries.length == 1 && entries.all fun row =>
    !row.declaresTerm && row.term.declaration == maintainPublicOrder.nationalSecurityTerm.declaration &&
    (editionFamily.reference? edition).any (·.key == row.source.provision.edition)
-- The crime classification and the activity head are distinct actual
-- occurrences, and cannot create a model before the modern edition.
#guard [Edition.enacted1982, .amended1988, .amended1993].all fun edition =>
  (maintainPublicOrder.crime.queryAt edition).isNone
#guard [Edition.amended1999, .amended2004, .amended2018].all fun edition =>
  (maintainPublicOrder.crime.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == maintainPublicOrder.modernActivity &&
      (selected.model.expected.modifierAt? .compound).map (·.value) == some maintainPublicOrder.modernClass

-- The actual modern predication retains its own qualified security object.
#guard [Edition.enacted1982, .amended1988, .amended1993].all fun edition =>
  (maintainPublicOrder.threat.queryAt edition).isNone
#guard [Edition.amended1999, .amended2004, .amended2018].all fun edition =>
  (maintainPublicOrder.threat.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.predicate == some maintainPublicOrder.securityHarm &&
      (selected.model.expected.qualifiedObject?).any (fun target =>
        target.head == maintainPublicOrder.nationalSecurity &&
        target.qualifiers == [maintainPublicOrder.securityCountry] &&
        selected.model.expected.memberBindingsAt? .obj == some [target.headBinding.optionalObject])

CNLAW-END-TESTS -/
