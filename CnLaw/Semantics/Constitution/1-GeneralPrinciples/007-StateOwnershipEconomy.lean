import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：国有经济的地位与保障

1993 年以「国有经济」替换两处「国营经济」，同时把首句关于全民所有制经济
的说明由系词结构改为「即」引导的同位说明。分别记录字面、说明方式与主导地位，
不从改字直接推出国有和国营在全部法律中等义或相斥。
-/
namespace CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article7
  retained_from .enacted1982
  where
  | S economicRole source 7 "1"  -- AI 层级原文：句子｜国营经济是社会主义全民所有制经济，是国民经济中的主导力量。
      ({ conclusion := "以版内表述说明全民所有制属性及其在国民经济中的主导地位。",
         scopeNote := "不推断国营、国有的跨法同义或主体资产的实际归属。" })
    | NOUN through .amended1988 export_term stateRunEconomyTerm  -- AI 层级原文：名词短语｜国营经济
      | ADJ "国营" .amod =>
          model stateRun : ObjectId := ⟨"cn.constitution.art7.stateRunEconomy"⟩ =>
            { explanation := "旧版「国营」修饰经济，可按「国家经营」理解。「国」在此是经营主体的简称，不等于国家类别的定义，不据此确认具体经营者或资产归属。" }
      | NOUN "经济" =>
          model stateRunEconomyHead := publicOwnershipFoundation.economicDomain =>
            { explanation := "中心词指经济领域，经营或所有的限定仍以本版原文为准。" }
    | NOUN retained_from .amended1993 export_term stateOwnedEconomyTerm  -- AI 层级原文：名词短语｜国有经济
      | ADJ "国有" .amod =>
          model stateOwned : ObjectId := ⟨"cn.constitution.art7.stateOwnedEconomy"⟩ =>
            { explanation := "「国有」修饰经济，结合本句「即社会主义全民所有制经济」可读作「国家所有」。这里的「国」指向所有关系的主体，不确定具体资产权属或实际经营者。" }
      | NOUN "经济" =>
          model stateOwnedEconomyHead := publicOwnershipFoundation.economicDomain =>
              { explanation := "沿用经济领域的范围，国有是本版所有制表述。" }
    | VERB category NOUN .appos retained_from .amended1993  -- AI 层级原文：动词短语｜是社会主义全民所有制经济
      | VERB through .amended1988 as copula  -- AI 层级原文：动词短语｜是
        | AUX "是" =>
            model equality : ObjectId := ⟨"cn.constitution.art7.ownershipIsPredicated"⟩ =>
              { explanation := "旧版以系词「是」说明全民所有制经济的属性。" }
      | VERB retained_from .amended1993 as apposition  -- AI 层级原文：动词短语｜，即
        | PUNCT "，"
        | ADV "即" =>
            model explanation : ObjectId := ⟨"cn.constitution.art7.ownershipApposition"⟩ =>
              { explanation := "「即」引出对国有经济的同位说明，后一句法主干仍是「是……主导力量」。" }
      | NOUN  -- AI 层级原文：名词短语｜社会主义全民所有制经济
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm as socialist =>
              { explanation := "限定版内所说的全民所有制经济，不推断存量资产的归属。" }
        | NOUN .adjunction use_term publicOwnershipFoundation.ownershipByAllTerm  -- AI 层级原文：名词短语·修饰｜全民所有制
          | NOUN "全民" =>
              model allPeopleHolder := publicOwnershipFoundation.allPeopleOwner =>
                  { explanation := "复用第六条对全民归属的表达，不确认个人持有份额。" }
          | NOUN "所有制" =>
              model ownership := publicOwnershipFoundation.ownershipByAll =>
                { explanation := "沿用第六条全民所有制概念；此处限定所说明的经济。" }
        | NOUN "经济" =>
            model ownershipEconomyHead := publicOwnershipFoundation.economicDomain =>
                { explanation := "经济是被说明其所有制的对象，不替换前面的主体。" }
    | PUNCT "，"
    | VERB as leadership  -- AI 层级原文：动词短语｜是国民经济中的主导力量
      | AUX "是" =>
          model leadershipLink : ObjectId := ⟨"cn.constitution.art7.hasLeadingRole"⟩ =>
              { explanation := "第二个「是」表达在国民经济中的主导地位，不是前面的所有制说明。" }
      | NOUN as scopedForce  -- AI 层级原文：名词短语｜国民经济中的主导力量
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜国民经济中的
          | NOUN export_term nationalEconomyTerm  -- AI 层级原文：名词短语｜国民经济
            | NOUN "国民" =>
                model nationalScope := stateNature.subject =>
                    { explanation := "限定为全国层面的经济范围，不取作一个行业或具名经济组织。" }
            | NOUN "经济" =>
                model context : ObjectId := ⟨"cn.constitution.art7.nationalEconomy"⟩ =>
                  { explanation := "主导地位的整体范围，不等同为某单个行业或单位。" }
          | ADP "中",
                  { explanation := "主导地位在国民经济范围内成立，不改换为经济体自身或特定行业。" }
          | PART "的",
                  { explanation := "把国民经济这一范围接到整个主导力量短语。" }
        | NOUN  -- AI 层级原文：名词短语｜主导力量
          | ADJ "主导" =>
              model leadingCharacter : ObjectId := ⟨"cn.constitution.art7.leadingCharacter"⟩ =>
                  { explanation := "「主导」限定地位，不是唯一或排他的力量。" }
          | NOUN "力量" =>
              model leading : ObjectId := ⟨"cn.constitution.art7.leadingForce"⟩ =>
                { explanation := "规定主导地位；未给出持股比例、市场份额或排他条件。" }
    | PUNCT "。"

  | S protectEconomy source 7 "1"  -- AI 层级原文：句子｜国家保障国营经济的巩固和发展。
      ({ conclusion := "国家保障当版所指经济的巩固及发展。",
         scopeNote := "保障义务不指派具体机关或措施。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家承担保障义务，不指定个案承担机构。" }
    | VERB  -- AI 层级原文：动词短语｜保障国营经济的巩固和发展
      | VERB "保障" =>
          model guarantee : NKind := .duty =>
              { explanation := "国家的保障义务，覆盖巩固和发展；不指定具体机关或措施。" }
      | NOUN .obj as aspects  -- AI 层级原文：名词短语｜国营经济的巩固和发展
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国营经济的
          , { adjunctDistribution := .distributive }
          | NOUN "国营经济" through .amended1988 use_term economicRole.stateRunEconomyTerm
          | NOUN "国有经济" retained_from .amended1993 use_term economicRole.stateOwnedEconomyTerm
          | PART "的", { explanation := "巩固和发展都属于当版所指经济，不仅限定巩固。" }
        | NOUN as both  -- AI 层级原文：名词短语｜巩固和发展
          | NOUN "巩固" =>
              model secure : ObjectId := ⟨"cn.constitution.art7.consolidation"⟩ =>
                { explanation := "保障的一个方面，不与「发展」等同。" }
          | CCONJ "和", { explanation := "巩固与发展并列，同受保障。" }
          | NOUN "发展" .conj =>
              model develop : ObjectId := ⟨"cn.constitution.art7.development"⟩ =>
                { explanation := "保障的另一方面，不预设政策路径或具体投资。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateOwnershipEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw.Semantics.Constitution.Tests.Sources
private def inputs7 := [article1,article4,article6,article7]
private def old7 (e : Edition) : Bool := [.enacted1982,.amended1988].contains e
private def id7 (s : String) : ObjectId := ⟨"cn.constitution.art7." ++ s⟩
private def states7 : List FactStatus := [.established,.negated,.undetermined]
private def word7 (e : Edition) := if old7 e then "国营经济" else "国有经济"
private def term7 (e : Edition) := if old7 e then `economicRole.stateRunEconomyTerm else `economicRole.stateOwnedEconomyTerm
private def termOther7 (e : Edition) := if old7 e then `economicRole.stateOwnedEconomyTerm else `economicRole.stateRunEconomyTerm
private def model7 (e : Edition) := if old7 e then `economicRole.stateRun else `economicRole.stateOwned
private def source7 := (HistoricalCorpus.checkedSites inputs7 article7).getD []
#guard source7.length == 12
#guard History.supportedEditions.all fun e => (HistoricalCorpus.checkedSitesAt inputs7 article7 e).any fun sites =>
  sites.map (·.source.provision.paragraph) == ["1","1"] && sites.map (·.source.quotation) ==
    [word7 e ++ (if old7 e then "是" else "，即") ++ "社会主义全民所有制经济，是国民经济中的主导力量。",
    "国家保障" ++ word7 e ++ "的巩固和发展。"]

private def role7 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs7).toOption
  let s ← (db.atEdition (article7.key `economicRole) e).toOption
  let root := (← (query s `economicRole).toOption).cursor
  let [subject,explanatory,comma,leadingSentence,stop] ← root.children | none
  let [adjective,head] ← subject.children | none
  let [marker,qualification] ← explanatory.children | none
  let [ideology,ownership,domain] ← qualification.children | none
  let [all,owned] ← ownership.children | none
  let [pred,sup] ← leadingSentence.children | none
  let [scope,position] ← sup.children | none
  let [national,within,possessive] ← scope.children | none
  let [nationalScope,context] ← national.children | none
  let [quality,leading] ← position.children | none
  let expected := if old7 e then id7 "stateRunEconomy" else id7 "stateOwnedEconomy"
  let reference ← (ownership.resolve `publicOwnershipFoundation.ownershipByAllTerm).toOption
  let canonicalAll := (← (query reference.target `publicOwnershipFoundation.ownershipByAll).toOption).cursor
  let socialism ← (ideology.resolve `stateNature.socialismTerm).toOption
  let linkName := if old7 e then `economicRole.equality else `economicRole.explanation
  let link := (← (query s linkName).toOption).cursor
  guard (subject.spelling == word7 e && adjective.identity == some expected &&
    adjective.id == (← (query s (model7 e)).toOption).id && adjective.node.row.grammar.dependency == some .amod &&
    head.identity == some ⟨"cn.constitution.art6.economicDomain"⟩ && domain.identity == head.identity &&
    (explanatory.node.row.grammar.dependency == some .appos) == !old7 e &&
    marker.spelling == (if old7 e then "是" else "，即") && link.node.start >= marker.node.start && link.id ≤ marker.id &&
    link.identity == some (if old7 e then id7 "ownershipIsPredicated" else id7 "ownershipApposition") &&
    (query s (if old7 e then `economicRole.stateOwned else `economicRole.stateRun)).toOption.isNone &&
    (query s (if old7 e then `economicRole.explanation else `economicRole.equality)).toOption.isNone &&
    socialism.target.edition == e && socialism.targetKey == article1.key `stateNature &&
    reference.target.edition == e && reference.targetKey == article6.key `publicOwnershipFoundation &&
    reference.origin.node.start ≤ canonicalAll.id && canonicalAll.id ≤ reference.origin.id &&
    owned.identity == canonicalAll.identity && owned.identity == some ⟨"cn.constitution.art6.ownershipByAllPeople"⟩ &&
    all.identity == some ⟨"cn.constitution.art6.allPeopleOwner"⟩ &&
    pred.identity == some (id7 "hasLeadingRole") && scope.node.row.grammar.adjunction &&
    within.spelling == "中" && possessive.spelling == "的" && nationalScope.identity == some ⟨"cn-prc"⟩ &&
    context.identity == some (id7 "nationalEconomy") && quality.identity == some (id7 "leadingCharacter") &&
    leading.identity == some (id7 "leadingForce") && comma.spelling == "，" && stop.spelling == "。")
  let idx := s.record.tree.index
  let g ← Geometry.ofIndex idx
  let exports := idx.nodes.toList.zipIdx.filterMap fun (node,i) => if node.row.exports.isEmpty then none else (g.positions[i]?).map g.text
  return exports.contains (word7 e) && !(exports.contains (if old7 e then "国有经济" else "国营经济")) && exports.contains "国民经济"
  ).getD false
#guard History.supportedEditions.all role7

private def protection7 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs7).toOption
  let s ← (db.atEdition (article7.key `protectEconomy) e).toOption
  let root := (← (query s `protectEconomy).toOption).cursor
  let [state,group,_] ← root.children | none
  let [guarantee,object] ← group.children | none
  let [scope,aspects] ← object.children | none
  let [economy,possessive] ← scope.children | none
  let [secure,conjunction,develop] ← aspects.children | none
  let frame ← guarantee.predication.toOption
  let t ← frame.targets.toOption
  let [first,second] := t | none
  let ref ← (economy.resolve (term7 e)).toOption
  let kind := (← (query ref.target (model7 e)).toOption).cursor
  let stateRef ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  let expected := if old7 e then id7 "stateRunEconomy" else id7 "stateOwnedEconomy"
  guard (frame.subject.id == state.id && frame.object.id == object.id && frame.modality == some .duty &&
    stateRef.target.edition == e && stateRef.targetKey == article4.key `protectionAndRelations && stateRef.origin.identity == some ⟨"cn-prc"⟩ &&
    ref.target.edition == e && ref.targetKey == article7.key `economicRole && ref.origin.spelling == word7 e &&
    ref.origin.node.start ≤ kind.id && kind.id ≤ ref.origin.id && kind.identity == some expected &&
    (economy.resolve (termOther7 e)).toOption.isNone && possessive.spelling == "的" && conjunction.spelling == "和" &&
    scope.node.row.grammar.adjunction && scope.node.row.grammar.dependency == some .nmod &&
    first.member.id == secure.id && second.member.id == develop.id && first.member.id != second.member.id &&
    first.member.identity == some (id7 "consolidation") && second.member.identity == some (id7 "development") &&
    first.modifiers.map (·.id) == [scope.id] && second.modifiers.map (·.id) == [scope.id])
  return states7.all fun force => states7.all fun firstStatus => states7.all fun secondStatus =>
    let evidence := fun (m action member : Cursor s) => if m.id != scope.id || action.id != guarantee.id then .undetermined
      else if member.id == secure.id then firstStatus else if member.id == develop.id then secondStatus else .undetermined
    first.evaluate force evidence == force.and firstStatus && second.evaluate force evidence == force.and secondStatus
  ).getD false
#guard History.supportedEditions.all protection7

private def sameVersion7 (a b : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs7).toOption
  for owner in [`economicRole,`protectEconomy] do
    let key := article7.key owner
    let current ← (db.atEdition key a).toOption
    let other ← (db.atEdition key b).toOption
    guard ((current.record.tree.rows == other.record.tree.rows) == (old7 a == old7 b) &&
      validate current other.record.site other.record.tree.rows == (a == b))
  return true).getD false
#guard History.supportedEditions.all fun a => History.supportedEditions.all (sameVersion7 a)

private def archive7 : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs7).toOption
  for owner in [`economicRole,`protectEconomy] do
    let key := article7.key owner
    let chosen ← (db.atEdition key .amended1993).toOption
    let other ← (db.atEdition key .amended1988).toOption
    let missing : Registry Edition := {db with corpus := fun _ _ => none}
    let wrong : Registry Edition := {db with corpus := fun id ref => if id == key then some other.record.site else db.corpus id ref}
    let swapped : CnLaw.Syntax.Static.Record Label Bindings := ⟨chosen.record.site,other.record.tree⟩
    let alternate (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && e == .amended1993 then .ok swapped else db.record id e
    let wrongTree : Registry Edition := {db with record := alternate}
    guard ((missing.atEdition key .amended1993).toOption.isNone &&
      (wrong.atEdition key .amended1993).toOption.isNone && (wrongTree.atEdition key .amended1993).toOption.isNone &&
      !(validate chosen other.record.site other.record.tree.rows) && (db.atEdition key .amended1980).toOption.isNone)
  return (History.registryFor (article7 :: inputs7)).toOption.isNone).getD false
#guard archive7

private def mutate7 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs7).toOption
  let protectKey := article7.key `protectEconomy
  let s ← (db.atEdition protectKey e).toOption
  let root := (← (query s `protectEconomy).toOption).cursor
  let [state,verb,_] ← root.children | none
  let [guarantee,object] ← verb.children | none
  let [scope,group] ← object.children | none
  let [cite,_] ← scope.children | none
  let [_,_,develop] ← group.children | none
  for mode in List.range 5 do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if mode == 0 && i == develop.id then {r with grammar.dependency := some .obj}
      else if mode == 1 && i == state.id then {r with grammar.dependency := some .obj}
      else if mode == 2 && i == guarantee.id then {r with value := none}
      else if mode == 3 && i == cite.id then {r with grammar.references := [.exported (termOther7 e)]}
      else if mode == 4 && i == scope.id then {r with grammar.distribution := .unresolved}
      else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == protectKey && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition protectKey e).toOption
    let changed ← (query chosen `protectEconomy.guarantee).toOption
    if mode == 0 then
      guard ((changed.cursor.predication.toOption.bind (fun p => p.targets.toOption)).all (fun targets => targets.length != 2))
    else if mode == 1 then guard changed.cursor.predication.toOption.isNone
    else if mode == 2 then guard ((changed.cursor.predication.toOption.bind Predication.modality).isNone)
    else if mode == 3 then
      let newCite ← Cursor.at? chosen cite.id
      guard ((newCite.resolve (term7 e)).toOption.isNone && (newCite.resolve (termOther7 e)).toOption.isNone)
    else guard ((changed.cursor.predication.toOption.bind (fun p => p.targets.toOption)).all (fun ts => !(ts.all fun t => t.modifiers.any (·.id == scope.id))))
  return true).getD false
#guard History.supportedEditions.all mutate7
CNLAW-END-TESTS -/
