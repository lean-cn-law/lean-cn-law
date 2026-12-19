import CnLaw.Kernel.LegalModel.Attributes

/-!
# 跨专题动作概念

共享动作词项仅为旧模型保留。新模型应在条文的使用处定义动作；只有明确引用
其他条文的定义时才共享其含义。词形相同不产生引用或同义关系。下文的词组
切分工具不赋予权限，也不改变条文的适用范围。
-/
namespace CnLaw.Semantics.Shared.ActionVocabulary

/-- 抽象动作概念。复合表达可记录有序的词义成分；不从成分名单推断合取、
析取、执行顺序或实际授权。具体法律解释由调用方绑定。
构造器名称与顺序为旧模型保留，不代表术语索引选择了默认法律解释。 -/
@[legal_auxiliary "跨法抽象行为概念，不代表任何具体法定职权"]
inductive Action where
  | examine | approve | change | revoke | decide | prescribe
  | invest | leaseOut | contractOut | distribute
  | elect | appoint | remove | tiMing | tiYi | submit | file | enact | amend | supplement
  | publish | sign | issue | interpret | supervise | implement | lingDao | zhiDao | manage | assign
  | divide | prepare | execute | protect | guarantee | represent | conduct
  | receive | dispatch | recall | announce | mobilize | pardon | succeed | actTemporarily
  | preside | convene | assist | beResponsible | report | research | deliberate | draft
  | encroach | misappropriate | withhold
  | comply | preserveSecret | contact | hear | convey | serve | speak | vote
  | establish | organize | train | assess | reward | discipline | abrogate | award
  | forge | fraudulentlyClaim | sell
  | conclude | takeMeasure | pass | request | mediate
  | exerciseAuthority | exerciseDelegatedAuthority | takeOffice
  | cooperate | constrain | divideResponsibility | exerciseLegislativePower | buXuan | receiveDefense | translate | useLanguageInProceedings
  | postpone | extend | poHuai
  | suspendPayment | withholdPayment | appropriate | divert
  deriving DecidableEq, Repr

/-- AI: The legacy tag remains available to callers, but its old uses must
be disambiguated against the original source. -/
@[match_pattern, deprecated "Legacy action tag. Define the action at the provision node, or cite its defining provision explicitly."
  (since := "2026-12-17")]
abbrev Action.lead : Action := .lingDao

/-- AI: Record the pinyin constructor, the English alias, and the literal Chinese term. -/
structure ActionNaming where
  pinyin : Lean.Name
  english : Lean.Name
  chinese : String
  value : Action

def ActionNaming.lexical (row : ActionNaming) : CnLaw.Lexical.Definition :=
  ⟨row.pinyin, row.pinyin.getString!, row.english.getString!, row.chinese, "action"⟩

/-- AI: Exact constructor inventory from before pinyin registration was introduced.
Kept unchanged for compatibility; new legal actions belong at their provision nodes. -/
private def preRegistrationActions : List Lean.Name :=
  [``Action.examine, ``Action.approve, ``Action.change, ``Action.revoke, ``Action.decide,
   ``Action.prescribe, ``Action.invest, ``Action.leaseOut, ``Action.contractOut, ``Action.distribute,
   ``Action.elect, ``Action.appoint, ``Action.remove, ``Action.submit, ``Action.file,
   ``Action.enact, ``Action.amend, ``Action.supplement, ``Action.publish, ``Action.sign,
   ``Action.issue, ``Action.interpret, ``Action.supervise, ``Action.implement, ``Action.manage,
   ``Action.assign, ``Action.divide, ``Action.prepare, ``Action.execute, ``Action.protect,
   ``Action.guarantee, ``Action.represent, ``Action.conduct, ``Action.receive, ``Action.dispatch,
   ``Action.recall, ``Action.announce, ``Action.mobilize, ``Action.pardon, ``Action.succeed,
   ``Action.actTemporarily, ``Action.preside, ``Action.convene, ``Action.assist, ``Action.beResponsible,
   ``Action.report, ``Action.research, ``Action.deliberate, ``Action.draft, ``Action.encroach,
   ``Action.misappropriate, ``Action.withhold, ``Action.comply, ``Action.preserveSecret, ``Action.contact,
   ``Action.hear, ``Action.convey, ``Action.serve, ``Action.speak, ``Action.vote,
   ``Action.establish, ``Action.organize, ``Action.train, ``Action.assess, ``Action.reward,
   ``Action.discipline, ``Action.abrogate, ``Action.award, ``Action.forge, ``Action.fraudulentlyClaim,
   ``Action.sell, ``Action.conclude, ``Action.takeMeasure, ``Action.pass, ``Action.request,
   ``Action.mediate, ``Action.exerciseAuthority, ``Action.exerciseDelegatedAuthority, ``Action.takeOffice, ``Action.cooperate,
   ``Action.constrain, ``Action.divideResponsibility, ``Action.exerciseLegislativePower, ``Action.receiveDefense, ``Action.translate,
   ``Action.useLanguageInProceedings, ``Action.postpone, ``Action.extend, ``Action.suspendPayment, ``Action.withholdPayment,
   ``Action.appropriate, ``Action.divert]

open Lean Elab Command in
/-- AI: Reject incomplete or conflicting tables during ordinary compilation. -/
private def validateActionNames (actionNames : List ActionNaming) : CommandElabM Unit := do
  let env ← getEnv
  let some (.inductInfo action) := env.find? ``Action |
    throwError "Action is not an inductive type"
  let pinyin := actionNames.map (·.pinyin)
  let english := actionNames.map (·.english)
  let chinese := actionNames.map (·.chinese)
  unless pinyin.eraseDups.length == pinyin.length do
    throwError "duplicate pinyin action name"
  unless english.eraseDups.length == english.length do
    throwError "duplicate English action alias"
  unless chinese.eraseDups.length == chinese.length do
    throwError "duplicate original Chinese action term"
  if chinese.any (·.isEmpty) then
    throwError "missing original Chinese action term"
  for ctor in action.ctors do
    unless pinyin.contains ctor || preRegistrationActions.contains ctor do
      throwError "new action {ctor} must register its pinyin name, English alias and original Chinese term"
  for row in actionNames do
    unless action.ctors.contains row.pinyin do
      throwError "{row.pinyin} is not a canonical action constructor"
    unless env.contains row.english do
      throwError "missing English alias {row.english} for {row.pinyin}"
    liftTermElabM do
      unless ← Meta.isDefEq (mkConst row.pinyin) (mkConst row.english) do
        throwError "{row.english} is not an alias for {row.pinyin}"

declare_syntax_cat actionNamingRow
syntax ident ident str : actionNamingRow
syntax (name := sharedActionNamesCmd) "shared_action_names " ident " := " "[" actionNamingRow,* "]" : command

open Lean in
macro_rules
  | `(shared_action_names $table:ident := [$[$rows:actionNamingRow],*]) => do
    let mut aliases : Array (TSyntax `command) := #[]
    let mut entries : Array (TSyntax `term) := #[]
    for row in rows do
      let `(actionNamingRow| $pinyin:ident $english:ident $chinese:str) := row |
        Macro.throwErrorAt row "expected pinyin, English alias and original Chinese term"
      let pinyinId := mkIdentFrom pinyin (``Action ++ pinyin.getId)
      let englishId := mkIdentFrom english (`Action ++ english.getId)
      aliases := aliases.push (← `(@[match_pattern] abbrev $englishId : Action := $pinyinId))
      let pinyinName := quote pinyinId.getId
      let englishName := quote (``Action ++ english.getId)
      entries := entries.push (← `(⟨$pinyinName, $englishName, $chinese, $pinyinId⟩))
    let data ← `(def $table : List ActionNaming := [$entries,*])
    let catalogue := mkIdentFrom table (table.getId.str "definitions")
    let exportDecl ← `(@[lexical_catalogue] def $catalogue : List CnLaw.Lexical.Definition :=
      ($table).map ActionNaming.lexical)
    let validation ← `(run_cmd validateActionNames $table)
    pure (mkNullNode (((aliases.push data).push validation |>.push exportDecl).map (·.raw)))

/- Compatibility inventory for the previously registered names. Do not add
provision-local terms to this table. -/
shared_action_names actionNames := [
  poHuai undermine "破坏",
  lingDao exerciseLeadership "领导",
  zhiDao provideGuidance "指导",
  tiMing nominate "提名",
  tiYi propose "提议",
  buXuan electReplacement "补选"]

instance : CnLaw.Lexical.Identity Action :=
  ⟨fun value => (actionNames.find? (·.value == value)).map ActionNaming.lexical⟩

@[legal_auxiliary "动作身份稳定；各条文绑定的解释可随适用时点变化"]
abbrev TemporalAction := CnLaw.LegalModel.TemporalConcept Action

/-- 只在调用者明示的有限前缀中选择唯一最长词组。复合表达的原子词项
仍由专题映射提供；不存在已核对词组或候选不唯一时保留未知。 -/
@[legal_auxiliary "有限表驱动的词组切分，不从自然语言判定法律含义"]
def leadingWords (forms : List (String × List String)) (text : String) :
    Option (List String × String) := do
  let found := forms.filterMap fun (phrase, words) =>
    (text.dropPrefix? phrase).map fun rest => (phrase.length, words, rest.toString)
  let longest := found.foldl (fun n item => max n item.1) 0
  let [(_, words, rest)] := found.filter (fun item => item.1 == longest) | none
  return (words, rest)

-- Static compatibility metadata; the inventory parser does not execute commands.
-- The vocabulary regression checks that this notice covers every existing constructor and alias.
attribute [deprecated
  "Legacy shared action. Define the action at its provision node, or explicitly cite its defining provision."
  (since := "2026-12-18")]
  Action.examine Action.approve Action.change Action.revoke Action.decide
  Action.prescribe Action.invest Action.leaseOut Action.contractOut Action.distribute
  Action.elect Action.appoint Action.remove Action.tiMing Action.tiYi
  Action.submit Action.file Action.enact Action.amend Action.supplement
  Action.publish Action.sign Action.issue Action.interpret Action.supervise
  Action.implement Action.lingDao Action.zhiDao Action.manage Action.assign
  Action.divide Action.prepare Action.execute Action.protect Action.guarantee
  Action.represent Action.conduct Action.receive Action.dispatch Action.recall
  Action.announce Action.mobilize Action.pardon Action.succeed Action.actTemporarily
  Action.preside Action.convene Action.assist Action.beResponsible Action.report
  Action.research Action.deliberate Action.draft Action.encroach Action.misappropriate
  Action.withhold Action.comply Action.preserveSecret Action.contact Action.hear
  Action.convey Action.serve Action.speak Action.vote Action.establish
  Action.organize Action.train Action.assess Action.reward Action.discipline
  Action.abrogate Action.award Action.forge Action.fraudulentlyClaim Action.sell
  Action.conclude Action.takeMeasure Action.pass Action.request Action.mediate
  Action.exerciseAuthority Action.exerciseDelegatedAuthority Action.takeOffice Action.cooperate Action.constrain
  Action.divideResponsibility Action.exerciseLegislativePower Action.buXuan Action.receiveDefense Action.translate
  Action.useLanguageInProceedings Action.postpone Action.extend Action.poHuai Action.suspendPayment
  Action.withholdPayment Action.appropriate Action.divert Action.undermine Action.exerciseLeadership
  Action.provideGuidance Action.nominate Action.propose Action.electReplacement

end CnLaw.Semantics.Shared.ActionVocabulary
