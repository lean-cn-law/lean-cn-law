import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

/-!
# 宪法总纲：专业人才与知识分子

培养对象的服务方向与知识分子在现代化建设中的作用分别落在原句各自层级。
「创造条件」和「发挥作用」有目的关联，不确认某人已作出贡献或已获任职资格。
-/
namespace CnLaw.Semantics.Constitution.ProfessionalTalent

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article23
  retained_from .enacted1982
  where
  | S developTalent source 23 "1"
    -- AI 层级原文：句子｜国家培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "培养、扩大队伍及创造条件均为国家层面的职责。" }
    | VERB model modality : NKind := .duty
      -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才，扩大知识分子的队伍，创造条件，充分发挥他们在社会主义现代化建设中的作用
      | VERB as trainingFrame  -- AI 层级原文：动词短语｜培养为社会主义服务的各种专业人才
        | VERB "培养" =>
            model train : ObjectId := ⟨"cn.constitution.art23.train"⟩ =>
              { explanation := "以各种专业人才为培养对象。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜为社会主义服务的各种专业人才
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜为社会主义服务的
            , { description := "服务方向直接限定本项培养对象，不自动改写下文的知识分子类别。" }
            | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为社会主义
              | ADP "为", { explanation := "引出服务的对象。" }
              | NOUN "社会主义" .obl =>
                  model serviceObject := stateNature.ideology =>
                    { explanation := "作为培养对象的服务方向，不加在扩大队伍上。" }
            | VERB "服务" =>
                model service : ObjectId := ⟨"cn.constitution.art23.service"⟩ =>
                  { explanation := "服务方向直接限定专业人才，不自动限定知识分子类别。" }
            | PART "的", { explanation := "服务方向限定所培养的人才。" }
          | DET "各种" .det =>
              model trainingScope : ScopeQuantifier := .universal =>
                { explanation := "对适用专业种类逐项考虑，不指定名额。" }
          | NOUN export_term professionalsTerm  -- AI 层级原文：名词短语｜专业人才
            | ADJ "专业" .amod =>
                model professionalCharacter : ObjectId := ⟨"cn.constitution.art23.professionalCharacter"⟩ =>
                  { explanation := "限定人才的专业性质，不把它和知识分子概念等同。" }
            | NOUN "人才" =>
                model professionals : ObjectId := ⟨"cn.constitution.art23.professionals"⟩ =>
                  { explanation := "培养对象不因「各种」成为封闭专业名单，也不等同于知识分子队伍。" }
        , { description := "培养须与其服务方向相合；不把这个条件移到扩大队伍或发挥作用。" }
      | PUNCT "，"
      | VERB .conj as expansionFrame  -- AI 层级原文：动词短语｜扩大知识分子的队伍
        | VERB "扩大" =>
            model expand : ObjectId := ⟨"cn.constitution.art23.expand"⟩ =>
              { explanation := "扩大知识分子队伍，不视为某人的任职资格。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜知识分子的队伍
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜知识分子的
            | NOUN "知识分子" export_term intellectualsTerm =>
                model intellectuals : ObjectId := ⟨"cn.constitution.art23.intellectuals"⟩ =>
                  { explanation := "被扩大的队伍所指人员类别；不按某一个职业或学历自动认定身份。" }
            | PART "的", { explanation := "知识分子限定队伍的构成。" }
          | NOUN "队伍" =>
              model intellectualBody : ObjectId := ⟨"cn.constitution.art23.intellectualBody"⟩ =>
                { explanation := "扩大的是知识分子的整体队伍，而非提升某个个人的资格。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜创造条件，充分发挥他们在社会主义现代化建设中的作用
        | VERB  -- AI 层级原文：动词短语｜创造条件
          | VERB "创造" =>
              model enable : ObjectId := ⟨"cn.constitution.art23.enable"⟩ =>
                { explanation := "创造条件与后项发挥作用有目的关系。" }
          | NOUN "条件" .obj =>
              model conditions : ObjectId := ⟨"cn.constitution.art23.enablingConditions"⟩ =>
                { explanation := "为后项发挥作用创造条件；不由此确定给付、岗位或既有贡献。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜充分发挥他们在社会主义现代化建设中的作用
          | ADV "充分" =>
              model fully : ObjectId := ⟨"cn.constitution.art23.fully"⟩ =>
                { explanation := "仅修饰发挥，不把充分解释为培养人数或扩大规模的门槛。" }
          | VERB "发挥" =>
              model exercise : ObjectId := ⟨"cn.constitution.art23.exerciseRole"⟩ =>
                { explanation := "发挥作用是创造条件所支持的目标，不证明作用已经实现。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜他们在社会主义现代化建设中的作用
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜他们在社会主义现代化建设中的
              | PRON "他们" as referent,
                  { explanation := "默认就近回指知识分子；宽读另纳入前项人才，不能因此把两个类别等同。"
                    referentReadings := [
                      ⟨none, [`developTalent.intellectuals], "默认就近回指知识分子"⟩,
                      ⟨some `professionalsAndIntellectuals, [`developTalent.professionals, `developTalent.intellectuals], "宽读同时涵盖前项专业人才"⟩] }
              | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在社会主义现代化建设中
                | ADP "在",
                    { explanation := "与中共同引出发挥作用的场域。", value := .term developTalent.modernization }
                | NOUN  -- AI 层级原文：名词短语｜社会主义现代化建设
                  | NOUN "社会主义" =>
                      model modernizationIdeology := stateNature.ideology =>
                        { explanation := "修饰建设语境，不能同前句服务对象混成一个条件。" }
                  | NOUN "现代化" =>
                      model modernizationGoal : ObjectId := ⟨"cn.constitution.art23.modernizationGoal"⟩ =>
                        { explanation := "限定建设的目标方面，与个人已完成的工作分开。" }
                  | NOUN "建设" =>
                      model modernization : ObjectId := ⟨"cn.constitution.art23.modernization"⟩ =>
                        { explanation := "作用发生的社会主义现代化建设语境。" }
                | ADP "中", { explanation := "与在共同限定作用的场域。", value := .term developTalent.modernization }
              | PART "的", { explanation := "限定所发挥的是谁的作用。", value := .term developTalent.referent }
              , { description := "「他们」默认承接知识分子的队伍；宽读同时涵盖前项专业人才。" }
            | NOUN "作用" =>
                model role : ObjectId := ⟨"cn.constitution.art23.modernizationRole"⟩ =>
                  { explanation := "发挥作用发生在社会主义现代化建设中的制度性目标。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProfessionalTalent

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«023-ProfessionalTalent»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

namespace CheckSelected23
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence ProfessionalTalent
private def registry23 := (History.registryFor [GeneralPrinciple.article1,EthnicRelations.article4,ProfessionalTalent.article23]).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article23] article23).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private structure Talent where
  actor : ObjectId
  kind : NKind
  train : ObjectId
  category : ObjectId
  specialty : ObjectId
  service : ObjectId
  beneficiary : ObjectId
  expand : ObjectId
  body : ObjectId
  member : ObjectId
  enable : ObjectId
  conditions : ObjectId
  exercise : ObjectId
  role : ObjectId
  degree : ObjectId
  setting : ObjectId
  facets : List ObjectId
  referents : List ObjectId

private def talent {db : Registry Edition} {k : ProvisionId} (s : Selected db k)
    (reading : Option Lean.Name) : Option Talent := do
  let train ← (← loc s `developTalent.train).predication.toOption
  let expansion ← (← loc s `developTalent.expand).predication.toOption
  let enable ← (← loc s `developTalent.enable).predication.toOption
  let exercise ← (← loc s `developTalent.exercise).predication.toOption
  guard ([expansion,enable,exercise].all fun p => p.subject.id == train.subject.id && p.modality == train.modality)
  let [relative,det,professionals] ← train.object.children | none
  guard (relative.node.row.grammar.dependency == some .acl && relative.node.row.grammar.adjunction &&
    det.node.row.grammar.dependency == some .det && (← det.binding).meaning == some (.quantifier .universal))
  let [prep,service,_] ← relative.children | none
  let (_,recipient) ← prep.adposition .obl
  let [owner,body] ← expansion.object.children | none
  guard (owner.node.row.grammar.dependency == some .nmod)
  let [member,_] ← owner.children | none
  let [degree,verb,obj] ← (← exercise.predicate.parent?).children | none
  guard (verb.id == exercise.predicate.id && obj.id == exercise.object.id)
  let [context,role] ← obj.children | none
  let [pronoun,domain,_] ← context.children | none
  let [_,scope,_] ← domain.children | none
  let [ideology,goal,setting] ← scope.children | none
  let refs ← (← (pronoun.referents reading).toOption).mapM idAt
  return ⟨← idAt train.subject,← train.modality,← idAt train.predicate,← idAt professionals,
    ← idAt (← professionals.role .amod),← idAt service,← idAt recipient,
    ← idAt expansion.predicate,← idAt body,← idAt member,← idAt enable.predicate,← idAt enable.object,
    ← idAt exercise.predicate,← idAt role,← idAt degree,← idAt setting,← [ideology,goal].mapM idAt,refs⟩

private def read23 (choice : Option Lean.Name := none) (e : Edition := .amended2018) := do
  let db ← registry23
  talent (← (db.atEdition (article23.key `developTalent) e).toOption) choice

private def training23 (scope : FactStatus) (actor trainee : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (serves : ObjectId → ObjectId → ObjectId → FactStatus) : Option (FactStatus × ObjectId) := do

  let d ← read23 none
  return (FactStatus.all [scope,FactStatus.ofBool (actor == d.actor),
    classify trainee d.category d.specialty,serves trainee d.service d.beneficiary],d.train)
private def expansion23 (actor : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option FactStatus := do

  let d ← read23 none
  return (FactStatus.ofBool (d.actor == actor)).and (evidence d.expand d.body d.member)

#guard (read23 none).any (·.kind == .duty)
#guard (read23 none).any fun d => d.referents == [d.member]
#guard (read23 none).any fun d => !d.referents.contains d.category
#guard (read23 none).any fun d => d.conditions != d.role
private def onlyProfessional (id : ObjectId) : FactStatus :=
  if id == (⟨"cn.constitution.art23.professionals"⟩ : ObjectId) then .established else .negated

private def roleFor (choice : Option Lean.Name) := do
  let d ← read23 choice
  return (d.setting,d.role,FactStatus.any (d.referents.map onlyProfessional))
#guard (roleFor none) ==
  some ((⟨"cn.constitution.art23.modernization"⟩ : ObjectId), (⟨"cn.constitution.art23.modernizationRole"⟩ : ObjectId),
    .negated)
#guard (roleFor (some `professionalsAndIntellectuals)) ==
  some ((⟨"cn.constitution.art23.modernization"⟩ : ObjectId), (⟨"cn.constitution.art23.modernizationRole"⟩ : ObjectId),
    .established)
#guard (roleFor (some `unknown)).isNone
#guard training23 .established (⟨"cn-prc"⟩ : ObjectId) ⟨"case.coarse"⟩
   (fun _ category _ => onlyProfessional category)
   (fun _ id _ => if id == (⟨"cn.constitution.art23.service"⟩ : ObjectId) then .undetermined else .negated)
  == some (.undetermined, (⟨"cn.constitution.art23.train"⟩ : ObjectId))

#guard History.supportedEditions.all fun e => (do
  let db ← registry23
  let s ← (db.atEdition (article23.key `developTalent) e).toOption
  let a ← (s.term `developTalent.professionalsTerm).toOption
  let b ← (s.term `developTalent.intellectualsTerm).toOption
  return a.origin.spelling == "专业人才" && b.origin.spelling == "知识分子" : Option Bool) == some true
#guard (read23 none).any fun d => (d.enable,d.conditions,d.exercise,d.role) ==
  ((⟨"cn.constitution.art23.enable"⟩ : ObjectId), (⟨"cn.constitution.art23.enablingConditions"⟩ : ObjectId),
    (⟨"cn.constitution.art23.exerciseRole"⟩ : ObjectId), (⟨"cn.constitution.art23.modernizationRole"⟩ : ObjectId))

private def trainedPerson : ObjectId := ⟨"case.professional"⟩
#guard training23 .established (⟨"cn-prc"⟩ : ObjectId) trainedPerson
  (fun candidate category facet =>
    if candidate == trainedPerson && category == (⟨"cn.constitution.art23.professionals"⟩ : ObjectId) &&
      facet == (⟨"cn.constitution.art23.professionalCharacter"⟩ : ObjectId) then .established else .negated)
  (fun candidate action target =>
    if candidate == trainedPerson && action == (⟨"cn.constitution.art23.service"⟩ : ObjectId) &&
      target == (⟨"cn.constitution.socialism"⟩ : ObjectId) then .undetermined else .negated)
  == some (.undetermined, (⟨"cn.constitution.art23.train"⟩ : ObjectId))

#guard (read23 none).any fun d => d.body == (⟨"cn.constitution.art23.intellectualBody"⟩ : ObjectId) &&
  d.member == (⟨"cn.constitution.art23.intellectuals"⟩ : ObjectId)
#guard (read23 none).any fun d => d.role == (⟨"cn.constitution.art23.modernizationRole"⟩ : ObjectId) &&
  d.setting == (⟨"cn.constitution.art23.modernization"⟩ : ObjectId)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article23] article23 (fun site index => index.text == site.source.quotation &&
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    groups.contains ["创造条件", "，", "充分发挥他们在社会主义现代化建设中的作用"])).isSome

#guard expansion23 (⟨"cn-prc"⟩ : ObjectId) (fun act body group =>
  if act == (⟨"cn.constitution.art23.expand"⟩ : ObjectId) &&
    body == (⟨"cn.constitution.art23.intellectualBody"⟩ : ObjectId) &&
    group == (⟨"cn.constitution.art23.intellectuals"⟩ : ObjectId) then .undetermined else .negated)
    == some .undetermined

#guard expansion23 ⟨"other"⟩ (fun _ _ _ => .established) == some .negated &&
  training23 .established ⟨"other"⟩ trainedPerson (fun _ _ _ => .established)
    (fun _ _ _ => .established) == some (.negated, (⟨"cn.constitution.art23.train"⟩ : ObjectId))

#guard History.supportedEditions.all fun e => (read23 none e).any fun d =>
  d.actor == (⟨"cn-prc"⟩ : ObjectId) && d.train == (⟨"cn.constitution.art23.train"⟩ : ObjectId) &&
    d.category == (⟨"cn.constitution.art23.professionals"⟩ : ObjectId) &&
  d.specialty == (⟨"cn.constitution.art23.professionalCharacter"⟩ : ObjectId) &&
    d.service == (⟨"cn.constitution.art23.service"⟩ : ObjectId) &&
    d.beneficiary == (⟨"cn.constitution.socialism"⟩ : ObjectId) &&
  d.expand == (⟨"cn.constitution.art23.expand"⟩ : ObjectId) &&
    d.body == (⟨"cn.constitution.art23.intellectualBody"⟩ : ObjectId) &&
    d.member == (⟨"cn.constitution.art23.intellectuals"⟩ : ObjectId) &&
  d.facets == [(⟨"cn.constitution.socialism"⟩ : ObjectId),(⟨"cn.constitution.art23.modernizationGoal"⟩ : ObjectId)] &&
  (read23 (some `professionalsAndIntellectuals) e).any (fun x => x.referents == [(⟨"cn.constitution.art23.professionals"⟩ : ObjectId),(⟨"cn.constitution.art23.intellectuals"⟩ : ObjectId)])

#guard History.supportedEditions.all fun e => (do
  let db ← registry23
  let s ← (db.atEdition (article23.key `developTalent) e).toOption
  let p ← (← loc s `developTalent.train).predication.toOption
  changedLabel (← p.object.role .acl) (fun g => {g with dependency := some .obj})
    (fun edited => some (talent edited none).isSome) : Option Bool) == some true
private def supported (issuer : ObjectId) (choice : Option Lean.Name) (expected : ObjectId) (missing : ObjectId) :=

  (read23 choice).map fun d =>
    FactStatus.all [FactStatus.ofBool (issuer == d.actor),FactStatus.any (d.referents.map onlyProfessional),
      FactStatus.ofBool (d.enable == expected &&
        d.conditions == ⟨"cn.constitution.art23.enablingConditions"⟩ &&
        d.exercise == ⟨"cn.constitution.art23.exerciseRole"⟩ && d.role == ⟨"cn.constitution.art23.modernizationRole"⟩ &&
        d.setting == ⟨"cn.constitution.art23.modernization"⟩ && d.degree == ⟨"cn.constitution.art23.fully"⟩),
      FactStatus.all ((d.degree :: d.facets).map fun f => if f == missing then .undetermined else .established)]
#guard
  let broad := some `professionalsAndIntellectuals
  supported (⟨"cn-prc"⟩ : ObjectId) broad (⟨"cn.constitution.art23.enable"⟩ : ObjectId) (⟨"cn.constitution.art23.train"⟩ : ObjectId) == some .established &&
  supported (⟨"cn-prc"⟩ : ObjectId) none (⟨"cn.constitution.art23.enable"⟩ : ObjectId) (⟨"cn.constitution.art23.train"⟩ : ObjectId) == some .negated &&
  supported (⟨"cn-prc"⟩ : ObjectId) (some `unknown) (⟨"cn.constitution.art23.enable"⟩ : ObjectId) (⟨"cn.constitution.art23.train"⟩ : ObjectId) == none &&
  supported ⟨"other"⟩ broad (⟨"cn.constitution.art23.enable"⟩ : ObjectId) (⟨"cn.constitution.art23.train"⟩ : ObjectId) == some .negated &&
  [(⟨"cn.constitution.art23.train"⟩ : ObjectId),
    (⟨"cn.constitution.art23.expand"⟩ : ObjectId)].all (fun act => supported (⟨"cn-prc"⟩ : ObjectId) broad act (⟨"cn.constitution.art23.train"⟩ : ObjectId) == some .negated) &&
  [(⟨"cn.constitution.art23.fully"⟩ : ObjectId), (⟨"cn.constitution.art23.modernizationGoal"⟩ : ObjectId),
    (⟨"cn.constitution.socialism"⟩ : ObjectId)].all fun aspect =>
    supported (⟨"cn-prc"⟩ : ObjectId) broad (⟨"cn.constitution.art23.enable"⟩ : ObjectId) aspect == some .undetermined
end CheckSelected23
CNLAW-END-TESTS -/
