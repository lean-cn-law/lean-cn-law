import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：人格尊严

两句同属第三十八条第一款。第一句确认人格尊严不受侵犯；
第二句禁止对公民实施三种分别成立的行为。「用任何方法」统摄三项，
不要求先识别手段，也不把明确不属于三项的行为认定为合法。
-/

namespace CnLaw.Semantics.Constitution.PersonalityDignity
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article38
  retained_from .enacted1982
  where
  | S dignityInviolable source 38 "1"  -- AI 层级原文：句子｜中华人民共和国公民的人格尊严不受侵犯。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国公民的人格尊严
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
        | NOUN condition citizenship  -- AI 层级原文：名词短语｜中华人民共和国公民
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
              { explanation := "公民身份所属国家。" }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenship := protectListedOwnership.citizen =>
                  { explanation := "沿用第三十三条第一款的公民认定。" }
        | PART "的", { explanation := "公民是人格尊严的享有者。", value := .term dignityInviolable.citizenship }
      | NOUN export_term personalityDignityTerm  -- AI 层级原文：名词短语｜人格尊严
        | NOUN "人格" .compound =>
            model personality : ObjectId := ⟨"cn.constitution.art38.personality"⟩ =>
              { explanation := "限定为人的人格，不是第五条社会主义法制的尊严。" }
        | NOUN "尊严" =>
            model dignity : ObjectId := ⟨"cn.constitution.art38.personalityDignity"⟩ =>
              { explanation := "此处指公民的人格尊严，不把它缩成第二句的三种行为。" }
    | VERB  -- AI 层级原文：动词短语｜不受侵犯
      | ADV "不" => model polarity : SourceOperation := .negation =>
          { explanation := "否定侵犯，确认权利。" }
      | AUX "受" .aux => model rightModality : NKind := .right =>
          { explanation := "受保护的权利确认，不预判个案。" }
      | VERB "侵犯", { explanation := "被否定的侵犯行为。" }
    | PUNCT "。"

  | S prohibitedDignityActs source 38 "1"  -- AI 层级原文：句子｜禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。
    | VERB "禁止" =>
        model banModality : NKind := .prohibition =>
          { explanation := "禁止下列行为，不从本句推出具体处罚。" }
    | VERB  -- AI 层级原文：动词短语｜用任何方法对公民进行侮辱、诽谤和诬告陷害
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜用任何方法
        | ADP "用" => model methodRole : ArgumentStructure.ThetaRole := .instrument => { explanation := "引出施行方式。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜任何方法
          | DET "任何" =>
              model allMethods : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "任一手段都在规范范围内；手段未查明不阻断已证行为。" }
          | NOUN "方法" =>
              model means : ObjectId := ⟨"cn.constitution.art38.means"⟩ =>
                { explanation := "三项行为共同的手段维度，不是第四种行为。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对公民
        | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "引出行为对象。" }
        | NOUN "公民" .obl =>
            use_term protectListedOwnership.citizenTerm =>
              model targetCitizenship := defineCitizenship.citizenClass =>
                { explanation := "三项行为共同的对象是公民；所核身份是被针对者，而非行为人。" }
      | VERB "进行", { explanation := "三种行为均须针对同一公民，不另设第四种行为。" }
      | NOUN .obj as acts  -- AI 层级原文：名词短语｜侮辱、诽谤和诬告陷害
        | VERB "侮辱" =>
            model insult : ObjectId := ⟨"cn.constitution.art38.insult"⟩ =>
              { explanation := "独立禁止项；具体事实是否构成侮辱须另有证据。" }
        | PUNCT "、"
        | VERB "诽谤" .conj =>
            model defamation : ObjectId := ⟨"cn.constitution.art38.defamation"⟩ =>
              { explanation := "独立禁止项，不以同时构成侮辱为必要条件。" }
        | CCONJ "和"
        | VERB "诬告陷害" .conj =>
            model falseAccusation : ObjectId :=
              ⟨"cn.constitution.art38.falseAccusation"⟩ =>
              { explanation := "原文中为一项，不自行拆成两个独立禁项。" }
      , { description := "三项各自可成立；同一受针对者的身份和行为证据共同决定本句适用。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PersonalityDignity


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Syntax.Tree.Impersonal
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PersonalityDignity

-- The citizenship node carries the rule from Article 33. Verify each
-- input independently, including an unknown nationality on an established person.
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def rightDb38 := History.registryFor
  [GeneralPrinciple.article1,PrivateProperty.article13,CitizenshipAndRights.article33,article38]

private def rightReport38 (e : Edition) (day : Nat) (event who : ObjectId)
    (scope member infringement : FactStatus) : Option ProtectionReport := do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) e).toOption
  let hit ← (query s `dignityInviolable).toOption
  let rule ← hit.passiveRight.toOption
  let keys ← (rule.demands day event who none).toOption
  guard keys.relation.isNone
  (rule.evaluate day event who none scope
    [(keys.membership,member),(keys.infringement,infringement)]).toOption

private def rightShape38 (e : Edition) : Bool := (show Option Bool from do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) e).toOption
  let hit ← (query s `dignityInviolable).toOption
  let rule ← hit.passiveRight.toOption
  let aspect := (← (query s `dignityInviolable.personality).toOption).cursor
  let country := (← (query s `dignityInviolable.country).toOption).cursor
  let dignity := (← (query s `dignityInviolable.dignity).toOption).cursor
  return rule.modal.modality == some .right && rule.category ==
    ⟨"cn.constitution.art38.personalityDignity"⟩ &&
    rule.interest.id == dignity.id && rule.jurisdiction.id == country.id &&
    aspect.identity == some ⟨"cn.constitution.art38.personality"⟩ &&
    aspect.node.row.grammar.dependency == some .compound &&
    aspect.parent?.map (·.id) == dignity.parent?.map (·.id) &&
    rule.plan.inputs == [rule.membership] && rule.relation.isNone
  ).getD false

#guard [FactStatus.established,.negated,.undetermined].all fun scope =>
  [FactStatus.established,.negated,.undetermined].all fun person =>
    [FactStatus.established,.negated,.undetermined].all fun nationality =>
      (rightReport38 .amended2018 4 ⟨"event"⟩ ⟨"subject"⟩ scope
        (person.and nationality) .undetermined).map (·.applicable) ==
        some (scope.and (person.and nationality))

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
  [article38] article38).getD []

#guard (show Option Bool from do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) .amended2018).toOption
  let r ← (← (query s `dignityInviolable).toOption).passiveRight.toOption
  let c ← (db.atEdition (CitizenshipAndRights.article33.key `defineCitizenship) .amended2018).toOption
  let country := (← (query c `defineCitizenship.citizenshipState).toOption).cursor
  return (country.objectId.toOption) == some r.country).getD false

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (fun row =>
  row.source.quotation == "中华人民共和国公民的人格尊严不受侵犯。" ||
    row.source.quotation == "禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。")
#guard (sentences.filter (·.source.quotation == "中华人民共和国公民的人格尊严不受侵犯。")).length == 6
#guard (sentences.filter (·.source.quotation == "禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。")).length == 6

private def knownCitizen : FactStatus := .established
private def missingNationality : FactStatus := .undetermined
private def noNationality : FactStatus := .negated

#guard (rightReport38 .amended2018 4 ⟨"event"⟩ ⟨"subject"⟩
    .established missingNationality .undetermined) ==
  some ⟨.undetermined,.undetermined⟩

#guard History.supportedEditions.all rightShape38
#guard (show Option Bool from do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) .amended2018).toOption
  let rule ← (← (query s `dignityInviolable).toOption).passiveRight.toOption
  return rule.interest.identity == some ⟨"cn.constitution.art38.personalityDignity"⟩).getD false
#guard (rightReport38 .amended2018 4 ⟨"event"⟩ ⟨"subject"⟩
  .established knownCitizen .undetermined).map (·.applicable) == some .established
#guard (rightReport38 .amended2018 4 ⟨"event"⟩ ⟨"subject"⟩
  .established missingNationality .undetermined).map (·.applicable) == some .undetermined
#guard (rightReport38 .amended2018 4 ⟨"event"⟩ ⟨"subject"⟩
  .established noNationality .undetermined).map (·.applicable) == some .negated

open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def banDb38 := History.registryFor [article38]
private def insult38 : ObjectId := ⟨"cn.constitution.art38.insult"⟩
private def defamation38 : ObjectId := ⟨"cn.constitution.art38.defamation"⟩
private def accusation38 : ObjectId := ⟨"cn.constitution.art38.falseAccusation"⟩
private def evidenceOnly (act : ObjectId) (status : FactStatus) : ObjectId → FactStatus :=
  fun id => if act == id then status else .negated

private def banView38 (e : Edition) : Option (List (NKind × ObjectId)) := do
  let db ← banDb38.toOption
  let s ← (db.atEdition (article38.key `prohibitedDignityActs) e).toOption
  let root := (← (query s `prohibitedDignityActs).toOption).cursor
  let acts ← root.prohibitedActs.toOption
  acts.mapM fun p => do
    return (← p.modal.modality, ← p.action.identity)

private def banKinds38 := (banView38 .amended2018).getD [] |>.map Prod.fst
private def banIds38 := (banView38 .amended2018).getD [] |>.map Prod.snd

private def evaluateActs38 (day : Nat) (event person : ObjectId)
    (eligible : FactStatus) (observe : ObjectId → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let db ← banDb38.toOption
  let s ← (db.atEdition (article38.key `prohibitedDignityActs) .amended2018).toOption
  let root := (← (query s `prohibitedDignityActs).toOption).cursor
  let acts ← root.prohibitedActs.toOption
  acts.mapM fun p => do
    let id ← p.action.identity
    let [key] ← (p.demands day event person).toOption | none
    let value ← (p.evaluate day event person none eligible [(key,observe id)]).toOption
    return (id,value)

-- Existential test quantification over independently evaluated acts, not an
-- additional input or a model stored in the author tree.
private def activeBan38 (scope citizen : FactStatus) (observe : ObjectId → FactStatus) : FactStatus :=
  ((evaluateActs38 4 ⟨"event"⟩ ⟨"subject"⟩ (scope.and citizen) observe).map
    (fun results => FactStatus.any (results.map Prod.snd))).getD .undetermined

#guard banKinds38 == [.prohibition,.prohibition,.prohibition]
#guard banIds38.length == 3
#guard banIds38.eraseDups.length == 3
#guard banIds38.all (fun act =>
  activeBan38 .established .established (evidenceOnly act .established) == .established &&
  activeBan38 .established .established (evidenceOnly act .negated) == .negated &&
  activeBan38 .established .established (evidenceOnly act .undetermined) == .undetermined &&
  activeBan38 .established .undetermined (evidenceOnly act .established) == .undetermined &&
  activeBan38 .established .negated (evidenceOnly act .established) == .negated)
#guard activeBan38 .established .established
  (evidenceOnly ⟨"not-an-enumerated-act"⟩ .established) == .negated
#guard (show Option Bool from do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) .amended2018).toOption
  let r ← (← (query s `dignityInviolable).toOption).passiveRight.toOption
  let parent ← r.interest.parent?
  return parent.spelling == "人格尊严" &&
    parent.node.row.exports.any (fun name => name.getString! == "personalityDignityTerm")).getD false


private def subject : ObjectId := ⟨"subject"⟩
private def other : ObjectId := ⟨"other"⟩
private def event : ObjectId := ⟨"event"⟩
private def secondEvent : ObjectId := ⟨"second-event"⟩

private def ask (atDay : Nat) (act victim : ObjectId) : FactStatus :=
  ((evaluateActs38 atDay act victim
    (if atDay == 4 && victim == subject then .established else .undetermined)
    (fun kind => if atDay == 4 && act == event && victim == subject && kind == insult38
      then .established else .negated)).map (fun rows => FactStatus.any (rows.map Prod.snd))).getD .undetermined

#guard ask 4 event subject == .established
#guard ask 4 secondEvent subject == .negated
#guard ask 5 event subject == .negated
#guard ask 4 event other == .negated
#guard ((evaluateActs38 4 event other .undetermined
    (evidenceOnly insult38 .established)).map (fun rows => FactStatus.any (rows.map Prod.snd))) ==
  some .undetermined

-- Check both current-edition rules against the independently generated national corpus.
private def national := CnLawNational.N.Constitution.S001.i_92.rules
#guard national.map (·.quote) ==
  ((sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation))
#guard national.map (·.kind) == ([.right] ++ banKinds38.eraseDups) &&
  History.supportedEditions.all rightShape38
#guard national.all (fun r => r.cond.isEmpty && r.exc.isEmpty)

private def sharedProhibition38 (e : Edition) : Bool := (show Option Bool from do
  let db ← banDb38.toOption
  let s ← (db.atEdition (article38.key `prohibitedDignityActs) e).toOption
  let root := (← (query s `prohibitedDignityActs).toOption).cursor
  let acts ← root.prohibitedActs.toOption
  let [_ , body, _] ← root.children | none
  let [means,target,perform,nominal] ← body.children | none
  guard (means.spelling == "用任何方法" && target.spelling == "对公民" &&
    perform.spelling == "进行" && nominal.spelling == "侮辱、诽谤和诬告陷害")
  return acts.map (·.action.spelling) == ["侮辱","诽谤","诬告陷害"] &&
    acts.all fun act => act.patient.spelling == "公民" &&
      act.instrument.map Cursor.spelling == some "任何方法" &&
      act.object.isNone && act.qualifier.isNone
  ).getD false

#guard History.supportedEditions.all sharedProhibition38

#print axioms CnLaw.Syntax.Static.ProhibitedAct.evaluate
#print axioms CnLaw.Syntax.Static.validate_exact
#guard (show Option Bool from do
  let db ← (History.registryFor [article38,PrivateProperty.article13]).toOption
  let s ← (db.atEdition (article38.key `prohibitedDignityActs) .amended2018).toOption
  let rule ← (← (query s `prohibitedDignityActs).toOption).cursor.prohibition.toOption
  return rule.acts.all (fun p => p.patient.spelling == "公民" &&
    p.patient.node.row.grammar.references.any (fun link =>
      match link with | .exported term => term.getString! == "citizenTerm" | _ => false) &&
    p.patient.node.row.exports.isEmpty)).getD false

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article38] article38
  (fun site index =>
    (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
      site.source.provision.paragraph == "1" &&
      if site.source.quotation.startsWith "禁止" then
        groups.contains ["用任何方法","对公民","进行","侮辱、诽谤和诬告陷害"] &&
        groups.contains ["侮辱","、","诽谤","和","诬告陷害"] &&
        (index.nodes.toList.filterMap fun node =>
          if node.row.grammar.dependency == some .conj then
            some (String.ofList (index.text.toList.drop node.first |>.take (node.stop-node.first)))
          else none) == ["诽谤","诬告陷害"]
      else groups.contains ["中华人民共和国公民的","人格尊严"] && groups.contains ["人格","尊严"])).isSome

#guard banIds38 == [insult38,defamation38,accusation38]
#guard History.supportedEditions.all fun edition =>
  (show Option Bool from do
    let db ← banDb38.toOption
    let s ← (db.atEdition (article38.key `prohibitedDignityActs) edition).toOption
    let field ← (query s `prohibitedDignityActs.allMethods).toOption
    return field.cursor.binding.bind (·.meaning) == some (.quantifier .universal)
  ).getD false
private def member38 (day : Nat) (who : ObjectId) : FactStatus :=
  if day == 4 && who == subject then .established else .undetermined

#guard rightReport38 .amended2018 4 event subject .established (member38 4 subject) .undetermined ==
  some ⟨.established,.undetermined⟩
#guard rightReport38 .amended2018 5 event subject .established (member38 5 subject) .undetermined ==
  some ⟨.undetermined,.undetermined⟩
#guard [.established,.negated,.undetermined].all fun status =>
  rightReport38 .amended2018 4 event subject .established .established status.not ==
    some ⟨.established,status⟩ && History.supportedEditions.all rightShape38

-- Same printed words are not sufficient authority for a different subject.
#guard (show Option Bool from do
  let db ← rightDb38.toOption
  let s ← (db.atEdition (article38.key `dignityInviolable) .amended2018).toOption
  let hit ← (query s `dignityInviolable).toOption
  let r ← hit.passiveRight.toOption
  let altered := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == r.subject.id then {row with grammar := {row.grammar with dependency := some .obj}}
    else row
  let prepared ← certify altered
  guard (prepared.index.text == s.record.tree.index.text && !validate s s.record.site altered)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == .amended2018 then .ok ⟨s.record.site,prepared⟩
    else db.record id edition
  let modified : Registry Edition := {db with record := alternate}
  let selected ← (modified.atEdition s.record.site.identity .amended2018).toOption
  let bad ← (query selected `dignityInviolable).toOption
  return bad.passiveRight.toOption.isNone).getD false

private def incidents38 (day : Nat) (id target act : ObjectId) : FactStatus :=
  if day != 4 || id != event || target != subject then .undetermined
  else if act == insult38 then .established
  else if act == defamation38 then .negated
  else .undetermined

private def separate38 (day : Nat) (id target : ObjectId) :=
  (evaluateActs38 day id target (if day == 4 && target == subject then .established else .undetermined)
    (incidents38 day id target)).getD []
#guard separate38 4 event subject == [(insult38, .established),
  (defamation38, .negated), (accusation38, .undetermined)]
#guard [separate38 5 event subject, separate38 4 secondEvent subject, separate38 4 event other].all
  (· == banIds38.map (fun act => (act, .undetermined)))
#guard FactStatus.any ((separate38 4 event subject).map Prod.snd) == .established
#guard banIds38.all fun selected =>
  let result := (evaluateActs38 4 event subject .established
    (fun act => if act == selected then .established else .undetermined)).getD []
  result == banIds38.map (fun act => (act, if act == selected then .established else .undetermined))
CNLAW-END-TESTS -/
