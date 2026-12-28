import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：人格尊严

两句同属第三十八条第一款。第一句确认人格尊严不受侵犯；
第二句禁止对公民实施三种分别成立的行为。「用任何方法」统摄三项，
不要求先识别手段，也不把明确不属于三项的行为认定为合法。
-/

namespace CnLaw.Semantics.Constitution.PersonalityDignity

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights

formalized_article article38
  retained_from .enacted1982
  where
  | S dignityInviolable source 38 "1" model protection  -- AI 层级原文：句子｜中华人民共和国公民的人格尊严不受侵犯。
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
      | ADV "不", { explanation := "否定侵犯，确认权利。", value := .term dignityInviolable.rightModality }
      | AUX "受" .aux => model rightModality : NKind := .right =>
          { explanation := "受保护的权利确认，不预判个案。" }
      | VERB "侵犯", { explanation := "被否定的侵犯行为。" }
    | PUNCT "。"

  | S prohibitedDignityActs source 38 "1"  -- AI 层级原文：句子｜禁止用任何方法对公民进行侮辱、诽谤和诬告陷害。
    | VERB "禁止" =>
        model banModality : NKind := .prohibition =>
          { explanation := "禁止下列行为，不从本句推出具体处罚。" }
    | VERB  -- AI 层级原文：动词短语｜用任何方法对公民进行侮辱、诽谤和诬告陷害
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜用任何方法
        | ADP "用"
          , { explanation := "引出施行方式。", value := .term prohibitedDignityActs.means }
        | NOUN  -- AI 层级原文：名词短语｜任何方法
          | DET "任何" =>
              model allMethods : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "任一手段都在规范范围内；手段未查明不阻断已证行为。" }
          | NOUN "方法" =>
              model means : ObjectId := ⟨"cn.constitution.art38.means"⟩ =>
                { explanation := "三项行为共同的手段维度，不是第四种行为。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对公民
        | ADP "对"
          , { explanation := "引出行为对象。", value := .term prohibitedDignityActs.targetCitizenship }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model targetCitizenship := defineCitizenship.recognition =>
                { explanation := "三项行为共同的对象是公民；所核身份是被针对者，而非行为人。" }
      | VERB "进行" =>
          model directedConduct : (FactStatus → FactStatus → FactStatus) :=
            (fun target acted => target.and acted) =>
            { explanation := "三种行为均须针对同一公民，不另设第四种行为。" }
      | NOUN as acts  -- AI 层级原文：名词短语｜侮辱、诽谤和诬告陷害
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
      , { description := "三项各自可成立；同一受针对者的身份和行为证据共同决定本句适用。",
          formalization := fun node =>
            model prohibition :=
              (ruleFor (prohibitedDignityActs.banModality, prohibitedDignityActs.acts)
                (fun (scope, directed, observe) =>
                  Observation.onUniversal prohibitedDignityActs.allMethods
                    (FactStatus.and scope (prohibitedDignityActs.directedConduct directed
                      (FactStatus.any (prohibitedDignityActs.acts.map observe)))))) =>
            model prohibitAt :=
              (fun (Time : Type) (instant : Time) (event target : ObjectId) scope classify
                  nationalityRecord (actedAgainst : Time → ObjectId → ObjectId → ObjectId → FactStatus) =>
                prohibition.activeStatus
                  (scope,
                   Observation.subjectQualificationAt prohibitedDignityActs.targetCitizenship id
                     defineCitizenship.person
                     (defineCitizenship.nationalityState, defineCitizenship.hasNationality, defineCitizenship.nationality)
                     instant target scope classify nationalityRecord,
                   actedAgainst instant event target)) =>
            -- 单项查询只纳入指定行为。其余分支在析取中取中性值，不改变原始证据。
            model byActAt :=
              (fun time instant event target scope classify nationality evidence =>
                prohibition.effect.2.map fun act =>
                  (act, prohibitAt time instant event target scope classify nationality
                    (fun t id person key =>
                      Observation.onMember [act] key (fun member => Observation.read (t, id, person, member) evidence)))) =>
            node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PersonalityDignity


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PersonalityDignity

-- The citizenship node carries the rule from Article 33. Verify each
-- input independently, including an unknown nationality on an established person.
#guard [FactStatus.established, .negated, .undetermined].all fun scope =>
  [FactStatus.established, .negated, .undetermined].all fun person =>
    [FactStatus.established, .negated, .undetermined].all fun nationality =>
      let input := person.and nationality
      let actual := dignityInviolable.protection.activeStatus (scope, input)
      actual == scope.and (person.and nationality)

private def sentences := article38.reviewProjection.get.sentences

example : CnLaw.Semantics.Constitution.PersonalityDignity.dignityInviolable.country =
    CnLaw.Semantics.Constitution.CitizenshipAndRights.defineCitizenship.citizenshipState := rfl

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

private def right := dignityInviolable.model.expected.protection

#guard (dignityInviolable.syntax.queryRule dignityInviolable.model
  (clause_field dignityInviolable.model.Shape.protection) .established missingNationality).toOption.any fun result =>
    result.candidate.expected.positions.map (·.modality.value) == [.right] &&
    result.candidate.expected.governing.subjectBinding?.bind (·.value) == some dignityInviolable.dignity &&
    result.pending == [`citizenship] && result.status == .undetermined

#guard right.effect.positions.map (·.modality.value) == [.right]
#guard right.effect.governing.subjectBinding?.bind (·.value) == some dignityInviolable.dignity
#guard right.activeStatus (.established, knownCitizen) == .established
#guard right.activeStatus (.established, missingNationality) == .undetermined
#guard right.activeStatus (.established, noNationality) == .negated

private def ban := prohibitedDignityActs.model.expected.prohibition
private def evidenceOnly (act : ObjectId) (status : FactStatus) : ObjectId → FactStatus :=
  fun id => if act == id then status else .negated

#guard ban.effect.1 == .prohibition
#guard ban.effect.2.length == 3
#guard ban.effect.2.eraseDups.length == 3
#guard ban.effect.2.all (fun act =>
  ban.activeStatus (.established, .established, evidenceOnly act .established) == .established &&
  ban.activeStatus (.established, .established, evidenceOnly act .negated) == .negated &&
  ban.activeStatus (.established, .established, evidenceOnly act .undetermined) == .undetermined &&
  ban.activeStatus (.established, .undetermined, evidenceOnly act .established) == .undetermined &&
  ban.activeStatus (.established, .negated, evidenceOnly act .established) == .negated)
#guard ban.activeStatus (.established, .established,
  evidenceOnly ⟨"not-an-enumerated-act"⟩ .established) == .negated
#guard dignityInviolable.termEntries.get.any (fun row => row.declaresTerm && row.spelling == "人格尊严")


private def subject : ObjectId := ⟨"subject"⟩
private def other : ObjectId := ⟨"other"⟩
private def event : ObjectId := ⟨"event"⟩
private def secondEvent : ObjectId := ⟨"second-event"⟩

private def ask (atDay : Nat) (act victim : ObjectId) : FactStatus :=
  prohibitedDignityActs.prohibitAt Nat atDay act victim .established
    (fun _ _ => .established)
    (fun day person _ _ _ =>
      if day == 4 && person == subject then .established else .undetermined)
    (fun day focus person kind =>
      if day == 4 && focus == event && person == subject && kind == prohibitedDignityActs.insult
      then .established else .negated)

#guard ask 4 event subject == .established
#guard ask 4 secondEvent subject == .negated
#guard ask 5 event subject == .negated
#guard ask 4 event other == .negated
#guard prohibitedDignityActs.prohibitAt Nat 4 event other .established
    (fun _ _ => .established) (fun _ person _ _ _ =>
      if person == subject then .established else .undetermined)
    (fun _ _ _ kind => evidenceOnly prohibitedDignityActs.insult .established kind) == .undetermined

-- Check both current-edition rules against the independently generated national corpus.
private def national := CnLawNational.N.Constitution.S001.i_92.rules
#guard national.map (·.quote) ==
  ((sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation))
#guard national.map (·.kind) == (right.effect.positions.map (·.modality.value) ++ [ban.effect.1])
#guard national.all (fun r => r.cond.isEmpty && r.exc.isEmpty)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.quotation.startsWith "禁止")).all fun row =>
  row.tree.constituentSpans.any fun means =>
    spanText row means.span == "用任何方法" && means.parent.isSome &&
    row.tree.constituentSpans.any (fun target =>
      spanText row target.span == "对公民" && target.parent == means.parent) &&
    row.tree.constituentSpans.any (fun acts =>
      spanText row acts.span == "侮辱、诽谤和诬告陷害" && acts.parent == means.parent)

#print axioms prohibitedDignityActs.prohibitAt
#print axioms article38.reviewProjection.get
#guard prohibitedDignityActs.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "公民")

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
  row.source.provision.paragraph == "1" &&
    if row.source.quotation.startsWith "禁止" then
      groups.contains ["用任何方法", "对公民", "进行", "侮辱、诽谤和诬告陷害"] &&
      row.tree.subtrees.any fun node =>
        node.children.map (String.join ∘ Tree.tokens) == ["侮辱", "、", "诽谤", "和", "诬告陷害"] &&
        (node.children.filter (·.value.cat.dependency == some .conj)).map (String.join ∘ Tree.tokens) ==
          ["诽谤", "诬告陷害"]
    else
      groups.contains ["中华人民共和国公民的", "人格尊严"] && groups.contains ["人格", "尊严"]

#guard ban.effect.2 == [⟨"cn.constitution.art38.insult"⟩, ⟨"cn.constitution.art38.defamation"⟩,
  ⟨"cn.constitution.art38.falseAccusation"⟩]
#guard prohibitedDignityActs.allMethods == .universal
private def classify38 (person kind : ObjectId) : FactStatus :=
  if person == subject && kind == CitizenshipAndRights.defineCitizenship.person
  then .established else .undetermined

private def nationality38 (day : Nat) (person : ObjectId) (country : ObjectId)
    (relation kind : ObjectId) : FactStatus :=
  if day == 4 && person == subject && country == GeneralPrinciple.stateNature.subject &&
    relation == CitizenshipAndRights.defineCitizenship.hasNationality &&
    kind == CitizenshipAndRights.defineCitizenship.nationality then .established else .undetermined

private def nativeRight38 (day : Nat) (who : ObjectId) (scope : FactStatus)
    (observe : SourceBinding NKind → SourcePredicateFrame → FactStatus) :=
  let identity : QualifiedNominalEvidence :=
    ⟨who, fun _ _ => .undetermined, fun p role country =>
      if role == dignityInviolable.citizenship then
        (classify38 p CitizenshipAndRights.defineCitizenship.person).and
          (nationality38 day p country CitizenshipAndRights.defineCitizenship.hasNationality
            CitizenshipAndRights.defineCitizenship.nationality)
      else .undetermined⟩
  dignityInviolable.protection.query.evaluate (NormativeAscriptionCase.mk scope identity observe)

#guard (nativeRight38 4 subject .established (fun _ _ => .undetermined)).toOption ==
  some (.established, [(.right, [.undetermined])])
#guard (nativeRight38 5 subject .established (fun _ _ => .undetermined)).toOption ==
  some (.undetermined, [(.right, [.undetermined])])
#guard [.established, .negated, .undetermined].all fun status =>
  (nativeRight38 4 subject .established (fun _ frame =>
    ((do
      let arg ← frame.argumentAt? .nsubj
      let [member] := arg.nominalStructure | none
      let interest ← member.headBinding
      let aspect ← member.ownerAlong? [.compound]
      if interest.value == some ⟨"cn.constitution.art38.personalityDignity"⟩ &&
         aspect.value == some ⟨"cn.constitution.art38.personality"⟩
      then some status else none) : Option FactStatus).getD .undetermined)).toOption ==
    some (.established, [(.right, [status])])

-- Same lexical identities, different grammar: moving the actual protected
-- noun out of the subject must not preserve applicability.
#guard
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := dignityInviolable.syntax.fold fun label children =>
    let update := fun (c : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding) => if c.dependency == some .nsubj then { c with dependency := some .obj } else c
    let next := match label with
      | .terminal c t => .terminal (update c) t
      | .phrase c k => .phrase (update c) k
      | .trace n c => .trace n (update c)
      | .bind n c => .bind n (update c)
    RoseTree.node next children
  (changed.normativeFrameFor? ``dignityInviolable.protection) != some right.effect

private def incidents38 (day : Nat) (id target act : ObjectId) : FactStatus :=
  if day != 4 || id != event || target != subject then .undetermined
  else if act == prohibitedDignityActs.insult then .established
  else if act == prohibitedDignityActs.defamation then .negated
  else .undetermined

private def separate38 (day : Nat) (id target : ObjectId) :=
  prohibitedDignityActs.byActAt Nat day id target .established classify38 nationality38 incidents38
#guard separate38 4 event subject == [(prohibitedDignityActs.insult, .established),
  (prohibitedDignityActs.defamation, .negated), (prohibitedDignityActs.falseAccusation, .undetermined)]
#guard [separate38 5 event subject, separate38 4 secondEvent subject, separate38 4 event other].all
  (· == ban.effect.2.map (fun act => (act, .undetermined)))
#guard prohibitedDignityActs.prohibitAt Nat 4 event subject .established classify38 nationality38
  incidents38 == .established
#guard ban.effect.2.all fun selected =>
  let result := prohibitedDignityActs.byActAt Nat 4 event subject .established classify38 nationality38
    (fun _ _ _ act => if act == selected then .established else .undetermined)
  result == ban.effect.2.map (fun act => (act, if act == selected then .established else .undetermined))
CNLAW-END-TESTS -/
