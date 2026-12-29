import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 华侨、归侨和侨眷的权利与利益

「正当」与「合法」各限于所在的保护分句。按人、事项、身份和保护对象
分别取证，不在本条推定身份取得条件，也不把保护职责当作已经履行。
-/

namespace CnLaw.Semantics.Constitution.OverseasChinese
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article50
  retained_from .enacted1982
  where
  | S protectOverseas source 50 "1"
    -- AI 层级原文：句子｜中华人民共和国保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益。
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as country =>
        { explanation := "两个保护分句共用的国家主体。" }
    | VERB as branches  -- AI 层级原文：动词短语｜保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益
      | VERB  -- AI 层级原文：动词短语｜保护华侨的正当的权利和利益
        | VERB "保护" => model abroadDuty : NKind := .duty => { explanation := "保护华侨的正当权利与利益。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜华侨的正当的权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜华侨的
            | NOUN "华侨" export_term overseasTerm =>
                model overseas : ObjectId := ⟨"cn.constitution.art50.overseas"⟩ =>
                  { explanation := "首个保护分句的权利和利益归属者。" }
            | PART "的", { explanation := "限定两类保护对象的归属。", value := .term protectOverseas.overseas }
            , { description := "归属限定分别作用于两项。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜正当的权利和利益
            | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜正当的
              | ADJ "正当" =>
                  model legitimate : ObjectId := ⟨"cn.constitution.art50.legitimate"⟩ =>
                    { explanation := "华侨的权利和利益均受此限定。" }
              | PART "的", { explanation := "修饰整个并列短语。", value := .term protectOverseas.legitimate }
              , { description := "资格限定分别作用于两项。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜权利和利益
              | NOUN "权利" =>
                  model right : ObjectId := ⟨"cn.constitution.art50.right"⟩ =>
                    { explanation := "权利存否不由利益推定。" }
              | CCONJ "和", { explanation := "并列两类保护对象。" }
              | NOUN "利益" .conj =>
                  model interest : ObjectId := ⟨"cn.constitution.art50.interest"⟩ =>
                    { explanation := "利益与权利分别取证。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜保护归侨和侨眷的合法的权利和利益
        | VERB "保护" =>
            model domesticDuty : NKind := .duty =>
              { explanation := "保护归侨和侨眷的合法权利与利益。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜归侨和侨眷的合法的权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜归侨和侨眷的
            | NOUN  -- AI 层级原文：名词短语｜归侨和侨眷
              | NOUN "归侨" export_term returneeTerm =>
                  model returnee : ObjectId := ⟨"cn.constitution.art50.returnee"⟩ =>
                    { explanation := "归侨身份须单独取证。" }
              | CCONJ "和",
                { explanation := "归侨与侨眷并列，不要求一人兼具两种身份。" }
              | NOUN "侨眷" .conj export_term relativeTerm =>
                  model relative : ObjectId := ⟨"cn.constitution.art50.relative"⟩ =>
                    { explanation := "侨眷身份不能由归侨身份直接推出。" }
            | PART "的", { explanation := "限定两类保护对象的归属。" }
            , { description := "归属限定分别作用于两项。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜合法的权利和利益
            | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜合法的
              | ADJ "合法" =>
                  model lawful : ObjectId := ⟨"cn.constitution.art50.lawful"⟩ =>
                    { explanation := "归侨和侨眷的权利和利益均受此限定。" }
              | PART "的", { explanation := "修饰整个并列短语。", value := .term protectOverseas.lawful }
              , { description := "资格限定分别作用于两项。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜权利和利益
              | NOUN "权利" => model localRight := protectOverseas.right => { explanation := "权利存否不由利益推定。" }
              | CCONJ "和", { explanation := "并列两类保护对象。" }
              | NOUN "利益" .conj =>
                  model localInterest := protectOverseas.interest =>
                    { explanation := "利益与权利分别取证。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.OverseasChinese

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.QualifiedCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.OverseasChinese
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article50] article50).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open protectOverseas

-- i_117 只有一项合并义务。分支的受益人、限定和取证范围由下文分别核验。
private def national50 := CnLawNational.N.Constitution.S001.i_117.rules
#guard national50.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national50.map (·.kind) == [.duty] &&
  protectOverseas.branches.map (·.modality?) == [some .duty, some .duty]
#guard protectOverseas.branches.all fun frame =>
  frame.subjectBinding?.bind (·.value) == some protectOverseas.country &&
    frame.membersAt? .obj == some [protectOverseas.right,protectOverseas.interest]
#guard (protectOverseas.branches.map (·.source)).eraseDups.length == 2
#guard protectOverseas.syntax.predicateFramesFor? ``protectOverseas.branches == some protectOverseas.branches
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article50] article50 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["保护","华侨的正当的权利和利益"] &&
      parts.contains ["华侨的","正当的权利和利益"] &&
      parts.contains ["正当的","权利和利益"] &&
      parts.contains ["保护","归侨和侨眷的合法的权利和利益"] &&
      parts.contains ["归侨和侨眷的","合法的权利和利益"] &&
      parts.contains ["归侨","和","侨眷"] && parts.contains ["合法的","权利和利益"] &&
      parts.count ["权利","和","利益"] == 2
)).isSome

private def event50 : ObjectId := ⟨"event"⟩
private def person50 : ObjectId := ⟨"claimant"⟩
private def actual50 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def state50 (actor : ObjectId) := actual50 (actor == GeneralPrinciple.stateNature.subject)
private def statuses50 : List FactStatus := [.established,.negated,.undetermined]
private def cases50 := [(overseas, legitimate), (returnee, lawful), (relative, lawful)]
private def objects50 := [protectOverseas.right, interest]
#guard (cases50.map Prod.fst).eraseDups.length == 3 && legitimate != lawful &&
  protectOverseas.right != interest

-- The actual source order is two overseas items, then each of the
-- two domestic items with its two independently qualified owners.
private def expected50 := [(overseas, protectOverseas.right), (overseas, interest),
  (returnee, protectOverseas.right), (relative, protectOverseas.right),
  (returnee, interest), (relative, interest)]

private def native50 (event person actor : ObjectId) scope
    (byActor : ObjectId → FactStatus) (member : ObjectId → ObjectId → ObjectId → FactStatus)
    (qualified : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  let facts : ScopedQualifiedMemberCase :=
    { scope := scope
      holder := ⟨actor, fun actual country => if actual == country then byActor actual else .undetermined,
        fun _ _ _ => .undetermined⟩
      memberRole := .obj
      qualifierRole := .nmod
      referent := fun _ => some person
      identity := fun governor edge actual =>
        if governor.subjectBinding?.bind (·.value) == some protectOverseas.country then
          member event actual edge.modifier.value else .undetermined
      qualification := fun edge q actual =>
        qualified event actual edge.modifier.value q.modifier.value edge.governed.value
      reference := fun _ => none
      observe := fun modality content edge actual =>
        if modality.value == .duty then
          match content.subjectBinding?.bind (·.value) with
          | some country => observed event country actual edge.modifier.value edge.governed.value
          | none => .undetermined
        else .undetermined }
  protectOverseas.branches.query.evaluate facts

private def protectionAt50 (event person : ObjectId) scope byActor member qualified observed :=
  (native50 event person protectOverseas.country scope byActor member qualified observed).toOption.map fun branches =>
    branches.flatMap fun (_,reports) => reports.map fun report =>
      (report.edge.modifier.value, report.edge.governed.value, report.applicability, report.observation)

#guard
  (native50 event50 person50 protectOverseas.country .established state50
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established)
    (fun _ _ _ _ _ => .undetermined)).toOption.any fun branches =>
      branches.map (·.1) == [.established,.established] &&
      branches.map (·.2.length) == [2,4] &&
      branches.all (fun (_, reports) => reports.all fun report =>
        report.modality.value == .duty && report.applicability == .established &&
          report.observation == .undetermined) &&
      ((branches.flatMap (fun (_, reports) => reports.map fun r =>
        (r.predicate.source, r.edge.governed.source, r.edge.modifier.source))).eraseDups.length == 6)

-- 每次只给一个身份、一个限定下的一项权利或利益提供证据。
private def test50 (holder criterion item : ObjectId) (membership qualification performance : FactStatus) :=
  protectionAt50 event50 person50 .established state50
    (fun e p k => if e == event50 && p == person50 && k == holder then membership else .undetermined)
    (fun e p k q t => if e == event50 && p == person50 && k == holder && q == criterion &&
      t == item then qualification else .undetermined)
    (fun e a p k t => if e == event50 && state50 a == .established && p == person50 &&
      k == holder && t == item then performance else .undetermined)

#guard cases50.all fun (holder, criterion) => objects50.all fun item =>
  statuses50.all fun m => statuses50.all fun q => statuses50.all fun performed =>
    test50 holder criterion item m q performed ==
      some (expected50.map fun (group, target) =>
        let who := if holder == group then m else FactStatus.undetermined
        let here := holder == group && item == target
        (group, target, who.and (if here then q else .undetermined),
          if here then performed else .undetermined))

#guard cases50.all fun (holder, criterion) => objects50.all fun item =>
  let wrong := if criterion == lawful then legitimate else lawful
  (test50 holder wrong item .established .established .undetermined).any fun reports =>
    reports.all (fun (_, _, due, _) => due == .undetermined)

-- 两种身份都成立时，归侨的合法性和实际保护证据均不能转给侨眷。
#guard (protectionAt50 event50 person50 .established state50
    (fun _ _ _ => .established) (fun _ _ k _ _ => actual50 (k == returnee))
    (fun _ _ _ k _ => actual50 (k == returnee))).any fun reports =>
      reports.all (fun (k, _, due, doneStatus) => due == actual50 (k == returnee) && doneStatus == actual50 (k == returnee))
#guard (protectionAt50 event50 person50 .established (fun _ => .negated)
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established)
    (fun _ _ _ _ _ => .undetermined)).any fun reports =>
  reports.all (fun (_, _, due, _) => due == .negated)
#guard (protectionAt50 event50 person50 .established state50
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .undetermined)
    (fun _ _ _ _ _ => .established)).any fun reports =>
  reports.all (fun (_, _, due, _) => due == .undetermined)

-- Wrong actor, same lexical rights: do not borrow the state's identity.
#guard (native50 event50 person50 person50 .established state50
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established)
    (fun _ _ _ _ _ => .undetermined)).toOption.any fun branches =>
      branches.all (fun (due, reports) => due == .undetermined &&
        reports.all (·.applicability == .undetermined))
-- A stale branch value cannot validate after moving the actual owner role.
#guard
  let original := protectOverseas.branches.query
  let changed : ClauseTree LegalModel.ReviewTypeBinding := original.tree.fold fun label children =>
    let update (cat : ClauseCategory LegalModel.ReviewTypeBinding) :=
      if cat.dependency == some .nmod then { cat with dependency := some .amod } else cat
    let next := match label with
      | .terminal c token => .terminal (update c) token
      | .phrase c kind => .phrase (update c) kind
      | .trace n c => .trace n (update c)
      | .bind n c => .bind n (update c)
    RoseTree.node next children
  changed.predicateFramesFor? original.name != some original.value
CNLAW-END-TESTS -/
