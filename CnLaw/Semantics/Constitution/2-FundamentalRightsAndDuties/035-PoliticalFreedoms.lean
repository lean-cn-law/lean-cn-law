import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 宪法第二章：言论、出版、集会、结社、游行、示威的自由

第三十五条自 1982 年宪法以来正文未改。本句以中华人民共和国公民为主语，
以「有」引出六项并列自由；六项分别进入同一项权利规则，互不替代，
也不以行使其中一项为另一项条件。条文未在本句设置许可或例外条件；
具体行使仍须核对其他法律的适用范围。

-/
namespace CnLaw.Semantics.Constitution.PoliticalFreedoms

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)

formalized_article article35
  retained_from .enacted1982
  where
  | S politicalFreedoms source 35 "1"
    -- AI 层级原文：句子｜中华人民共和国公民有言论、出版、集会、结社、游行、示威的自由。
    model entitlement := (politicalFreedoms.freedomsByActivity.map Prod.fst)
    | NOUN condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" => use_term stateNature.prcTerm as country =>
          { explanation := "限定公民身份所属国家。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "六项自由的共同适用主体；不把特定活动的参加者当作公民的定义。" }
    | VERB  -- AI 层级原文：动词短语｜有言论、出版、集会、结社、游行、示威的自由
      model freedomsByActivity : (List (ObjectId × ObjectId)) :=
        [(⟨"cn.constitution.art35.freedomOfSpeech"⟩, politicalFreedoms.speech),
            (⟨"cn.constitution.art35.freedomOfPublication"⟩, politicalFreedoms.publication),
            (⟨"cn.constitution.art35.freedomOfAssembly"⟩, politicalFreedoms.assembly),
            (⟨"cn.constitution.art35.freedomOfAssociation"⟩, politicalFreedoms.association),
            (⟨"cn.constitution.art35.freedomOfProcession"⟩, politicalFreedoms.procession),
            (⟨"cn.constitution.art35.freedomOfDemonstration"⟩, politicalFreedoms.demonstration)]
      | VERB "有" =>
          model entitlementRelation : (FactStatus → FactStatus → FactStatus) :=
            (fun inScope citizen => inScope.and citizen) =>
            { explanation := "连接公民主体与六项自由，不等于已实际行使某项自由。" }
      | NOUN export_term speechFreedomTerm ["言论", "自由"] export_term publicationFreedomTerm ["出版", "自由"]
        -- AI 层级原文：名词短语｜言论、出版、集会、结社、游行、示威的自由
        export_term assemblyFreedomTerm ["集会", "自由"]
        export_term associationFreedomTerm ["结社", "自由"]
        export_term processionFreedomTerm ["游行", "自由"]
        export_term demonstrationFreedomTerm ["示威", "自由"]
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜言论、出版、集会、结社、游行、示威的
          | NOUN "言论" export_term speechTerm =>
              model speech : ObjectId := ⟨"cn.constitution.art35.speech"⟩ =>
                { explanation := "表达意见的内容或活动，不等于其法律保障。" }
          | PUNCT "、"
          | VERB "出版" .conj export_term publicationTerm =>
              model publication : ObjectId := ⟨"cn.constitution.art35.publication"⟩ =>
                { explanation := "出版活动，不等于出版自由本身。" }
          | PUNCT "、"
          | VERB "集会" .conj export_term assemblyTerm =>
              model assembly : ObjectId := ⟨"cn.constitution.art35.assembly"⟩ =>
                { explanation := "集会活动，不由此认定特定集会已经举行或获准。" }
          | PUNCT "、"
          | VERB "结社" .conj export_term associationTerm =>
              model association : ObjectId := ⟨"cn.constitution.art35.association"⟩ =>
                { explanation := "结社活动，不由此认定特定组织已经登记或成立。" }
          | PUNCT "、"
          | VERB "游行" .conj export_term processionTerm =>
              model procession : ObjectId := ⟨"cn.constitution.art35.procession"⟩ =>
                { explanation := "游行活动，与集会、示威分别识别。" }
          | PUNCT "、"
          | VERB "示威" .conj export_term demonstrationTerm =>
              model demonstration : ObjectId := ⟨"cn.constitution.art35.demonstration"⟩ =>
                { explanation := "示威活动，与集会、游行分别识别。" }
          | PART "的", { explanation := "六项并列活动一起限定自由。", value := .term politicalFreedoms.freedomHead }
        | NOUN "自由" =>
            model freedomHead : ObjectId := ⟨"cn.constitution.art35.politicalFreedoms"⟩ =>
              { explanation := "六项并列动作共同修饰「自由」。" }
      , { description :=
            "六项以顿号并列，共用「的」修饰中心语「自由」；六项分别写入同一权利效果，互不设定前提。",
          formalization := fun node =>
            model freedomCategory := politicalFreedoms.freedomHead =>
            model freedomFor : Observation.MemberQualification :=
              (Observation.qualifiedMember politicalFreedoms.entitlement id politicalFreedoms.citizen) =>
            model freedomOf :
              (ObjectId → ObjectId → FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) →
                Option (NKind × ObjectId × FactStatus)) :=
              (fun holder activity scope identity => do
                let (right, _) ← freedomsByActivity.find? (·.2 == activity)
                return (.right, right, freedomFor right scope (identity holder politicalFreedoms.country))) =>
            model protectionInCase :
              (ObjectId → ObjectId → ObjectId → FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun holder activity event scope identity evidence =>
                match freedomOf holder activity scope identity with
                | some (_, right, applies) =>
                  applies.and (evidence holder event activity freedomCategory right)
                | none => .negated) => node }
    | PUNCT "。"

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.PoliticalFreedoms

private def sentences := article35.reviewProjection.get.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (fun row =>
  row.source.quotation == "中华人民共和国公民有言论、出版、集会、结社、游行、示威的自由。")

private def freedomRule := politicalFreedoms.entitlement
#guard freedomRule.activeStatus (.established, .established) == .established
#guard freedomRule.activeStatus (.established, .negated) == .negated
#guard freedomRule.activeStatus (.negated, .established) == .negated
#guard freedomRule.activeStatus (.established, .undetermined) == .undetermined
#guard freedomRule.activeStatus (.undetermined, .established) == .undetermined

#guard freedomRule.effect.map (·.key) == [
  "cn.constitution.art35.freedomOfSpeech", "cn.constitution.art35.freedomOfPublication",
  "cn.constitution.art35.freedomOfAssembly", "cn.constitution.art35.freedomOfAssociation",
  "cn.constitution.art35.freedomOfProcession", "cn.constitution.art35.freedomOfDemonstration"]

private def spanText (row : SentenceProjection) (bounds : Nat × Nat) : String :=
  ((row.source.quotation.drop bounds.1).take (bounds.2 - bounds.1)).toString

#guard sentences.all fun row =>
  row.tree.constituentSpans.any fun modifier =>
    spanText row modifier.span == "言论、出版、集会、结社、游行、示威的" &&
    modifier.parent.isSome && row.tree.constituentSpans.any (fun head =>
      spanText row head.span == "自由" && head.parent == modifier.parent)

private def query := politicalFreedoms.model.expected.freedomFor
#guard freedomRule.effect.all (fun freedom =>
  query freedom .established (fun key =>
    if key == politicalFreedoms.citizen then .established else .negated) == .established)
#guard freedomRule.effect.all (fun freedom =>
  query freedom .established (fun key =>
    if key == politicalFreedoms.citizen then .undetermined else .established) == .undetermined)
#guard query ⟨"unlisted-freedom"⟩ .established (fun _ => .established) == .negated
-- A caller-supplied rule may select a different effect at the same source.
-- Qualification must still follow the requested member of that actual rule.
#guard freedomRule.effect.all fun right =>
  let without := { freedomRule with effect := freedomRule.effect.filter (· != right) }
  let only := { freedomRule with effect := [right] }
  Observation.ruleOnMember without id right (fun _ => (.established, .established)) == .negated &&
    Observation.ruleOnMember only id right (fun _ => (.established, .undetermined)) == .undetermined

private def scopeEditions35 : List CnLaw.Semantics.Constitution.Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

#guard scopeEditions35.all fun edition =>
  (article35 edition).any fun sentence =>
    sentence.model.quotation == politicalFreedoms.model.quotation &&
    freedomRule.effect.all (fun item => query item .established (fun _ => .undetermined) == .undetermined) &&
    query ⟨"unlisted-freedom"⟩ .established (fun _ => .established) == .negated

#guard politicalFreedoms.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "公民")

private def associations := politicalFreedoms.model.expected.freedomsByActivity
#guard (politicalFreedoms.syntax.fieldOccurrence? ``politicalFreedoms.freedomsByActivity).any fun (_, owner) =>
  String.join (owner.components.map (·.text)) == "有言论、出版、集会、结社、游行、示威的自由"
#guard (clause_field politicalFreedoms.model.Shape.freedomsByActivity).select
    { politicalFreedoms.model.expected with freedomsByActivity := [] } == []
#guard associations.length == 6
#guard associations.all (fun (freedom, activity) => freedom != activity)
#guard associations.all (fun (_, activity) =>
  query activity .established (fun _ => .established) == .negated)
#guard ["言论", "出版", "集会", "结社", "游行", "示威"].all (fun word =>
  politicalFreedoms.termEntries.get.any (fun row => row.declaresTerm && row.spelling == word))

private def wordNames := ["言论", "出版", "集会", "结社", "游行", "示威"]
#guard wordNames.all (fun word =>
  politicalFreedoms.termEntries.get.any (fun row => row.declaresTerm &&
    row.spelling == word ++ "自由" && row.sourceSegments.map (·.text) == [word, "自由"]))
#guard (politicalFreedoms.termEntries.get.filter (fun row => row.declaresTerm &&
  row.spelling == "言论自由")).all (fun row => row.sourceSegments.map (·.firstToken) == [3, 15])

open CnLaw.Objects CnLaw.Semantics.Constitution
#guard associations.map (·.2.key) == [
  "cn.constitution.art35.speech", "cn.constitution.art35.publication",
  "cn.constitution.art35.assembly", "cn.constitution.art35.association",
  "cn.constitution.art35.procession", "cn.constitution.art35.demonstration"]
#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  groups.contains ["中华人民共和国公民", "有言论、出版、集会、结社、游行、示威的自由", "。"] &&
  groups.contains ["言论", "、", "出版", "、", "集会", "、", "结社", "、", "游行", "、", "示威", "的"]
#guard wordNames.zipIdx.all fun (word, idx) =>
  let terms := politicalFreedoms.termEntries.get.filter (·.declaresTerm)
  terms.any (fun e => e.spelling == word && e.firstToken == 3 + 2 * idx && e.tokenCount == 1) &&
  terms.any (fun e => e.spelling == word ++ "自由" &&
    e.sourceSegments.map (·.firstToken) == [3 + 2 * idx, 15])

private def holder35 : ObjectId := ⟨"case.speaker"⟩
private def citizen35 (holder : ObjectId) (nation : ObjectId) (kind : ObjectId) : FactStatus :=
  if holder == holder35 && nation == GeneralPrinciple.stateNature.subject &&
     kind == PrivateProperty.protectListedOwnership.citizen then .established else .undetermined

#guard associations.all fun (right, activity) =>
  politicalFreedoms.freedomOf holder35 activity .established citizen35 == some (.right, right, .established) &&
  politicalFreedoms.freedomOf ⟨"other"⟩ activity .established citizen35 == some (.right, right, .undetermined) &&
  politicalFreedoms.freedomOf holder35 right .established citizen35 == none

-- 只有同一人、同一活动、同一场合、相应自由的个案证据才能作答。
private def speechCase (act event : ObjectId) (status : FactStatus) :=
  politicalFreedoms.protectionInCase holder35 act event .established citizen35
    fun who occasion activity head right =>
      if who == holder35 && occasion == ⟨"case.address"⟩ && activity == politicalFreedoms.speech &&
        head == ⟨"cn.constitution.art35.politicalFreedoms"⟩ &&
        right == ⟨"cn.constitution.art35.freedomOfSpeech"⟩ then status else .undetermined
#guard [.established, .negated, .undetermined].all fun status =>
  speechCase politicalFreedoms.speech ⟨"case.address"⟩ status == status
#guard speechCase politicalFreedoms.publication ⟨"case.address"⟩ .established == .undetermined
#guard speechCase politicalFreedoms.speech ⟨"other"⟩ .established == .undetermined
CNLAW-END-TESTS -/
