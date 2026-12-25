import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Kernel.Quantitative.VotingEvidence

/-!
# 全国人大修宪提议与表决

先核修宪提议，再分别核修宪议案与普通议案的表决门槛。人数均以全体代表为基数；
个案证据须对应本案，票数门槛不推导出席门槛、程序完备或生效。
-/
namespace CnLaw.Semantics.Constitution.CongressVoting

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.VotingThreshold

formalized_article article64
  retained_from .enacted1982
  where
  | S amendment source 64 "1"
    -- AI 层级原文：句子｜宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。
    | NOUN  -- AI 层级原文：名词短语｜宪法的修改
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜宪法的
        | NOUN "宪法" =>
          use_term constitutionalSupremacy.constitutionTerm as constitution =>
            { explanation := "修改的对象为宪法。" }
        | PART "的", { explanation := "将修改的对象限定为宪法。", value := .term amendment.constitution }
      | VERB "修改" =>
        model revision : ObjectId := ⟨"cn.constitution.art64.revision"⟩ =>
          { explanation := "引用第六十二条修改宪法的职权。修宪议案类别另用于核对提议和表决记录。" }
      , { formalization := fun node => model amendmentPower := powers.amendment => node }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议
      | ADP .adjunction
        -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
        | ADP "由",
          { explanation := "引出下方并列的两条提议路径，不把常委会当作通过机关。", value := .term amendment.committee }
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
          | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
              { explanation := "实际提出修宪提议的机关。" }
          | CCONJ "或者" => model eitherRoute := FactStatus.or => { explanation := "两条提议路径择一即可。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜五分之一以上的
              | NOUN model proposalThreshold  -- AI 层级原文：名词短语｜五分之一以上
                | NUM "五分之一" =>
                  model proposalRatio : (Nat × Nat) := (1, 5) =>
                    { explanation := "以全体全国人大代表为基数。" }
                | ADV "以上" =>
                  model proposalComparator : ThresholdKind := .ge =>
                    { explanation := "包含恰好五分之一。" }
              | PART "的",
                { explanation := "比例限制提议代表这一支，不限缩常委会路径。", value := .term amendment.proposalComparator }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as deputyBody =>
                  { explanation := "全国人大本身；不等同常委会。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as proposingDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
      | VERB "提议" =>
        model propose : ObjectId := ⟨"cn.constitution.art64.proposeAmendment"⟩ =>
          { explanation := "核同一修宪事项的实际提议，不等于已经通过。" }
      , { formalization := fun node =>
          model proposalFrom :=
            (fun byCommittee signatures (threshold : optParam RatioThreshold proposalThreshold) =>
              amendment.eitherRoute byCommittee (threshold.status signatures)) =>
          model proposalAt :=
            (fun (matter : ObjectId)
                (byCommittee : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
                (byDeputies : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → Option (Nat × Nat))
                (threshold : optParam RatioThreshold proposalThreshold) =>
              proposalFrom
                (byCommittee matter amendment.committee amendment.propose amendment.revision amendment.constitution)
                (byDeputies matter amendment.deputyBody amendment.proposingDeputy amendment.propose
                  amendment.revision amendment.constitution) threshold) => node }
    | PUNCT "，"
    | CCONJ "并", { explanation := "通过另有机关和票数要求；提议成立不是通过。", value := .term amendment.propose }
    | VERB .conj  -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的三分之二以上的多数通过
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
        | ADP "由", { explanation := "引出通过机关。", value := .term amendment.congress }
        | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
            { explanation := "全国人大本身；不等同常委会。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜以全体代表的三分之二以上的多数
        | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term amendment.voteComparator }
        | NOUN  -- AI 层级原文：名词短语｜全体代表的三分之二以上的多数
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全体代表的
            | NOUN  -- AI 层级原文：名词短语｜全体代表
              | DET "全体" =>
                model allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as voteDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
            | PART "的", { explanation := "明确表决门槛的分母。", value := .term amendment.allDeputies }
          | NOUN  -- AI 层级原文：名词短语｜三分之二以上的多数
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜三分之二以上的
              | NOUN model voteThreshold  -- AI 层级原文：名词短语｜三分之二以上
                | NUM "三分之二" => model voteRatio : (Nat × Nat) := (2, 3) => { explanation := "通过修宪的赞成比例。" }
                | ADV "以上" =>
                  model voteComparator : ThresholdKind := .ge =>
                    { explanation := "恰好三分之二也达到门槛。" }
              | PART "的", { explanation := "三分之二以上限定多数。", value := .term amendment.voteComparator }
            | NOUN "多数", { explanation := "按上述比例计算。", value := .term amendment.voteComparator }
      | VERB "通过" =>
        model adopt : ObjectId := ⟨"cn.constitution.art64.adoptMotion"⟩ =>
          { explanation := "只核验本案的表决机关与赞成门槛。" }
      , { formalization := fun node =>
          model meetsVote :=
            (fun yes total => voteThreshold.status (some (yes, total)) == .established) =>
          model voteAt :=
            (fun (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef)
                (tally : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat))
                (threshold : optParam RatioThreshold voteThreshold) =>
              if actor != amendment.congress then FactStatus.negated
              else threshold.status (tally matter actor amendment.adopt amendment.revision amendment.voteDeputy amendment.allDeputies)) => node }
    | PUNCT "。"
  | S ordinaryMotion source 64 "2"  -- AI 层级原文：句子｜法律和其他议案由全国人民代表大会以全体代表的过半数通过。
    | NOUN  -- AI 层级原文：名词短语｜法律和其他议案
      | NOUN "法律" =>
        use_term constitutionalSupremacy.nationalLawTerm as nationalLaw =>
          { explanation := "本款所说由全国人大表决的法律，不把行政法规并入此项。" }
      | CCONJ "和", { explanation := "两类事项各适用同一表决规则。", value := .term ordinaryMotion.adopt }
      | NOUN .conj  -- AI 层级原文：名词短语｜其他议案
        | DET "其他",
          { explanation := "指本句法律之外的其他议案，不据此推定任何事项都是议案。", value := .term ordinaryMotion.otherBill }
        | NOUN "议案" =>
          model otherBill : ObjectId := ⟨"cn.constitution.art64.otherBill"⟩ =>
            { explanation := "议案类别由外部事实核定。" }
    | VERB  -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的过半数通过
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
        | ADP "由", { explanation := "引出通过机关。", value := .term ordinaryMotion.congress }
        | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
            { explanation := "全国人大本身；不等同常委会。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜以全体代表的过半数
        | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term ordinaryMotion.threshold }
        | NOUN  -- AI 层级原文：名词短语｜全体代表的过半数
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全体代表的
            | NOUN  -- AI 层级原文：名词短语｜全体代表
              | DET "全体" =>
                model allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as voteDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
            | PART "的", { explanation := "明确表决门槛的分母。", value := .term ordinaryMotion.allDeputies }
          | NUM "过半数" => model threshold := strictHalf => { explanation := "严格超过全体代表的一半。" }
      | VERB "通过" =>
        model adopt := amendment.adopt =>
          { explanation := "复用第一款的通过行为；本款适用不同事项与门槛。" }
      , { formalization := fun node =>
          model meetsVote :=
            (fun yes total => threshold.status (some (yes, total)) == .established) =>
          model voteAt :=
            (fun (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef) (category : ObjectId)
                (tally : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat)) =>
              if actor != ordinaryMotion.congress then FactStatus.negated
              else if category != ordinaryMotion.nationalLaw && category != ordinaryMotion.otherBill then .undetermined
              else threshold.status (tally matter actor ordinaryMotion.adopt category ordinaryMotion.voteDeputy ordinaryMotion.allDeputies)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressVoting

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Verification.Effect

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressVoting
open CnLawNational.N.Constitution.S001
open CnLaw.VotingThreshold

private def sentences64 := article64.reviewProjection.sentences
#guard sentences64.length == 12
#guard (sentences64.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences64.map (·.source.quotation)).eraseDups == (i_136.rules ++ i_137.rules).map (·.quote)
#guard sentences64.all fun row =>
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.provision.paragraph == "1" then
    q.contains ["全国人民代表大会常务委员会","或者","五分之一以上的全国人民代表大会代表"] &&
    q.contains ["三分之二","以上"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的三分之二以上的多数","通过"] &&
    q.any fun level => level.contains "并" && level.contains "由全国人民代表大会以全体代表的三分之二以上的多数通过"
  else
    q.contains ["法律","和","其他议案"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的过半数","通过"]

private def motion64 : ObjectId := ⟨"matter-a"⟩
private def another64 : ObjectId := ⟨"matter-b"⟩
private def legislature64 : CnLaw.Objects.ObjectRef := .object ⟨"cn-npc"⟩
private def standing64 : CnLaw.Objects.ObjectRef := .object ⟨"cn-npcsc"⟩
private def committeeProof64 (key : ObjectId) (known : FactStatus)
    (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef) (action target constitution : ObjectId) :=
  if matter == key && actor == standing64 && action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then known else .undetermined
private def signatures64 (key : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (role action target constitution : ObjectId) :=
  if matter == key && body == legislature64 && role == ⟨"cn.constitution.art59.deputy"⟩ &&
    action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then record else none
private def tallies64 (key category : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (action actualCategory role : ObjectId) (denominator : ScopeQuantifier) :=
  if matter == key && body == legislature64 && action == ⟨"cn.constitution.art64.adoptMotion"⟩ &&
      actualCategory == category && role == ⟨"cn.constitution.art59.deputy"⟩ && decide (denominator = .universal)
  then record else none

#guard [none, some (0, 0), some (11, 10)].all fun record =>
  amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 record) ==
    .undetermined &&
  amendment.proposalAt motion64 (committeeProof64 motion64 .established) (signatures64 motion64 record) ==
    .established

#guard amendment.proposalAt motion64 (committeeProof64 motion64 .established) (signatures64 motion64 none) ==
  .established
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (2,10))) ==
  .established
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (1,10))) ==
  .negated
#guard amendment.proposalAt motion64 (committeeProof64 another64 .established) (signatures64 motion64 (some (1,10))) ==
  .undetermined
#guard amendment.proposalAt motion64 (committeeProof64 motion64 .negated) (signatures64 another64 (some (2,10))) ==
  .undetermined
#guard [(some (7,12),FactStatus.negated),(some (8,12),.established),(some (12,12),.established),
    (none,.undetermined),(some (0,0),.undetermined),(some (13,12),.undetermined)].all fun (record, expected) =>
  amendment.voteAt motion64 legislature64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ record) ==
    expected
#guard amendment.voteAt motion64 standing64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (12,12))) ==
  .negated
#guard amendment.voteAt motion64 legislature64 (tallies64 another64 ⟨"cn.constitution.art64.revision"⟩ (some (8,12))) ==
  .undetermined
#guard [ObjectId.mk "cn.constitution.art5.nationalLaw",⟨"cn.constitution.art64.otherBill"⟩].all fun category =>
  [(some (6,12),FactStatus.negated),(some (7,12),.established),(none,.undetermined),
    (some (13,12),.undetermined)].all fun (record, expected) =>
  ordinaryMotion.voteAt motion64 legislature64 category (tallies64 motion64 category record) == expected
#guard ordinaryMotion.voteAt motion64 legislature64 ⟨"cn.constitution.art64.revision"⟩
  (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (7,12))) == .undetermined

-- 这里只证明人数比较。分母的法律身份、同案证据、零基数与超额票数另由上面的查询核验。
example (signed total : Nat) :
    amendment.proposalThreshold.meets signed total = decide (total ≤ 5 * signed) := by
  change decide (1 * total ≤ 5 * signed) = _
  rw [Nat.one_mul]

example (yes total : Nat) :
    amendment.voteThreshold.meets yes total = decide (2 * total ≤ 3 * yes) := rfl

example (yes total : Nat) :
    ordinaryMotion.threshold.meets yes total = decide (total < 2 * yes) := by
  change decide (1 * total < 2 * yes) = _
  rw [Nat.one_mul]


-- Identical counts can satisfy a proposal but fail adoption. A stale source
-- has no applicable rule, distinct from unknown evidence under an active rule.
private def votingRule := (amendment.retainedBinding .amended2018).get (by decide +kernel)
private def checkVotes : Terminology.QueryContext amendment.model.Shape
    (Option (Nat × Nat)) Nat (FactStatus × FactStatus) :=
  ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun rule _ tally =>
      some (amendment.proposalAt motion64 (committeeProof64 motion64 .negated)
              (signatures64 motion64 tally) rule.proposalThreshold,
            amendment.voteAt motion64 legislature64
              (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ tally) rule.voteThreshold)⟩
#guard
  let ask := fun date tally => votingRule.queryUseAt checkVotes article64.sourceWindow
    TemporalValidity.dateClock date tally
  ask 20180310 (some (2, 3)) == none &&
    ask 20180311 (some (2, 3)) == some (.established, .established) &&
    ask 20180311 (some (1, 5)) == some (.established, .negated) &&
    ask 20180311 none == some (.undetermined, .undetermined) &&
    ask 20180311 (some (4, 3)) == some (.undetermined, .undetermined) &&
    ask 20180311 (some (1, 2)) == some (.established, .negated)

-- A hypothetical strict adoption threshold affects only this occurrence.
private def strictVote : Terminology.Candidate amendment.model.Shape :=
  ⟨votingRule.inherited.term, `strictVote, fun _ =>
    { votingRule.model.expected with voteThreshold := { amendment.voteThreshold with kind := .gt } }⟩
private def strictProposal : Terminology.Candidate amendment.model.Shape :=
  ⟨votingRule.inherited.term, `strictProposal, fun _ =>
    { votingRule.model.expected with proposalThreshold := { amendment.proposalThreshold with kind := .gt } }⟩
private theorem distinguishTallies (x y : FactStatus × FactStatus) (hne : x ≠ y)
    (a b : Option (FactStatus × FactStatus)) (ha : a = some x) (hb : b = some y) :
    Terminology.knownDifference a b := by
  rw [ha, hb]
  exact hne
#guard
  let ask := fun date tally choice => votingRule.queryUseAt checkVotes article64.sourceWindow
    TemporalValidity.dateClock date tally choice
  let strict := fun day tally => ask day tally (some ⟨strictVote, by
    refine ⟨20180311, some (2, 3), rfl, by decide +kernel, by decide +kernel, ?_⟩
    exact distinguishTallies (.established, .established) (.established, .negated)
      (by decide) _ _ (by decide +kernel) (by decide +kernel)⟩)
  let strictAtProposal := fun tally => ask 20180311 tally (some ⟨strictProposal, by
    refine ⟨20180311, some (1, 5), rfl, by decide +kernel, by decide +kernel, ?_⟩
    exact distinguishTallies (.established, .negated) (.negated, .negated)
      (by decide) _ _ (by decide +kernel) (by decide +kernel)⟩)
  strictAtProposal (some (1, 5)) == some (.negated, .negated) &&
    strictAtProposal (some (2, 3)) == some (.established, .established) &&
    strict 20180311 (some (2, 3)) == some (.established, .negated) &&
    strict 20180311 (some (1, 5)) == some (.established, .negated) &&
    strict 20180311 (some (3, 4)) == some (.established, .established) &&
    strict 20180310 (some (2, 3)) == none &&
    strict 20180311 none == some (.undetermined, .undetermined) &&
    ask 20180311 (some (2, 3)) none == some (.established, .established)

open CnLaw.Semantics.Constitution.StateInstitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.EffectVerification

-- Only the first item supplies this action on this object. Duplicating the
-- grant, adding a condition or selecting oversight must not pass this check.
#guard amendment.amendmentPower.id == ⟨"cn.action.amendConstitution"⟩
#guard (powers.modelAt .amended2018).any fun law =>
  let a := law.expected
  let find := fun items => { a with items }.simpleGrant? .power amendment.amendmentPower amendment.constitution
  match a.items with
  | (address, .governed [clause]) :: _ =>
    find a.items == some "（一）" && (find (a.items ++ a.items)).isNone &&
    (find [(address, .governed [{ clause with conditions := [clause.target] }])]).isNone &&
    (find [(address, .governed [{ clause with actions := [.inl powers.oversight] }])]).isNone &&
    (a.simpleGrant? .power amendment.amendmentPower motion64).isNone &&
    (a.simpleGrant? .right amendment.amendmentPower amendment.constitution).isNone
  | _ => false

private def mandate64 (edition : Edition) (day : Nat) :=
  (popularSovereignty.retainedBinding edition).bind fun root =>
  (powers.retainedBinding edition).bind fun grant =>
  let origin := Authorization.Origin.mk popularSovereignty.state popularSovereignty.holder root.model.reading.source
  grant.directPowerAt origin article62.sourceWindow TemporalValidity.dateClock day
    amendment.amendmentPower amendment.constitution
    (fun _ (matter : ObjectId) => FactStatus.ofBool (matter == motion64))

#guard [(Edition.enacted1982,19821204),(.amended1988,19880412),(.amended1993,19930329),
    (.amended1999,19990315),(.amended2004,20040314),(.amended2018,20180311)].all fun (edition, day) =>
  (mandate64 edition day).any fun (address, chain) =>
    address == "（一）" && chain.power.expected.1 == ⟨"cn-npc"⟩ &&
    (mandate64 edition (day - 1)).isNone

private def applicable64 (source : LawSource.SourceText) (day : Nat) :=
  FactStatus.ofBool (article2.sourceInForceAt TemporalValidity.dateClock day source ||
    article62.sourceInForceAt TemporalValidity.dateClock day source)
private abbrev Act64 := Occurrence Nat Unit ObjectId Nat ObjectId
private def act64 (key day : Nat) (body action : ObjectId) : Act64 :=
  ⟨key, fun _ => some body, action, (· = day)⟩

private def checkAdoption64 (event : Act64) (day : Nat) (matter : ObjectId)
    (count : Option (Nat × Nat)) (proof : FactStatus) := do
  let (_, chain) ← mandate64 .amended2018 day
  votingRule.queryUseAt
    ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true, fun rule instant request =>
      match event.participants () with
      | none => some FactStatus.undetermined
      | some actor =>
        some (authorized chain popularSovereignty.state applicable64 () amendment.adopt
        (fun e _ _ => if e.id == 2 then proof else .undetermined) event instant request |>.and
          (amendment.voteAt request (.object actor)
            (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ count) rule.voteThreshold))⟩
    article64.sourceWindow TemporalValidity.dateClock day matter

#guard
  let vote := act64 2 20180312 ⟨"cn-npc"⟩ amendment.adopt
  let assess := fun event => checkAdoption64 event 20180312 motion64
  let enough := some (8,12)
  assess vote enough .established == some .established &&
    assess vote (some (7,12)) .established == some .negated &&
    assess vote none .established == some .undetermined &&
    assess vote enough .undetermined == some .undetermined &&
    assess { vote with id := 3 } enough .established == some .undetermined &&
    assess { vote with participants := fun _ => some ⟨"cn-npcsc"⟩ } enough .established == some .negated &&
    assess { vote with action := amendment.propose } enough .established == some .negated &&
    checkAdoption64 vote 20180312 another64 enough .established == some .negated &&
    (checkAdoption64 vote 20180310 motion64 enough .established).isNone

private def propose64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  if event.action != amendment.propose || event.participants () != some ⟨"cn-npcsc"⟩ then FactStatus.negated
  else (votingRule.queryUseAt
    ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true, fun rule _ request =>
      some (amendment.proposalAt request (committeeProof64 motion64 .established) (signatures64 motion64 none) rule.proposalThreshold)⟩
    article64.sourceWindow TemporalValidity.dateClock day matter).getD .undetermined

private def adopt64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  (checkAdoption64 event day matter (some (8,12)) .established).getD .undetermined

private def first64 := act64 1 20180311 ⟨"cn-npcsc"⟩ amendment.propose
private def second64 := act64 2 20180312 ⟨"cn-npc"⟩ amendment.adopt
#guard propose64 first64 20180311 motion64 == .established &&
  propose64 first64 20180310 motion64 == .undetermined &&
  propose64 first64 20180311 another64 == .undetermined &&
  adopt64 second64 20180312 motion64 == .established

-- The evidence above checks the step results. These structural implications
-- hold independently of their computation and of any later commencement rule.
example : ¬ Performed [propose64, adopt64] motion64 [second64, first64] := by
  intro h
  have bad := (List.pairwise_cons.mp h.1.2.2).1 first64 (by simp) 20180312 20180311 rfl rfl
  exact (by decide : ¬ (20180312 : Nat) < 20180311) bad

example : ¬ Performed [propose64, adopt64] motion64 [second64] :=
  fun h => (by decide : (2 : Nat) ≠ 1) h.2.2.1

example : ¬ EffectiveAt [propose64, adopt64] (fun _ _ => .undetermined) motion64
    [first64, second64] 20180313 :=
  fun h => (by decide : FactStatus.undetermined ≠ .established) h.2.2

example (propose64 adopt64 : Act64 → Nat → ObjectId → FactStatus)
    (proposal : propose64 first64 20180311 motion64 = .established)
    (approval : adopt64 second64 20180312 motion64 = .established) :
    Performed [propose64, adopt64] motion64 [first64, second64] := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · simp [Occurrence.inSequence, Occurrence.strictlyBefore, first64, second64, act64]
  · intro pair member t occurs
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; exact proposal
    · change t = 20180312 at occurs
      subst t; exact approval

-- Same completed procedure and query instant, different publication evidence.
-- These are schematic events, not a chronology of any historical vote.
private def commencement64 (publication : Option ObjectId) (matter : ObjectId) (_ : Nat) :=
  match publication with
  | none => FactStatus.undetermined
  | some cited => FactStatus.ofBool (cited == matter)

example (done : Performed [propose64, adopt64] motion64 [first64, second64]) :
    EffectiveAt [propose64, adopt64] (commencement64 (some motion64)) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 none) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 (some another64)) motion64 [first64, second64] 20180313 := by
  refine ⟨⟨done, ?_, rfl⟩, fun h => ?_, fun h => ?_⟩
  · intro event member t occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; decide
    · change t = 20180312 at occurs
      subst t; decide
  · exact (by decide : FactStatus.undetermined ≠ .established) h.2.2
  · exact (by decide : FactStatus.negated ≠ .established) h.2.2

-- A date alone cannot establish strict order between two same-day acts.
example (a b : Act64) (day : Nat) (ha : a.occursAt day) (hb : b.occursAt day) :
    ¬ Occurrence.strictlyBefore a b :=
  fun earlier => Nat.lt_irrefl day (earlier day day ha hb)

CNLAW-END-TESTS -/
