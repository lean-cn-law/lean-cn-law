import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：科学文化自由与对创造性工作的鼓励和帮助

前句的活动自由不以证明工作有益于人民为前提。后句的「有益于人民」
限定创造性工作，不是对公民本人的附加分类。「鼓励」与「帮助」均
须输出；相关领域及有益性、创造性必须对应同一公民的同一工作。
-/
namespace CnLaw.Semantics.Constitution.CreativeFreedom

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.ScienceAndTechnology
open CnLaw.Semantics.Constitution.CultureAndHeritage




open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article47
  retained_from .enacted1982
  where
  | S culturalFreedoms source 47 "1" model freedomRule
    -- AI 层级原文：句子｜中华人民共和国公民有进行科学研究、文学艺术创作和其他文化活动的自由。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "按我国公民身份核对。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。" }
    | VERB  -- AI 层级原文：动词短语｜有进行科学研究、文学艺术创作和其他文化活动的自由
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "公民具备本句自由；不另要求取得鼓励帮助。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜进行科学研究、文学艺术创作和其他文化活动的自由
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜进行科学研究、文学艺术创作和其他文化活动的
          | VERB "进行" =>
              model undertake : ObjectId := ⟨"cn.constitution.art47.undertake"⟩ =>
                { explanation := "涵盖分别列出的活动，不等同于活动已经发生。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜科学研究、文学艺术创作和其他文化活动
            | NOUN  -- AI 层级原文：名词短语｜科学研究
              | NOUN "科学" .nmod => model science := scienceAndTechnology.science =>
                { explanation := "沿用第二十条的科学领域。" }
              | NOUN "研究" =>
                  model research := scienceAndTechnology.research =>
                    { explanation := "研究不同于其结果；这里保护进行研究的自由。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜文学艺术创作
              | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜文学艺术
                | NOUN "文学" => model literature := developCulture.literature => { explanation := "与艺术共用创作中心语。" }
                | NOUN "艺术" .conj => model art := developCulture.art => { explanation := "与文学并列。" }
              | NOUN "创作" =>
                  model creation : ObjectId := ⟨"cn.constitution.art47.creation"⟩ =>
                    { explanation := "文学艺术创作是单列的自由。" }
            | CCONJ "和", { explanation := "三类活动并列。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他文化活动
              | DET "其他" .det, { explanation := "限定开放项。", value := .term culturalFreedoms.otherCulturalActivity }
              | NOUN  -- AI 层级原文：名词短语｜文化活动
                | NOUN "文化" .nmod => model culture := developCulture.culturalDomain =>
                  { explanation := "限定剩余活动是文化活动。" }
                | NOUN "活动" =>
                    model otherCulturalActivity : ObjectId := ⟨"cn.constitution.art47.otherCulturalActivity"⟩ =>
                      { explanation := "需要有关活动属于文化活动的证据；不因开放列举无限扩张。" }
          | PART "的", { explanation := "三类活动均属自由范围。", value := .term culturalFreedoms.freedom }
        | NOUN "自由" =>
            model freedom : NKind := .right =>
              { explanation := "确认三类活动自由，不附后句的有益性要求。" }
    | PUNCT "。"
  | S encourageCreativeWork source 47 "1" model supportRule
    -- AI 层级原文：句子｜国家对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作，给以鼓励和帮助。
    | NOUN .nsubj condition state
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | ADP .adjunction .obl
      -- AI 层级原文：介词短语·修饰｜对于从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作
      | ADP "对于", { explanation := "指向符合两项修饰的工作。", value := .term encourageCreativeWork.work }
      | NOUN .obl  -- AI 层级原文：名词短语｜从事教育、科学、技术、文学、艺术和其他文化事业的公民的有益于人民的创造性工作
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的公民的
          | NOUN  -- AI 层级原文：名词短语｜从事教育、科学、技术、文学、艺术和其他文化事业的公民
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜从事教育、科学、技术、文学、艺术和其他文化事业的
              | VERB "从事" =>
                  model engaged : ObjectId := ⟨"cn.constitution.art47.engaged"⟩ =>
                    { explanation := "须是该公民从事所列或有据的其他文化事业。" }
              | NOUN .obj .any as fields  -- AI 层级原文：名词短语｜教育、科学、技术、文学、艺术和其他文化事业
                | NOUN "教育" =>
                    model education := developEducation.educationDomain =>
                      { explanation := "教育作为从事领域，非验证教育资格。" }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model science := scienceAndTechnology.science =>
                      { explanation := "科学作为从事领域。" }
                | PUNCT "、"
                | NOUN "技术" .conj =>
                    model technology := scienceAndTechnology.technicalCharacter =>
                      { explanation := "技术作为从事领域。" }
                | PUNCT "、"
                | NOUN "文学" .conj =>
                    model literature := developCulture.literature =>
                      { explanation := "文学作为从事领域。" }
                | PUNCT "、"
                | NOUN "艺术" .conj => model art := developCulture.art => { explanation := "艺术作为从事领域。" }
                | CCONJ "和", { explanation := "从事领域并列。", value := .term encourageCreativeWork.fields }
                | NOUN .conj  -- AI 层级原文：名词短语｜其他文化事业
                  | DET "其他" .det,
                    { explanation := "限定开放事业范围。", value := .term encourageCreativeWork.otherUndertaking }
                  | NOUN use_term publicManagement.culturalAffairs  -- AI 层级原文：名词短语｜文化事业
                    | NOUN "文化" .nmod,
                      { explanation := "限定剩余事业范围是文化。", value := .term developCulture.culturalDomain }
                    | NOUN "事业" =>
                        model otherUndertaking : ObjectId := ⟨"cn.constitution.art47.otherUndertaking"⟩ =>
                          { explanation := "其他文化事业须另有适用证据，不限于前列五项。" }
              | PART "的", { explanation := "从事所列事业的公民。", value := .term encourageCreativeWork.holder }
            | NOUN condition holder
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model holder := protectListedOwnership.citizen =>
                      { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。" }
          | PART "的", { explanation := "工作归属于该公民。", value := .term encourageCreativeWork.work }
        | NOUN  -- AI 层级原文：名词短语｜有益于人民的创造性工作
          | VERB .adjunction .acl condition benefit  -- AI 层级原文：动词短语·修饰｜有益于人民的
            | VERB "有益" =>
                model benefit : ObjectId := ⟨"cn.constitution.art47.benefit"⟩ =>
                  { explanation := "所问的创造性工作有益于人民，不是公民本人的身份。" }
            | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜于人民
              | ADP "于", { explanation := "有益关系的受益方。", value := .term encourageCreativeWork.people }
              | NOUN "人民" .obl =>
                  use_term popularSovereignty.peopleTerm as people =>
                    { explanation := "有益关系的受益方。" }
            | PART "的", { explanation := "有益于人民限定工作。", value := .term encourageCreativeWork.work }
          | NOUN  -- AI 层级原文：名词短语｜创造性工作
            | ADJ .amod condition creative
              | ADJ "创造性" =>
                  model creative : ObjectId := ⟨"cn.constitution.art47.creative"⟩ =>
                    { explanation := "须核同一工作的创造性。" }
            | NOUN "工作" =>
                model work : ObjectId := ⟨"cn.constitution.art47.work"⟩ =>
                  { explanation := "鼓励和帮助的对象是同一工作。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜给以鼓励和帮助
      | VERB "给以" => model support : NKind := .duty => { explanation := "两项国家措施共享对象与条件。" }
      | NOUN .obj as measures  -- AI 层级原文：名词短语｜鼓励和帮助
        | NOUN "鼓励" =>
            model encouragement : ObjectId := ⟨"cn.constitution.art47.encouragement"⟩ =>
              { explanation := "给予鼓励，不自动认定某一奖项。" }
        | CCONJ "和", { explanation := "鼓励和帮助分项核对。", value := .term encourageCreativeWork.measures }
        | NOUN "帮助" .conj =>
            model assistance : ObjectId := ⟨"cn.constitution.art47.assistance"⟩ =>
              { explanation := "给予帮助，不推定某一金额或拨付。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CreativeFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«047-CreativeFreedom»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CreativeFreedom
private def sentences := article47.reviewProjection.get.sentences
private def national := CnLawNational.N.Constitution.S001.i_110.rules
private def freedom := culturalFreedoms.freedomRule
private def libertyKinds := freedom.effect.positions.map (·.modality.value)
private def libertyMembers := freedom.effect.positions.flatMap (fun position =>
  position.contents.flatMap (fun frame => (frame.membersAt? .obj).getD []))
private def support := encourageCreativeWork.supportRule
private def supportKinds := support.effect.positions.map (·.modality.value)
private def supportMembers := support.effect.positions.flatMap (fun position =>
  position.contents.flatMap (fun frame => (frame.membersAt? .obj).getD []))

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == libertyKinds ++ supportKinds
#guard libertyMembers.eraseDups.length == 3
#guard supportMembers.eraseDups.length == 2
#guard supportMembers == [encourageCreativeWork.encouragement, encourageCreativeWork.assistance]

private def one (x : ObjectId) (s : FactStatus := .established) (y : ObjectId) : FactStatus :=
  if x == y then s else .negated
private def state (id : ObjectId) : FactStatus :=
  if id == encourageCreativeWork.state then .established else .negated
private def citizenAndCreative (kind : ObjectId) : FactStatus :=
  if kind == encourageCreativeWork.holder || kind == encourageCreativeWork.creative then .established else .negated
private def supportsBenefit (status : FactStatus) (r beneficiary : ObjectId) : FactStatus :=
  if r == encourageCreativeWork.benefit && beneficiary == encourageCreativeWork.people then status else .negated

-- Actual holder identity and actual member observation are different.
private def libertyQuery (person event : ObjectId) (scope : FactStatus)
    (identity : ObjectId → ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  culturalFreedoms.freedomRule.query.evaluate (NormativeMemberCase.mk scope
    (⟨person, fun _ _ => .undetermined, fun p kind country => identity p country kind⟩ : QualifiedNominalEvidence)
    (.dependency .obj) (fun _ frame member => (frame.predicate.bind fun act =>
      member.value.map (observe event person act)).getD .undetermined))
private def libertyStatus (status : FactStatus) :=
  libertyQuery ⟨"person"⟩ ⟨"event"⟩ .established
    (fun _ country kind => if country == culturalFreedoms.country &&
      kind == culturalFreedoms.citizen then status else .undetermined)
    (fun _ _ _ _ => .undetermined)
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (libertyStatus status).toOption.any (fun (actual, _) => actual == status)

private structure CreativeWorkKey where
  citizen : ObjectId
  work : ObjectId
  deriving DecidableEq

private def key : CreativeWorkKey := ⟨⟨"citizen"⟩, ⟨"work"⟩⟩

-- Case observations, not author-side condition logic. Each provider is
-- indexed by the same case and receives the actual source-bound operand.
private def supportQuery (who : CreativeWorkKey) (scope : FactStatus)
    (actor : ObjectId → FactStatus)
    (status : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (area : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (benefit : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (performed : CreativeWorkKey → ObjectId → ObjectId → FactStatus) :
    Except ConditionError (FactStatus × List (NKind × List (List NormativeMemberReport))) :=
  encourageCreativeWork.supportRule.query.evaluate (NormativeMemberCase.mk scope
    (⟨fun condition =>
      match condition.role, condition.content with
      | .nsubj, _ => actor condition.binding.value
      | .nmod, _ | .amod, _ =>
        if condition.governed.any (·.value == encourageCreativeWork.work) then
          status who encourageCreativeWork.work condition.binding.value
        else .undetermined
      | .obj, .predicate frame =>
        if condition.governed.any (·.value == encourageCreativeWork.holder) then
          frame.predicate.map (fun act => area who act condition.binding.value) |>.getD .undetermined
        else .undetermined
      | .acl, .predicate frame =>
        if condition.governed.any (·.value == encourageCreativeWork.work) then
          (frame.predicate.bind fun act => frame.singleComplement?.map (benefit who act)).getD .undetermined
        else .undetermined
      | _, _ => .undetermined⟩ : SourceConditionEvidence)
    (.dependency .obj) (fun _ frame member =>
      (frame.subjectBinding?.bind (·.value)).bind (fun g => member.value.map (performed who g))
        |>.getD .undetermined))

private def supportStatus (target : CreativeWorkKey)
    (identity : CreativeWorkKey → ObjectId → FactStatus)
    (activity : CreativeWorkKey → ObjectId → FactStatus)
    (useful : CreativeWorkKey → ObjectId → ObjectId → FactStatus) :=
  (supportQuery target .established state
    (fun who work kind => if work == encourageCreativeWork.work then identity who kind else .undetermined)
    (fun who act kind => if act == encourageCreativeWork.engaged then activity who kind else .undetermined)
    useful (fun _ _ _ => .undetermined)).toOption.map Prod.fst

#guard [encourageCreativeWork.education, encourageCreativeWork.science, encourageCreativeWork.technology,
    encourageCreativeWork.literature, encourageCreativeWork.art, encourageCreativeWork.otherUndertaking].all (fun field =>
  supportStatus key (fun _ => citizenAndCreative) (fun _ => one field) (fun _ => supportsBenefit .established)
    == some .established)
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one encourageCreativeWork.otherUndertaking .undetermined)
  (fun _ => supportsBenefit .established) == some .undetermined
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one encourageCreativeWork.education)
  (fun _ => supportsBenefit .undetermined) == some .undetermined
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one encourageCreativeWork.education)
  (fun _ => supportsBenefit .negated) == some .negated
#guard supportStatus key (fun _ => one encourageCreativeWork.holder) (fun _ => one encourageCreativeWork.education)
  (fun _ => supportsBenefit .established) == some .negated

private def query (target : CreativeWorkKey) :=
  supportStatus target (fun _ => citizenAndCreative)
    (fun _ => one encourageCreativeWork.education)
    (fun k => supportsBenefit (if k == key then .established else .undetermined))
#guard query key == some .established
#guard query { key with work := ⟨"other-work"⟩ } == some .undetermined
#guard query { key with citizen := ⟨"other-citizen"⟩ } == some .undetermined

private def otherWork : CreativeWorkKey := {key with work := ⟨"unrelated-work"⟩}
private def splitSupport (statusWork areaWork benefitWork : CreativeWorkKey) :=
  supportStatus key
    (fun observed => if observed == statusWork then citizenAndCreative else fun _ => .undetermined)
    (fun observed => if observed == areaWork then one encourageCreativeWork.education
      else fun _ => .undetermined)
    (fun observed => supportsBenefit (if observed == benefitWork then .established else .undetermined))

#guard splitSupport key key key == some .established
#guard splitSupport otherWork key key == some .undetermined
#guard splitSupport key otherWork key == some .undetermined
#guard splitSupport key key otherWork == some .undetermined

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家对于")).all fun row =>
  row.tree.constituentSpans.any fun host =>
    spanText row host.span == "有益于人民的创造性工作" &&
    row.tree.constituentSpans.any (fun modifier =>
      spanText row modifier.span == "有益于人民的" && modifier.parent == some host.id)
#print axioms encourageCreativeWork.supportRule
#guard encourageCreativeWork.termEntries.get.any (fun row => row.spelling == "文化事业" && !row.declaresTerm)

open CnLaw.Semantics.Constitution
open ScienceAndTechnology CultureAndHeritage
#guard sentences.all fun row =>
  let p := row.source.provision
  let same := sentences.filter fun r => r.source.provision.edition == p.edition
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  p.paragraph == "1" && same.length == 2 &&
    if row.source.quotation.startsWith "国家对于" then
      parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的公民的", "有益于人民的创造性工作"] &&
      parts.contains ["有益于人民的", "创造性工作"] && parts.contains ["有益", "于人民", "的"] &&
      parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的", "公民"] &&
      parts.contains ["鼓励", "和", "帮助"]
    else parts.contains ["科学研究", "、", "文学艺术创作", "和", "其他文化活动"] &&
      parts.contains ["文学艺术", "创作"] && parts.contains ["其他", "文化活动"]
#guard encourageCreativeWork.fields == [Education.developEducation.educationDomain,
  scienceAndTechnology.science, scienceAndTechnology.technicalCharacter, developCulture.literature,
  developCulture.art, encourageCreativeWork.otherUndertaking]
#guard libertyMembers == [scienceAndTechnology.research, culturalFreedoms.creation,
  culturalFreedoms.otherCulturalActivity]
-- The modifiers are actual per-member qualifications, not merely an
-- untyped list of heads. The other category remains culturally scoped.
#guard freedom.effect.positions.any (fun position => position.contents.any (fun content =>
  (content.argumentAt? .obj).any (fun arg =>
    arg.nominalFrames.map (fun member => (member.head, member.qualifiers)) ==
      [(culturalFreedoms.research, [culturalFreedoms.science]),
       (culturalFreedoms.creation, [culturalFreedoms.literature, culturalFreedoms.art]),
       (culturalFreedoms.otherCulturalActivity, [culturalFreedoms.culture])])))

#guard (libertyQuery key.citizen key.work .established
  (fun person country kind => if person == key.citizen && country == GeneralPrinciple.stateNature.subject
    then one culturalFreedoms.citizen .established kind else .undetermined)
  (fun event person verb activity => if event == key.work && person == key.citizen &&
    verb == culturalFreedoms.undertake && activity == scienceAndTechnology.research then .established else .undetermined)).toOption.any
  (fun (scope, positions) => scope == .established && positions.map (fun (kind, contents) =>
    (kind, contents.map (List.map (fun report => (report.member.value, report.status))))) ==
      [(.right, [[(some scienceAndTechnology.research,.established),
        (some culturalFreedoms.creation,.undetermined),
        (some culturalFreedoms.otherCulturalActivity,.undetermined)]])])
-- A completely unrelated action or candidate is not made actual by the
-- open wording. Its occurrence evidence cannot fill the enumerated roles.
#guard (libertyQuery key.citizen key.work .established
  (fun person country kind => if person == key.citizen && country == culturalFreedoms.country
    then one culturalFreedoms.citizen .established kind else .undetermined)
  (fun _ _ _ activity => if activity == ⟨"unrelated.activity"⟩ then .established else .undetermined)).toOption.any
  (fun (scope, positions) => scope == .established &&
    positions.all (fun (_, contents) => contents.all (fun reports => reports.all (·.status == FactStatus.undetermined))))

private def otherCitizen : CreativeWorkKey := {key with citizen := ⟨"other"⟩}
private def outcomes47 (who fieldWork usefulWork : CreativeWorkKey) (encouraged helped : FactStatus) :=
  (supportQuery who .established state
    (fun personProject kind => if personProject == key && kind == encourageCreativeWork.work
      then citizenAndCreative else fun _ => .undetermined)
    (fun personProject action => if personProject == fieldWork &&
      action == encourageCreativeWork.engaged then one developCulture.art else fun _ => .undetermined)
    (fun personProject => supportsBenefit (if personProject == usefulWork then .established else .undetermined))
    (fun personProject g action =>
      if personProject != key || state g != .established then .undetermined
      else if action == encourageCreativeWork.encouragement then encouraged
      else if action == encourageCreativeWork.assistance then helped else .undetermined)).toOption.map
    (fun result => result.2.flatMap (fun (position : NKind × List (List NormativeMemberReport)) =>
      position.2.flatMap (List.filterMap (fun (report : NormativeMemberReport) =>
        report.member.value.map (fun measure => (measure, result.1, report.status))))))

private def facts47 : List FactStatus := [.established,.negated,.undetermined]
open encourageCreativeWork (encouragement assistance)
#guard facts47.all fun a => facts47.all fun b =>
  outcomes47 key key key a b == some [(encouragement,.established,a), (assistance,.established,b)]
#guard [otherWork, otherCitizen].all fun other =>
  let missing := some [(encouragement, FactStatus.undetermined, FactStatus.undetermined),
    (assistance, FactStatus.undetermined, FactStatus.undetermined)]
  outcomes47 key other key .undetermined .undetermined == missing &&
    outcomes47 key key other .undetermined .undetermined == missing &&
    outcomes47 other other other .established .established == missing
-- Preserve the actual ownership of each qualifier even when the
-- wording and case evidence stay identical.
#guard
  let query := encourageCreativeWork.supportRule.query
  let facts := NormativeMemberCase.mk .established
    (⟨fun _ => .established⟩ : SourceConditionEvidence) (.dependency .obj)
    (fun _ _ _ => .established)
  [``encourageCreativeWork.engaged, ``encourageCreativeWork.benefit].all fun field =>
    let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
      let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
      if label.cat.dependency == some .acl && children.any (fun child => child.value.cat.fields.contains field)
      then node.withDependency .advmod else node
    changed.components.map (·.text) == query.tree.components.map (·.text) &&
      (query.evaluate facts).toOption.any (fun (scope, _) => scope == .established) &&
      (({ query with originCertificate := none, tree := changed }).evaluate facts).toOption.isNone

CNLAW-END-TESTS -/
