import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：妇女平等、同工同酬及干部培养选拔

第一款的平等覆盖所列生活领域，其他方面须有适用依据。第二款分别
规定保护、同工同酬和干部培养选拔；同工是工酬比较的条件，不是其他
平等权利或措施的条件。个案不从相同岗位名称自动判断同工或同酬。
-/
namespace CnLaw.Semantics.Constitution.EqualRights

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.LaborAndEmployment








open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article48
  retained_from .enacted1982
  where
  | S equalLifeRights source 48 "1" model equalityRule
    -- AI 层级原文：句子｜中华人民共和国妇女在政治的、经济的、文化的、社会的和家庭的生活等各方面享有同男子平等的权利。
    | NOUN .nsubj condition women  -- AI 层级原文：名词短语｜中华人民共和国妇女
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "第一款所述范围，不把就业作为一般资格条件。" }
      | NOUN "妇女" export_term womenTerm =>
          model women : ObjectId := ⟨"cn.constitution.art48.women"⟩ =>
            { explanation := "本款平等权主体，不能用干部或在职工人范围替代。" }
    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在政治的、经济的、文化的、社会的和家庭的生活等各方面
      | ADP "在", { explanation := "引出适用方面。", value := .term equalLifeRights.dimensions }
      | NOUN .obl as aspectRange  -- AI 层级原文：名词短语｜政治的、经济的、文化的、社会的和家庭的生活等各方面
        | NOUN .nmod  -- AI 层级原文：名词短语｜政治的、经济的、文化的、社会的和家庭的生活
          | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜政治的、经济的、文化的、社会的和家庭的
            | NOUN  -- AI 层级原文：名词短语·修饰｜政治的
              | NOUN "政治" =>
                  model political : ObjectId := ⟨"cn.constitution.art48.political"⟩ =>
                    { explanation := "政治生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "政治修饰生活。", value := .term equalLifeRights.political }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜经济的
              | NOUN "经济" =>
                  model economic : ObjectId := ⟨"cn.constitution.art48.economic"⟩ =>
                    { explanation := "经济生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "经济修饰生活。", value := .term equalLifeRights.economic }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜文化的
              | NOUN "文化" =>
                  model cultural : ObjectId := ⟨"cn.constitution.art48.cultural"⟩ =>
                    { explanation := "文化生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "文化修饰生活。", value := .term equalLifeRights.cultural }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜社会的
              | NOUN "社会" =>
                  model social : ObjectId := ⟨"cn.constitution.art48.social"⟩ =>
                    { explanation := "社会生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "社会修饰生活。", value := .term equalLifeRights.social }
            | CCONJ "和", { explanation := "第五项与前四项并列。" }
            | NOUN .conj  -- AI 层级原文：名词短语·修饰｜家庭的
              | NOUN "家庭" =>
                  model family : ObjectId := ⟨"cn.constitution.art48.family"⟩ =>
                    { explanation := "家庭生活为明列领域，不排除有依据的其他方面。" }
              | PART "的", { explanation := "家庭修饰生活。", value := .term equalLifeRights.family }
          | NOUN "生活" =>
              model life : ObjectId := ⟨"cn.constitution.art48.life"⟩ =>
                { explanation := "五项定语共用生活中心语。" }
        | PART "等" .det =>
            model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
              { explanation := "未列举的方面要另核依据。" }
        | NOUN  -- AI 层级原文：名词短语｜各方面
          | DET "各" .det =>
              model allAspects : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。" }
          | NOUN "方面" =>
              model dimensions : ObjectId := ⟨"cn.constitution.art48.dimensions"⟩ =>
                { explanation := "并列领域分别受保障，不限于经济生活。" }
    | VERB  -- AI 层级原文：动词短语｜享有同男子平等的权利
      | VERB "享有" =>
          model entitlement : NKind := .right =>
            { explanation := "确认本款权利，不推定具体待遇事实已经平等。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜同男子平等的权利
        | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜同男子平等的
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同男子
            | ADP "同", { explanation := "比较对象为男子。", value := .term equalLifeRights.men }
            | NOUN "男子" .obl =>
                model men : ObjectId := ⟨"cn.constitution.art48.men"⟩ =>
                  { explanation := "平等比较对象，不以个别男子的实际待遇直接代替法律标准。" }
          | ADJ "平等" =>
              model equality : ObjectId := ⟨"cn.constitution.art48.equality"⟩ =>
                { explanation := "确定权利的比较关系。" }
          | PART "的", { explanation := "平等修饰权利。", value := .term equalLifeRights.rights }
        | NOUN "权利" =>
            model rights : ObjectId := ⟨"cn.constitution.art48.rights"⟩ =>
              { explanation := "该权利涵盖各项列举生活领域。" }
    | PUNCT "。"
  | S stateEqualityMeasures source 48 "2"
    -- AI 层级原文：句子｜国家保护妇女的权利和利益，实行男女同工同酬，培养和选拔妇女干部。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护妇女的权利和利益，实行男女同工同酬，培养和选拔妇女干部
      | VERB as protectionRule  -- AI 层级原文：动词短语｜保护妇女的权利和利益
        | VERB "保护" => model protection : NKind := .duty => { explanation := "保护权利和利益为国家的单列职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜妇女的权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜妇女的
            | NOUN "妇女" =>
                use_term equalLifeRights.womenTerm as protectedWomen =>
                  { explanation := "保护对象与第一款权利主体相同。" }
            | PART "的" .case, { explanation := "权利和利益均属妇女。" }
            , { description := "共同归属修饰分别作用于权利与利益。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model womenRights : ObjectId := ⟨"cn.constitution.art48.womenRights"⟩ =>
                  { explanation := "权利与利益并列。" }
            | CCONJ "和", { explanation := "两类保护对象。" }
            | NOUN "利益" .conj =>
                model womenInterests : ObjectId := ⟨"cn.constitution.art48.womenInterests"⟩ =>
                  { explanation := "利益不能被权利范围吞并。" }
      | PUNCT "，"
      | VERB .conj as equalPayRule  -- AI 层级原文：动词短语｜实行男女同工同酬
        | VERB "实行" =>
            model implementPay : NKind := .duty =>
              { explanation := "国家实行同工同酬。其适用与个案是否真的同酬分别判断。" }
        | S .ccomp as compensationComparison  -- AI 层级原文：从句｜男女同工同酬
          | NOUN .nsubj as comparators  -- AI 层级原文：名词短语｜男女
            | NOUN "男" => model maleComparator := equalLifeRights.men => { explanation := "本次对照的男子。" }
            | NOUN "女" .conj => model femaleComparator := equalLifeRights.women => { explanation := "本次对照的妇女。" }
          | VERB export_term equalWorkPayTerm  -- AI 层级原文：动词短语｜同工同酬
            | VERB .adjunction .advcl as workComparison condition  -- AI 层级原文：动词短语｜同工
              | ADJ "同" =>
                  model sameWork : ObjectId := ⟨"cn.constitution.art48.sameWork"⟩ =>
                    { explanation := "所比较的实际工作是否相同，不能仅据岗位名称。" }
              | NOUN "工" .obj => model work := laborRights.labor => { explanation := "工作证据与同一对照双方对应。" }
              , { description := "同工限定同酬的适用范围。" }
            | VERB  -- AI 层级原文：动词短语｜同酬
              | ADJ "同" =>
                  model samePay : ObjectId := ⟨"cn.constitution.art48.samePay"⟩ =>
                    { explanation := "同酬是应达到的结果；报酬无证不能推出相等。" }
              | NOUN "酬" .obj =>
                  model pay := employmentMeasures.remuneration =>
                    { explanation := "报酬与同一对照范围对应。" }
      | PUNCT "，"
      | VERB .conj as cadreRule model cadreDuty : NKind := .duty  -- AI 层级原文：动词短语｜培养和选拔妇女干部
        | VERB  -- AI 层级原文：动词短语｜培养和选拔
          | VERB "培养" =>
              model training : ObjectId := ⟨"cn.constitution.art48.training"⟩ =>
                { explanation := "培养与选拔分别是国家措施。" }
          | CCONJ "和", { explanation := "培养、选拔并列。" }
          | VERB "选拔" .conj =>
              model selection : ObjectId := ⟨"cn.constitution.art48.selection"⟩ =>
                { explanation := "选拔不等于任何特定人自动任职。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜妇女干部
          | NOUN "妇女" .compound =>
              use_term equalLifeRights.womenTerm as cadreWomen =>
                { explanation := "与第一款妇女概念相同；这里限定干部。" }
          | NOUN "干部" =>
              model cadres : ObjectId := ⟨"cn.constitution.art48.cadres"⟩ =>
                { explanation := "培养和选拔共享妇女干部对象。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EqualRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«048-EqualRights»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.EqualRights
private def sentences := article48.reviewProjection.get.sentences
private def national := CnLawNational.N.Constitution.S001.i_111.rules ++ CnLawNational.N.Constitution.S001.i_112.rules
private def equality := equalLifeRights.equalityRule
private def protection := stateEqualityMeasures.protectionRule
private def pay := stateEqualityMeasures.equalPayRule
private def cadre := stateEqualityMeasures.cadreRule

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == equality.effect.positions.map (·.modality.value) ++ protection.modality?.toList
#guard pay.modality? == some .duty && protection.modality? == some .duty
#guard cadre.length == 2 && cadre.all (fun frame => frame.modality?.isNone &&
  frame.scopedModalities.map (·.value) == [.duty])
#guard (cadre.flatMap (·.scopedModalities)).eraseDups.length == 1
#guard (protection.argumentAt? .obj).any (fun a =>
  a.nominalFrames.map (·.qualifiers) == [[equalLifeRights.women],[equalLifeRights.women]])
#guard cadre.all (fun f => f.qualifiedObject?.any (fun n => n.qualifiers == [equalLifeRights.women]))
#guard cadre.map (·.predicate) == [some stateEqualityMeasures.training,some stateEqualityMeasures.selection]

private def women (kind : ObjectId) : FactStatus :=
  if kind == equalLifeRights.women then .established else .negated
private def state (id : ObjectId) : FactStatus :=
  if id == stateEqualityMeasures.state then .established else .negated
private def equalityScope (domain : ObjectId) (extra : FactStatus) :=
  equalLifeRights.equalityRule.query.evaluate (ScopedNormativeCase.mk .established
    (⟨⟨"person"⟩, fun _ _ => .undetermined, fun _ kind country =>
      if kind == equalLifeRights.women && country == equalLifeRights.country then .established else .undetermined⟩ : QualifiedNominalEvidence)
    ⟨domain, fun scope candidate => if scope == equalLifeRights.dimensions && candidate == domain then extra else .undetermined⟩
    (fun _ _ _ _ => .undetermined))
#guard [equalLifeRights.political, equalLifeRights.economic, equalLifeRights.cultural,
    equalLifeRights.social, equalLifeRights.family].all (fun context =>
  equalityScope context .negated == .ok (.established,.undetermined))
#guard equalityScope ⟨"other"⟩ .undetermined == .ok (.undetermined,.undetermined)
#guard equalityScope ⟨"other"⟩ .negated == .ok (.negated,.undetermined)
#guard equalityScope ⟨"other"⟩ .established == .ok (.established,.undetermined)
#guard protection.subjectBinding?.bind (·.value) == some stateEqualityMeasures.state
#guard cadre.all (fun f => f.subjectBinding?.bind (·.value) == some stateEqualityMeasures.state)

/-- One evidentiary pair, at one assessment point; pay and work refer to this same pair. -/
private structure EqualPayKey (Time : Type) where
  atTime : Time
  woman : ObjectId
  man : ObjectId
  workComparison : ObjectId
  payComparison : ObjectId
  deriving DecidableEq

private def pair : EqualPayKey Nat := ⟨0, ⟨"woman"⟩, ⟨"man"⟩, ⟨"work-pair"⟩, ⟨"pay-pair"⟩⟩
-- Case evidence comes from the actual comparison predicates and subjects.
-- The legal interpretation here explicitly requires both compared categories;
-- the general query does not infer that from the grammatical conjunction.
private def evaluatePay48 (role : ObjectId → FactStatus)
    (job wages : SourcePredicateFrame → FactStatus) : FactStatus × FactStatus :=
  let facts : ConditionalClausalCase := ⟨.established,
    fun governor => (governor.subjectBinding?.bind (·.value)).map state |>.getD .undetermined,
    fun content => match content.subjectBindings? with
      | some subjects => if subjects.length != 2 then .undetermined else
          FactStatus.all (subjects.map fun binding => binding.value.map role |>.getD .undetermined)
      | none => .undetermined,
    fun _ conditions => match conditions with | [condition] => job condition | _ => .undetermined,
    wages⟩
  match (stateEqualityMeasures.equalPayRule.query.evaluate facts).toOption with
  | some [report] => (report.applicability, report.applicability.and report.observation.not)
  | _ => (.undetermined,.undetermined)

private def sameWorkEvidence (value : FactStatus) (frame : SourcePredicateFrame) : FactStatus :=
  if frame.predicate == some stateEqualityMeasures.sameWork && frame.membersAt? .obj == some [stateEqualityMeasures.work]
  then value else .undetermined
private def samePayEvidence (value : FactStatus) (frame : SourcePredicateFrame) : FactStatus :=
  if frame.predicate == some stateEqualityMeasures.samePay && frame.membersAt? .obj == some [stateEqualityMeasures.pay]
  then value else .undetermined
private def payAssessment (k : EqualPayKey Nat) (findWork equalPay : FactStatus) :
    FactStatus × FactStatus :=
  evaluatePay48 (fun category => if category == equalLifeRights.women || category == equalLifeRights.men
      then .established else .negated) (sameWorkEvidence findWork)
    (samePayEvidence (if k == pair then equalPay else .undetermined))
-- Evidence for the reversed predicate/object cannot establish the premise.
#guard evaluatePay48 (fun _ => .established)
  (fun f => if f.predicate == some stateEqualityMeasures.work && f.membersAt? .obj == some [stateEqualityMeasures.sameWork]
    then .established else .undetermined) (samePayEvidence .negated) == (.undetermined,.undetermined)

#guard payAssessment pair .established .negated == (.established, .established)
#guard payAssessment pair .established .established == (.established, .negated)
#guard payAssessment pair .established .undetermined == (.established, .undetermined)
#guard payAssessment pair .negated .negated == (.negated, .negated)
#guard payAssessment pair .undetermined .negated == (.undetermined, .undetermined)
#guard payAssessment {pair with payComparison := ⟨"other-pay"⟩} .established .negated ==
  (.established, .undetermined)
#guard payAssessment {pair with woman := ⟨"other-worker"⟩} .established .negated ==
  (.established, .undetermined)
#guard payAssessment {pair with atTime := 1} .established .negated == (.established, .undetermined)

-- Separate evidence for the two comparator categories. An implementation that
-- queries either category twice cannot pass the asymmetric cases.
private def comparisonRoles (woman man : FactStatus) : FactStatus × FactStatus :=
  evaluatePay48 (fun role => if role == equalLifeRights.women then woman
    else if role == equalLifeRights.men then man else .negated)
    (sameWorkEvidence .established) (samePayEvidence .negated)

private def roleStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard roleStatuses.all (fun woman =>
  roleStatuses.all (fun man => comparisonRoles woman man == (woman.and man, woman.and man)))

-- The comparator roles and the observation of equal work are local
-- to this conjunct. Do not transfer them to either neighbouring duty.
#guard (stateEqualityMeasures.syntax.fieldOccurrence? ``stateEqualityMeasures.equalPayRule).any fun (_, part) =>
  (ClauseTree.conditionPlan (Facts := Unit) part (fun _ _ => some .established)).toOption.any fun plan =>
    plan.inputs == [``stateEqualityMeasures.workComparison] &&
    roleStatuses.all fun man => roleStatuses.all fun woman => roleStatuses.all fun same =>
      (evaluatePay48 (fun role => if role == equalLifeRights.men then man
        else if role == equalLifeRights.women then woman else .undetermined)
        (sameWorkEvidence same) (samePayEvidence .negated)).1 == (man.and woman).and same
#guard [``stateEqualityMeasures.protectionRule, ``stateEqualityMeasures.cadreRule].all fun key =>
  (stateEqualityMeasures.syntax.fieldOccurrence? key).any fun (_, part) =>
    match part.compileCondition (Facts := Unit) (fun _ => some fun _ => .established) with
    | .error .missingRoot => true
    | _ => false

#guard equalLifeRights.termEntries.get.any (fun t => t.spelling == "妇女" && t.declaresTerm)
#guard stateEqualityMeasures.termEntries.get.any (fun t => t.spelling == "同工同酬" && t.declaresTerm)
#print axioms stateEqualityMeasures.equalPayRule

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.tree.constituentSpans.any fun life =>
    spanText row life.span == "政治的、经济的、文化的、社会的和家庭的生活" &&
    ["政治的", "经济的", "文化的", "社会的", "家庭的"].all (fun topic =>
      row.tree.constituentSpans.any (fun scope =>
        spanText row scope.span == topic && scope.parent.isSome &&
        scope.span.1 ≥ life.span.1 && scope.span.2 ≤ life.span.2))

open CnLaw.Semantics.Constitution
open LaborAndEmployment
#guard sentences.all fun row =>
  let p := row.source.provision
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if p.paragraph == "1" then
    parts.contains ["政治的、经济的、文化的、社会的和家庭的", "生活"] &&
    parts.contains ["政治的", "、", "经济的", "、", "文化的", "、", "社会的", "和", "家庭的"] &&
    parts.contains ["同男子", "平等", "的"]
  else parts.contains ["保护妇女的权利和利益", "，", "实行男女同工同酬", "，", "培养和选拔妇女干部"] &&
    parts.contains ["妇女的", "权利和利益"] && parts.contains ["同工", "同酬"] &&
    parts.contains ["培养和选拔", "妇女干部"]

private def areas48 : List ObjectId :=
  [⟨"cn.constitution.art48.political"⟩,⟨"cn.constitution.art48.economic"⟩,
   ⟨"cn.constitution.art48.cultural"⟩,⟨"cn.constitution.art48.social"⟩,⟨"cn.constitution.art48.family"⟩]
#guard (equalLifeRights.syntax.enumerationFor? equalLifeRights.aspectRange).any (fun (_, members) =>
  members.map (fun member : SourceBinding ObjectId => member.value) == areas48)
#guard equalLifeRights.aspectRange.quantifierAt? equalLifeRights.aspectRange.headBinding.source == some .universal
#guard equality.effect.qualifyingPredications.any (fun qualifier =>
  qualifier.target.value == some equalLifeRights.rights && qualifier.role == .amod &&
  qualifier.predicate.predicate == some equalLifeRights.equality &&
  qualifier.predicate.membersAt? .obl == some [equalLifeRights.men])
private def equalityOccurrence (event person domain : ObjectId) (actual : FactStatus) :=
  equalLifeRights.equalityRule.query.evaluate (ScopedNormativeCase.mk .established
    (⟨person, fun _ _ => .undetermined,
      fun p kind country => if p == pair.woman && country == GeneralPrinciple.stateNature.subject
        then women kind else .negated⟩ : QualifiedNominalEvidence)
    ⟨domain, fun _ _ => .negated⟩
    (fun norm _ scope candidate =>
      if event == pair.workComparison && person == pair.woman &&
        scope.head == equalLifeRights.dimensions && candidate == domain &&
        norm.qualifyingPredications.any (fun qualifier =>
          qualifier.target.value == some equalLifeRights.rights && qualifier.role == .amod &&
          qualifier.predicate.predicate == some equalLifeRights.equality &&
          qualifier.predicate.membersAt? .obl == some [equalLifeRights.men])
      then actual else .undetermined))
#guard areas48.all fun domain => roleStatuses.all fun actual =>
  equalityOccurrence pair.workComparison pair.woman domain actual == .ok (.established, actual)
#guard equalityOccurrence pair.payComparison pair.woman equalLifeRights.political .established ==
  .ok (.established,.undetermined)
#guard equalityOccurrence pair.workComparison pair.man equalLifeRights.political .established ==
  .ok (.negated,.undetermined)

-- A different reading of the actual scoped quantifier cannot reuse
-- the earlier compiled normative position. The comparator's actual
-- oblique source also cannot be moved to an unrelated role.
private def equalityMutationFacts :=
  ScopedNormativeCase.mk .established
    (⟨pair.woman, fun _ _ => .established, fun _ _ _ => .established⟩ : QualifiedNominalEvidence)
    ⟨equalLifeRights.political, fun _ _ => .established⟩
    (fun _ _ _ _ => .established)
#guard
  let original := equalLifeRights.syntax
  let key : Lean.Name := ``equalLifeRights.allAspects
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let updated := if label.cat.fields.contains key then
      match label with
      | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
        if payload.declaration == (some key) then { payload with meaning := some (.quantifier .existential) }
        else payload } tok
      | _ => label
      else label
    RoseTree.node updated children
  changed.components.map (·.text) == original.components.map (·.text) &&
    ({ equalLifeRights.equalityRule.query with originCertificate := none, tree := changed }.evaluate equalityMutationFacts).toOption.isNone
#guard
  let original := equalLifeRights.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.linguistic == some (.lex .ADP) && label.cat.dependency == some .obl &&
      children.any (fun child => child.value.cat.fields.contains ``equalLifeRights.men)
    then node.withDependency .advmod else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    ({ equalLifeRights.equalityRule.query with originCertificate := none, tree := changed }.evaluate equalityMutationFacts).toOption.isNone

open stateEqualityMeasures (womenRights womenInterests training selection cadres)
#guard womenRights != womenInterests && training != selection
#guard roleStatuses.all fun a => roleStatuses.all fun b =>
  let protectedItems := stateEqualityMeasures.protectionRule.query.evaluate (⟨.dependency .obj,fun _ _ => .established,
    fun frame provider member =>
      if frame.modality? != some .duty || provider.value != some stateEqualityMeasures.state then .undetermined
      else match frame.argumentAt? .obj with
       | some arg => match arg.nominalFrames.filter (fun n => n.headBinding.source == member.source && some n.head == member.value) with
         | [n] => if n.qualifiers != [equalLifeRights.women] then .undetermined else
             if n.head == womenRights then a else if n.head == womenInterests then b else .undetermined
         | _ => .undetermined
       | none => .undetermined⟩ : PredicateParticipationCase)
  let steps := stateEqualityMeasures.cadreRule.query.evaluate (⟨.dependency .obj,fun _ _ => .established,
    fun frame provider member =>
      if frame.scopedModalities.map (·.value) != [.duty] || provider.value != some stateEqualityMeasures.state ||
         member.value != some cadres || !(frame.qualifiedObject?.any (fun n => n.qualifiers == [equalLifeRights.women])) then .undetermined
      else if frame.predicate == some training then a else if frame.predicate == some selection then b else .undetermined⟩ : PredicateParticipationCase)
  protectedItems.toOption.any (fun rows => rows.flatMap (fun row => row.2.map fun report =>
    (report.member.value,report.applicability,report.participants.map (·.status))) ==
      [(some womenRights,.established,[a]),(some womenInterests,.established,[b])]) &&
  steps.toOption.any (fun rows => rows.flatMap (fun row => row.2.map fun report =>
    (row.1.predicate,report.applicability,report.participants.map (·.status))) ==
      [(some training,.established,[a]),(some selection,.established,[b])])

private def checkPay48 (k : EqualPayKey Nat) (woman man job wages : FactStatus) :=
  evaluatePay48 (fun category =>
    if k.atTime != pair.atTime then .undetermined
    else if k.woman == pair.woman && category == equalLifeRights.women then woman
    else if k.man == pair.man && category == equalLifeRights.men then man else .undetermined)
    (sameWorkEvidence (if k == pair then job else .undetermined))
    (samePayEvidence (if k == pair then wages else .undetermined))
#guard roleStatuses.all fun w => roleStatuses.all fun m => roleStatuses.all fun job => roleStatuses.all fun wages =>
  let applies := (w.and m).and job
  checkPay48 pair w m job wages == (applies, applies.and wages.not)
#guard [{pair with atTime := 1}, {pair with woman := pair.man}, {pair with man := pair.woman},
        {pair with workComparison := pair.payComparison}, {pair with payComparison := pair.workComparison}].all
  fun other => checkPay48 other .established .established .established .negated == (.undetermined,.undetermined)
open stateEqualityMeasures in
#guard workComparison.predicate == some sameWork &&
  (workComparison.singleBindingAt? .obj).bind (·.value) == some work &&
  (stateEqualityMeasures.syntax.fieldOccurrence? ``stateEqualityMeasures.workComparison).any (fun (_, node) =>
    node.value.cat.conditionInput == some ``stateEqualityMeasures.workComparison)

#guard
  let original := stateEqualityMeasures.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``stateEqualityMeasures.work then node.withDependency .advmod else node
  changed.components.map (·.text) == original.components.map (·.text) &&
  (changed.predicateFrameFor? ``stateEqualityMeasures.workComparison).any (fun frame =>
    Observation.read frame (fun _ _ => FactStatus.established) == .undetermined)

-- The conditional content query must not treat a same-text wrong role as
-- a proved comparison; an invalid condition attachment cannot be bypassed.
private def comparisonMutationFacts : ConditionalClausalCase :=
  ⟨.established, fun _ => .established, fun _ => .established,
    fun _ frames => match frames with | [frame] => sameWorkEvidence .established frame | _ => .undetermined,
    samePayEvidence .negated⟩
#guard
  let original := stateEqualityMeasures.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``stateEqualityMeasures.work then node.withDependency .advmod else node
  let result : Except ConditionError (List ConditionalClausalReport) :=
    ({ stateEqualityMeasures.equalPayRule.query with originCertificate := none, tree := changed }).evaluate comparisonMutationFacts
  changed.components.map (·.text) == original.components.map (·.text) &&
    result.toOption.any (fun rows => rows.map ConditionalClausalReport.applicability == [.undetermined])
#guard
  let original := stateEqualityMeasures.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``stateEqualityMeasures.workComparison then node.withDependency .obj else node
  let result : Except ConditionError (List ConditionalClausalReport) :=
    ({ stateEqualityMeasures.equalPayRule.query with originCertificate := none, tree := changed }).evaluate comparisonMutationFacts
  changed.components.map (·.text) == original.components.map (·.text) && result.toOption.isNone

CNLAW-END-TESTS -/
