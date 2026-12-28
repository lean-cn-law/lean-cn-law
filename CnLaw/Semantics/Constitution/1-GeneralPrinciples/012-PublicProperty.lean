import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

import CnLaw.Kernel.Syntax.Tree.SharedAdjunct
/-!
# 宪法总纲：公共财产保护

区分公共财产不可侵犯的原则、国家保护职责和侵占或破坏的禁令。
末句按国家或集体财产核对客体，不由财产名称推定个案权属，也不由禁令推出处罚。
-/
namespace CnLaw.Semantics.Constitution.PublicProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article12
  retained_from .enacted1982
  where
  | S inviolability source 12 "1"  -- AI 层级原文：句子｜社会主义的公共财产神圣不可侵犯。
    | NOUN export_term socialistPublicPropertyTerm  -- AI 层级原文：名词短语｜社会主义的公共财产
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义的
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm as publicIdeology =>
              { explanation := "修饰公共财产，不单以政治制度推定具体财产权属。" }
        | PART "的" =>
            model socialistScope :
              (ObjectId → ObjectId → ObjectId → ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (fun category domain nature ideology => ⟨category, (domain, nature, ideology)⟩) =>
                { explanation := "社会主义修饰公共财产整体，不由财产名称反推权属。" }
      | NOUN  -- AI 层级原文：名词短语｜公共财产
        | ADJ "公共" .amod =>
            model publicCharacter : ObjectId := ⟨"cn.constitution.art12.publicCharacter"⟩ =>
              { explanation := "限定财产的公共性质，不等同于只归国家所有。" }
        | NOUN "财产" =>
            model propertyDomain : ObjectId := ⟨"cn.constitution.art12.propertyDomain"⟩ =>
              { explanation := "中心词为财产，公有制或组织身份本身不是这里的客体。" }
      , { description := "原文所称社会主义的公共财产；不由字面认定具体权属。"
          formalization := fun node =>
            model property : ObjectId :=
              ⟨"cn.constitution.art12.socialistPublicProperty"⟩ =>
            model publicPropertyClassification :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (inviolability.socialistScope property inviolability.propertyDomain
                inviolability.publicCharacter inviolability.publicIdeology) => node }
    | ADJ  -- AI 层级原文：形容词短语｜神圣不可侵犯
      | ADJ "神圣" =>
          model solemnCharacter : ObjectId := ⟨"cn.constitution.art12.solemnCharacter"⟩ =>
            { explanation := "表明原则的郑重性质，不直接规定限制或处罚的等级。" }
      | VERB  -- AI 层级原文：动词短语｜不可侵犯
        | ADV "不" => model deny := Bool.not => { explanation := "否定可侵犯，不否定财产的公共性质。" }
        | VERB  -- AI 层级原文：动词短语｜可侵犯
          | AUX "可" =>
              model permissible : Bool := true =>
                { explanation := "这里的可指规范上的许可，不断言现实中不能发生侵犯。" }
          | VERB "侵犯" =>
              model infringement : ObjectId := ⟨"cn.constitution.art12.infringement"⟩ =>
                { explanation := "首款的概括性行为，不限于下款具体列举的侵占、破坏。" }
      , { description := "本句陈述不可侵犯原则；具体行为、主体和客体由下款禁令另行判断。",
          formalization := fun node =>
            model principle : NKind := .purpose =>
            model permissionFor :
              (FactStatus → Observation.OutcomeQuery (ObjectId → FactStatus) ObjectId Bool) :=
              (fun (force : FactStatus) classify act =>
                Observation.conclusion
                  (Observation.onMember [inviolability.infringement] act
                    (fun _ => force.and (Observation.read inviolability.property classify)))
                  (inviolability.deny inviolability.permissible)) =>
            model inviolableObject :
              (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
              ⟨inviolability.property, (inviolability.solemnCharacter, inviolability.infringement)⟩ => node }
    | PUNCT "。"

  | S protectProperty source 12 "2"  -- AI 层级原文：句子｜国家保护社会主义的公共财产。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家负保护职责，不指定一个具体机关承担个案措施。" }
    | VERB model rule := NKind.duty  -- AI 层级原文：动词短语｜保护社会主义的公共财产
      | VERB "保护" =>
          model protection : ObjectId := ⟨"cn.constitution.art12.protectPublicProperty"⟩ =>
            { explanation := "国家对首款所涉公共财产负保护职责。" }
      | NOUN .obj use_term inviolability.socialistPublicPropertyTerm  -- AI 层级原文：名词短语｜社会主义的公共财产
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义的
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as protectedIdeology =>
                { explanation := "承接第一款的法定修饰范围。" }
          | PART "的" .case, { explanation := "与首款同一修饰关系。" }
        | NOUN condition protectedProperty  -- AI 层级原文：名词短语｜公共财产
          | ADJ "公共" .amod =>
              model protectedCharacter := inviolability.publicCharacter =>
                { explanation := "保护的公共性质与首款相同。" }
          | NOUN "财产" =>
              model protectedProperty := inviolability.property =>
                { explanation := "保护职责指向首款的整个公共财产类别。" }
    | PUNCT "。"

  | S prohibitPropertyHarm source 12 "2"
    -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产。
    | VERB  -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
      | VERB "禁止" =>
          model prohibitionKind : NKind := .prohibition =>
            { explanation := "本句结论是禁止，不由此推断处罚。" }
      | S model rule := prohibitPropertyHarm.prohibitionKind  -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
        | NOUN  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" .det =>
              model anyActor : ScopeQuantifier := .universal =>
                { explanation := "组织和个人共用同一个全称主体范围。" }
          | NOUN .any model actorAlternative  -- AI 层级原文：名词短语｜组织或者个人
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model organization : ObjectId := ⟨"cn.constitution.art12.organization"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。" }
            | CCONJ "或者", { explanation := "组织、个人是独立主体分支，任一成立即可。", value := .term prohibitPropertyHarm.actorAlternative.combinePair }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model person : ObjectId := ⟨"cn.constitution.art12.person"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。" }
        | VERB as actions  -- AI 层级原文：动词短语｜用任何手段侵占或者破坏国家的和集体的财产
          | ADP .adjunction (coveredMeans := prohibitPropertyHarm.byMeans prohibitPropertyHarm.means prohibitPropertyHarm.anyMeans prohibitPropertyHarm.actions)
            -- AI 层级原文：介词短语·修饰｜用任何手段
            , { description := "作用于侵占与破坏两项，不设手段限制。", adjunctDistribution := .distributive }
            | ADP "用" =>
                model byMeans :
                  (ObjectId → ScopeQuantifier → List ObjectId →
                    PropertyAttribution ObjectId (ScopeQuantifier × List ObjectId)) :=
                  (fun means quantifier actions => ⟨means, (quantifier, actions)⟩) =>
                  { explanation := "将手段限定分别连到侵占和破坏；「任何」不增加指定手段的证据条件。" }
            | NOUN  -- AI 层级原文：名词短语｜任何手段
              | DET "任何" =>
                  model anyMeans : ScopeQuantifier := .universal =>
                    { explanation := "手段不限；不要求某一种手段已有证据。" }
              | NOUN "手段" =>
                  model means : ObjectId := ⟨"cn.constitution.art12.means"⟩ =>
                    { explanation := "方式范围限定同一行为，任何手段不是另一个行为或被侵害客体。" }
          | VERB .any model conductAlternative  -- AI 层级原文：动词短语｜侵占或者破坏
            | VERB "侵占" =>
                model encroach : ObjectId := ⟨"cn.constitution.art12.encroach"⟩ =>
                  { explanation := "与破坏择一，使用同一个财产范围。" }
            | CCONJ "或者", { explanation := "侵占和破坏是独立行为分支，不要求同时成立。", value := .term prohibitPropertyHarm.conductAlternative.combinePair }
            | VERB "破坏" .conj =>
                model destroy : ObjectId := ⟨"cn.constitution.art12.destroy"⟩ =>
                  { explanation := "与侵占择一，适用同样的主体和客体。" }
          | NOUN  -- AI 层级原文：名词短语｜国家的和集体的财产
            | NOUN .adjunction .any model ownershipAlternative  -- AI 层级原文：名词短语·修饰｜国家的和集体的
              | NOUN  -- AI 层级原文：名词短语｜国家的
                | NOUN "国家" =>
                    model stateAssets : ObjectId := ⟨"cn.constitution.art12.stateAssets"⟩ =>
                      { explanation := "国家财产这一权属分支，不据名称推定权属。" }
                | PART "的" =>
                    model ownershipOf :
                      (ObjectId → (ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                      PropertyAttribution.mk =>
                        { explanation := "国家为权属一支，财产中心词由两支共用。" }
              | CCONJ "和", { explanation := "把国家财产和集体财产都纳入保护，不要求同一财产同时归双方。", value := .term prohibitPropertyHarm.ownershipAlternative.combinePair }
              | NOUN .conj  -- AI 层级原文：名词短语｜集体的
                | NOUN "集体" =>
                    model collectiveAssets : ObjectId := ⟨"cn.constitution.art12.collectiveAssets"⟩ =>
                      { explanation := "集体财产是独立分支，不要求同时属于国家。" }
                | PART "的",
                    { explanation := "集体为另一权属分支，共享财产中心词。", value := .term prohibitPropertyHarm.ownershipOf }
            | NOUN "财产" =>
                model assets := inviolability.propertyDomain =>
                  { explanation := "两类权属均须针对该行为指向的财产，不是针对另一笔资产。" }
            , { description := "两个修饰语共享「财产」，保护两类财产，不要求个案同时属于国家和集体。",
                formalization := fun node =>
                  model ownershipObject :
                    (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                    (prohibitPropertyHarm.ownershipOf prohibitPropertyHarm.assets
                      (prohibitPropertyHarm.stateAssets, prohibitPropertyHarm.collectiveAssets)) => node }
      , { description := "两类主体、两项行为、两类权属各自择一；缺乏证据不当作不成立。",
          formalization := fun node =>
            model decision :=
              (fun (inScope : FactStatus) (actor conduct ownership : ObjectId → FactStatus) =>
                ((Observation.orderedPair? prohibitPropertyHarm.coveredMeans.property.2).filter
                  (fun (first, second) => first != second && prohibitPropertyHarm.anyActor == .universal &&
                    prohibitPropertyHarm.coveredMeans.subject == prohibitPropertyHarm.means &&
                    prohibitPropertyHarm.coveredMeans.property.1 == .universal)).map fun (first, second) =>
                  (prohibitPropertyHarm.rule.activeStatus
                    (inScope, Observation.read prohibitPropertyHarm.organization actor,
                      Observation.read prohibitPropertyHarm.person actor, Observation.read first conduct,
                      Observation.read second conduct,
                      Observation.read prohibitPropertyHarm.ownershipObject.property.1 ownership,
                      Observation.read prohibitPropertyHarm.ownershipObject.property.2 ownership),
                    prohibitPropertyHarm.rule.effect)) =>
            model decisionOnAsset :=
              (fun (inScope : FactStatus) (actor : ObjectId → FactStatus) (subject : Option ObjectId)
                  (conduct : ObjectId → ObjectId → FactStatus)
                  (title : ObjectId → ObjectId → ObjectId → FactStatus) =>
                decision inScope actor
                  (subject.elim (fun _ => .undetermined) conduct)
                  (subject.elim (fun _ => .undetermined) fun asset =>
                    title asset prohibitPropertyHarm.ownershipObject.subject)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicProperty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PublicProperty

private def sentences := article12.reviewProjection.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

#guard inviolability.model.expected.principle == .purpose
example : inviolability.socialistPublicPropertyTerm.exportedModel.value =
    inviolability.publicPropertyClassification := rfl
#guard inviolability.termEntries.any (fun occ =>
  occ.declaresTerm && occ.spelling == "社会主义的公共财产" && occ.source.provision.edition == "1982-12-04")
-- The actual predicate and subject supply the legal holder, rather than
-- a hand-written duty tuple. Membership evidence belongs to its real object.
private def dutyFor (force : FactStatus) (party : ObjectId) (classify : ObjectId → FactStatus) := do
  let query := protectProperty.rule.query
  let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | none
  let some holder := frame.subjectBinding? | none
  let some action := frame.predicate | none
  let some [member] := frame.membersAt? .obj | none
  let result := query.evaluate (RuleCase.mk (force.and (FactStatus.ofBool (holder.value == some party)))
    (fun key : ObjectId => if key == member then classify key else .undetermined))
  let some answer := result.toOption | none
  return (answer.status, answer.candidate.expected, action)

#guard dutyFor .established protectProperty.state
    (fun id => if id == inviolability.property then .undetermined else .negated)
  == some (.undetermined, .duty, protectProperty.protection)
#guard protectProperty.rule.effect == .duty
#guard protectProperty.rule.activeStatus (.established, .undetermined) == .undetermined

private def rule := prohibitPropertyHarm.rule
#guard rule.effect == .prohibition
-- Either kind of property suffices, and so does either prohibited act.
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established, .negated)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .undetermined)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .negated, .negated)
  == .negated
#guard rule.activeStatus (.undetermined, .negated, .established, .established, .negated, .established, .negated)
  == .undetermined


private def decision := prohibitPropertyHarm.decision

private def exact (expected : ObjectId) (strength : FactStatus) (actual : ObjectId) :=
  if actual == expected then strength else .negated

-- Nothing in the “any means” phrase narrows the combinations of actors,
-- conducts or ownership classes. Every 2 × 2 × 2 case is live in this query.
#guard [prohibitPropertyHarm.organization, prohibitPropertyHarm.person].all fun who =>
  [prohibitPropertyHarm.encroach, prohibitPropertyHarm.destroy].all fun act =>
    [prohibitPropertyHarm.stateAssets, prohibitPropertyHarm.collectiveAssets].all fun owns =>
      decision .established (exact who .established) (exact act .established) (exact owns .established)
        == some (.established, .prohibition) &&
      decision .established (exact who .established) (exact act .established) (exact owns .undetermined)
        == some (.undetermined, .prohibition)

#guard decision .established (exact prohibitPropertyHarm.organization .established)
    (exact prohibitPropertyHarm.encroach .established) (exact inviolability.property .established)
  == some (.negated, .prohibition)
#guard decision .established (exact prohibitPropertyHarm.person .established)
    (fun _ => .negated) (exact prohibitPropertyHarm.collectiveAssets .established)
  == some (.negated, .prohibition)

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any (fun node => String.join (Tree.tokens node) == whole &&
    parts.all (fun part => node.children.any (fun child => String.join (Tree.tokens child) == part)))

#guard (sentences.filter (·.legacyDeclarationKey == `prohibitPropertyHarm)).all fun row =>
  childrenHave row "用任何手段侵占或者破坏国家的和集体的财产"
    ["用任何手段", "侵占或者破坏", "国家的和集体的财产"] &&
  childrenHave row "国家的和集体的财产" ["国家的和集体的", "财产"]

private def attachmentText (tree : Tree) (path : List Nat) : Option String :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (sentences.filter (·.legacyDeclarationKey == `prohibitPropertyHarm)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (attachmentText row.tree edge.source, attachmentText row.tree edge.target, edge.distribution)) ==
  [(some "用任何手段", some "侵占", .distributive), (some "用任何手段", some "破坏", .distributive)]

#guard inviolability.publicPropertyClassification.subject == inviolability.property
#guard inviolability.publicPropertyClassification.property.1 == inviolability.propertyDomain
#guard inviolability.inviolableObject.property.2 != prohibitPropertyHarm.encroach
#guard prohibitPropertyHarm.ownershipObject.subject == inviolability.propertyDomain
private def house : ObjectId := ⟨"fact.example.house"⟩
private def otherAsset : ObjectId := ⟨"fact.example.otherAsset"⟩

private def titleOn (expected : ObjectId) (actual domain owner : ObjectId) : FactStatus :=
  if actual == expected && domain == inviolability.propertyDomain &&
    owner == prohibitPropertyHarm.collectiveAssets then .established else .negated

private def damageOn (actual : ObjectId) : ObjectId → FactStatus :=
  if actual == house then exact prohibitPropertyHarm.destroy .established else fun _ => .negated

#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) (some house) damageOn (titleOn house)
  == some (.established, .prohibition)
-- Ownership evidence for a different asset cannot be combined with this damage.
#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) (some house) damageOn (titleOn otherAsset)
  == some (.negated, .prohibition)
#guard prohibitPropertyHarm.decisionOnAsset .established
    (exact prohibitPropertyHarm.person .established) none damageOn (titleOn house)
  == some (.undetermined, .prohibition)
#guard prohibitPropertyHarm.coveredMeans.subject == prohibitPropertyHarm.means
#guard prohibitPropertyHarm.coveredMeans.property ==
  (.universal, [prohibitPropertyHarm.encroach, prohibitPropertyHarm.destroy])

-- 原文顺序和事实键独立于被测动作，避免撞键或对调后自证。
private def conductKeys12 : List ObjectId :=
  [⟨"cn.constitution.art12.encroach"⟩, ⟨"cn.constitution.art12.destroy"⟩]
#guard prohibitPropertyHarm.coveredMeans.property.2 == conductKeys12
#guard [prohibitPropertyHarm.encroach, prohibitPropertyHarm.destroy] == conductKeys12

#guard
  let query := protectProperty.rule.query
  (query.tree.predicateFrameFor? (sourceNode query.name)).any fun frame =>
    frame.membersAt? .obj == some [inviolability.property] &&
    (frame.argumentAt? .obj).any fun argument =>
      argument.nominalFrames.any fun member =>
        member.qualifications.any (fun edge => edge.modifier.value == protectProperty.protectedCharacter) &&
        member.qualifications.any (fun edge => edge.modifier.value == protectProperty.protectedIdeology)

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all fun edition =>
  (protectProperty.rule.queryAt edition).any fun query =>
    query.hasSelectedProvision &&
    (query.tree.predicateFrameFor? (sourceNode query.name)).any fun frame =>
      frame.subjectBinding?.bind (·.value) == some protectProperty.state &&
      frame.membersAt? .obj == some [inviolability.property] &&
      frame.predicate == some protectProperty.protection

#guard prohibitPropertyHarm.ownershipObject.property ==
  (⟨"cn.constitution.art12.stateAssets"⟩, ⟨"cn.constitution.art12.collectiveAssets"⟩)

private def states12 := [FactStatus.established, .negated, .undetermined]
#guard conductKeys12.all fun act =>
  states12.all fun status =>
    let who := exact prohibitPropertyHarm.person .established
    let fact := exact act status
    let title := exact prohibitPropertyHarm.collectiveAssets .established
    decision .established who fact title == some (status, .prohibition) &&
    prohibitPropertyHarm.decisionOnAsset .established who (some house)
      (fun asset => if asset == house then fact else fun _ => .negated) (titleOn house)
      == some (status, .prohibition)

#guard states12.all fun force => states12.all fun covered =>
  let belongs := exact inviolability.property covered
  inviolability.permissionFor force belongs inviolability.infringement ==
    (force.and covered, if force.and covered == .established then some false else none) &&
  inviolability.permissionFor force belongs prohibitPropertyHarm.destroy == (.negated, none) &&
  dutyFor force protectProperty.state belongs ==
    some (force.and covered, .duty, protectProperty.protection) &&
  dutyFor force ⟨"other"⟩ belongs == some (.negated, .duty, protectProperty.protection)

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `inviolability =>
    childrenHave row "不可侵犯" ["不", "可侵犯"] && childrenHave row "可侵犯" ["可", "侵犯"] &&
    childrenHave row "社会主义的公共财产" ["社会主义的", "公共财产"]
  | `protectProperty => childrenHave row "社会主义的公共财产" ["社会主义的", "公共财产"]
  | `prohibitPropertyHarm =>
    childrenHave row "任何组织或者个人" ["任何", "组织或者个人"] &&
    childrenHave row "侵占或者破坏" ["侵占", "或者", "破坏"] &&
    childrenHave row "国家的和集体的" ["国家的", "和", "集体的"]
  | _ => false

open CnLaw.Syntax in
#guard (prohibitPropertyHarm.syntax.fieldOccurrence? ``prohibitPropertyHarm.rule).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `organization [`person, `encroach, `destroy, `stateAssets, `collectiveAssets]).toOption.any fun plan =>
    states12.all fun a => states12.all fun b => states12.all fun c =>
    states12.all fun d => states12.all fun e => states12.all fun f =>
      let expected := (a.or b).and ((c.or d).and (e.or f))
      plan.evaluate (a, b, c, d, e, f) == expected &&
        rule.activeStatus (.established, a, b, c, d, e, f) == expected
CNLAW-END-TESTS -/
