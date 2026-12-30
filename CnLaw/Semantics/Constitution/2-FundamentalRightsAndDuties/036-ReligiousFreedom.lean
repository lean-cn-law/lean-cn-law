import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：宗教信仰自由

第三十六条自 1982 年以来正文未改。四款规定公民的宗教信仰自由、
不受强制和歧视、正常宗教活动的保护及其界限，以及不受外国势力支配。
「正常」「利用宗教」「支配」等是待证条件；本条不据此认定具体行为或制裁。
-/
namespace CnLaw.Semantics.Constitution.ReligiousFreedom
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel



formalized_article article36
  retained_from .enacted1982
  where
  | S religiousFreedom source 36 "1"  -- AI 层级原文：句子｜中华人民共和国公民有宗教信仰自由。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "本国公民，不要求证明已经信仰宗教。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "自由适用于公民，不以有信仰作为前提。" }
    | VERB  -- AI 层级原文：动词短语｜有宗教信仰自由
      | VERB "有" => model entitled : NormativeAscription := .ascribes => { explanation := "公民具有信仰自由，不以有信仰为条件。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜宗教信仰自由
        | NOUN .adjunction .nmod use_term votingAndCandidacy.religiousBeliefTerm  -- AI 层级原文：名词短语·修饰｜宗教信仰
          | NOUN "宗教" =>
              model religion := votingAndCandidacy.religion =>
                { explanation := "复用上一条的宗教限定，作为信仰自由的范围。" }
          | NOUN "信仰" =>
              model belief := votingAndCandidacy.religiousBelief =>
                { explanation := "信仰是受保障的自由范围，不是公民资格。" }
        | NOUN "自由" =>
            model beliefFreedom : NKind := .right =>
              { explanation := "宗教信仰自由是公民权利；结合第二款，包含信仰宗教与不信仰宗教两向自由，具体活动仍受第三款等界限。" }
      , { description := "中心语「自由」由「宗教信仰」限定；不把宗教信仰拆成两个并列自由，也不从自由本身推出任何具体活动必然受保护。" }
    | PUNCT "。"

  | S coercionAndDiscrimination source 36 "2"
    -- AI 层级原文：句子｜任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜任何国家机关、社会团体和个人
      | DET "任何" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖国家机关、社会团体和个人三类主体，不要求同一主体同时属于所有类别。" }
      | NOUN .any condition
        | NOUN use_term complianceDuty.stateAuthorityTerm  -- AI 层级原文：名词短语｜国家机关
          | NOUN "国家" .nmod =>
              model organCountry := complianceDuty.organState =>
                { explanation := "区分国家机关和国家本身。" }
          | NOUN "机关" =>
              model stateOrgan := complianceDuty.stateOrgans =>
                { explanation := "名单中的国家机关类别，不是国家本身。" }
        | PUNCT "、"
        | NOUN .conj use_term complianceDuty.socialAssociationsTerm  -- AI 层级原文：名词短语｜社会团体
          | NOUN "社会" .nmod =>
              model associationScope : ObjectId := ⟨"cn.constitution.art36.socialOrganizationScope"⟩ =>
                { explanation := "社会限定团体的种类。" }
          | NOUN "团体" => model socialGroup := complianceDuty.associations => { explanation := "名单中的社会团体类别。" }
        | CCONJ "和", { explanation := "任何同时限定三类行为主体。" }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm as individual =>
              { explanation := "引用前文的个人类别，不移植第一条的备选管辖解释。" }
    | VERB  -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民
      | VERB as coercionRule  -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教
        | AUX "不得" .aux => model banCoercion : NKind := .prohibition => { explanation := "禁止强制两种选择。" }
        | VERB "强制" =>
            model coercion : ObjectId := ⟨"cn.constitution.art36.coercion"⟩ =>
              { explanation := "强制与歧视是两项不同的行为。" }
        | S .ccomp  -- AI 层级原文：从句｜公民信仰宗教或者不信仰宗教
          | NOUN "公民" .nsubj =>
              use_term protectListedOwnership.citizenTerm =>
                model coercionCitizen := protectListedOwnership.citizen =>
                  model coercionPatientRole : ArgumentStructure.ThetaRole := .patient =>
                  { explanation := "对象为公民；不得用行为证据代替公民身份。" }
          | VERB  -- AI 层级原文：动词短语｜信仰宗教或者不信仰宗教
            | VERB  -- AI 层级原文：动词短语｜信仰宗教
              | VERB "信仰" =>
                  model believe : ObjectId := ⟨"cn.constitution.art36.beliefChoice"⟩ =>
                    model beliefFreedomIdentity : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.art36.freedomToBelieve"⟩, kind := .right } =>
                    { explanation := "强制公民作出信仰选择。" }
              | NOUN "宗教" .obj =>
                  model coercedBelief : ObjectId := ⟨"cn.constitution.art36.coercedBelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民信仰宗教。" }
            | CCONJ "或者"
            | VERB .conj  -- AI 层级原文：动词短语｜不信仰宗教
              | ADV "不" .advmod => model coercedNegation : SourceOperation := .negation =>
                { explanation := "否定第二种被强制的选择。", value := .term coercionAndDiscrimination.notBelieve }
              | VERB "信仰" =>
                  model notBelieve : ObjectId := ⟨"cn.constitution.art36.nonbeliefChoice"⟩ =>
                    model nonbeliefFreedomIdentity : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.art36.freedomNotToBelieve"⟩, kind := .right } =>
                    { explanation := "在否定下对应不信仰，不能与前项替换。" }
              | NOUN "宗教" .obj =>
                  model coercedNonbelief : ObjectId := ⟨"cn.constitution.art36.coercedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民不信仰宗教。" }
        , { description := "任何一类主体强制公民信仰宗教或不信仰宗教均落入禁止；两向择一，不要求同时发生。" }
      | PUNCT "，"
      | VERB .conj as discriminationRule  -- AI 层级原文：动词短语｜不得歧视信仰宗教的公民和不信仰宗教的公民
        | AUX "不得" .aux => model banDiscrimination : NKind := .prohibition => { explanation := "禁止歧视两类公民。" }
        | VERB "歧视" =>
            model discrimination : ObjectId := ⟨"cn.constitution.art36.discrimination"⟩ =>
              { explanation := "歧视与强制是两项不同的行为。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜信仰宗教的公民和不信仰宗教的公民
          | NOUN  -- AI 层级原文：名词短语｜信仰宗教的公民
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜信仰宗教的
              | VERB "信仰" =>
                  model believer : ObjectId := ⟨"cn.constitution.art36.believerStatus"⟩ =>
                    { explanation := "在第一类歧视对象中限定信仰者。" }
              | NOUN "宗教" .obj =>
                  model discriminatedBelief : ObjectId := ⟨"cn.constitution.art36.discriminatedBelief"⟩ =>
                    { explanation := "一项禁止分支：歧视信仰宗教的公民。" }
              | PART "的" .mark,
                { explanation := "限定第一类受歧视公民。", value := .term coercionAndDiscrimination.believer }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model religiousCitizen := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。" }
          | CCONJ "和"
          | NOUN .conj  -- AI 层级原文：名词短语｜不信仰宗教的公民
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜不信仰宗教的
              | ADV "不" .advmod => model discriminatedNegation : SourceOperation := .negation =>
                { explanation := "不信仰不是信仰状态缺证。", value := .term coercionAndDiscrimination.nonbeliever }
              | VERB "信仰" =>
                  model nonbeliever : ObjectId := ⟨"cn.constitution.art36.nonbelieverStatus"⟩ =>
                    { explanation := "在第二类歧视对象中此词受不否定。" }
              | NOUN "宗教" .obj =>
                  model discriminatedNonbelief : ObjectId := ⟨"cn.constitution.art36.discriminatedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：歧视不信仰宗教的公民。" }
              | PART "的" .mark,
                { explanation := "限定第二类受歧视公民。", value := .term coercionAndDiscrimination.nonbeliever }
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model nonreligiousCitizen := protectListedOwnership.citizen =>
                    { explanation := "对象为公民；不得用行为证据代替公民身份。" }
        , { description := "任何一类主体歧视信仰宗教或不信仰宗教的公民均落入禁止；两类对象择一，不要求同时发生。" }
    | PUNCT "。"

  | S protectNormalReligiousActivities source 36 "3"  -- AI 层级原文：句子｜国家保护正常的宗教活动。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护义务的主体；本句不指定主管机关。" }
    | VERB model protection : NKind := .duty  -- AI 层级原文：动词短语｜保护正常的宗教活动
      | VERB "保护" =>
          model protect : ObjectId := ⟨"cn.constitution.art36.protectNormalActivity"⟩ =>
            { explanation := "国家的保护义务，不能由此判定个案许可或处罚。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜正常的宗教活动
        | ADJ .adjunction .amod condition  -- AI 层级原文：形容词短语·修饰｜正常的
          | ADJ "正常" =>
              model normal : ObjectId := ⟨"cn.constitution.art36.normal"⟩ =>
                { explanation := "是否正常需独立核证。" }
          | PART "的", { explanation := "正常限定宗教活动。", value := .term protectNormalReligiousActivities.normal }
        | NOUN condition activity export_term religiousActivityTerm  -- AI 层级原文：名词短语｜宗教活动
          | NOUN "宗教" .nmod => model religiousDomain := religiousFreedom.religion => { explanation := "限制此处活动类型。" }
          | NOUN "活动" =>
              model activity : ObjectId := ⟨"cn.constitution.art36.activity"⟩ =>
                { explanation := "第三款保护的是正常宗教活动；不等于认定所有活动均正常。" }
      , { description := "「正常」是独立条件；缺证不等于不正常。保护义务与实际保护行为分别取证，后者也不单独证明已充分履行。" }
    | PUNCT "。"

  | S prohibitReligiousAbuse source 36 "3"
    -- AI 层级原文：句子｜任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。
    | NOUN .nsubj condition person  -- AI 层级原文：名词短语｜任何人
      | DET "任何" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何人；不要求同一主体同时实施三类危害。" }
      | NOUN "人" =>
          model person : ObjectId := ⟨"cn.constitution.art36.person"⟩ =>
            { explanation := "义务主体为任何人，不限公民。" }
    | VERB  -- AI 层级原文：动词短语｜不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
      | AUX "不得" .aux => model banAbuse : NKind := .prohibition => { explanation := "禁止利用宗教进行所列活动。" }
      | VERB  -- AI 层级原文：动词短语｜利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
        | VERB .adjunction .advcl condition means  -- AI 层级原文：动词短语·修饰｜利用宗教
          | VERB "利用" =>
              model means : ObjectId := ⟨"cn.constitution.art36.means"⟩ =>
                { explanation := "同一活动须利用宗教；信仰事实本身不等于利用。" }
          | NOUN "宗教" .obj =>
              model religion := religiousFreedom.religion =>
                { explanation := "信仰事实与用作行为手段的证据分开。" }
        | VERB "进行" =>
            model carryOut : ObjectId := ⟨"cn.constitution.art36.conductActivity"⟩ =>
              { explanation := "宗教手段要用于同一次实施的活动。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
          | VERB .adjunction .acl .any  -- AI 层级原文：动词短语·修饰｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的
            | VERB  -- AI 层级原文：动词短语｜破坏社会秩序
              | VERB "破坏" =>
                  model disruption : ObjectId := ⟨"cn.constitution.art36.disruption"⟩ =>
                    { explanation := "以社会秩序为对象的危害。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜社会秩序
                | NOUN "社会" .nmod =>
                    model socialScope : ObjectId := ⟨"cn.constitution.art36.publicSocialScope"⟩ =>
                      { explanation := "限定相关秩序的社会性。" }
                | NOUN "秩序" =>
                    model publicOrder := maintainPublicOrder.order =>
                      { explanation := "使用同法社会秩序含义，不据名称预设危害。" }
            | PUNCT "、"
            | VERB .conj  -- AI 层级原文：动词短语｜损害公民身体健康
              | VERB "损害" =>
                  model harm : ObjectId := ⟨"cn.constitution.art36.harm"⟩ =>
                    { explanation := "以公民身体健康为对象的危害。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜公民身体健康
                | NOUN "公民" .nmod =>
                    use_term protectListedOwnership.citizenTerm =>
                      model affectedCitizen := protectListedOwnership.citizen =>
                        { explanation := "公民是健康受损对象，不限制规范的行为主体类别。" }
                | NOUN "身体健康" =>
                    model bodyHealth : ObjectId := ⟨"cn.constitution.art36.citizenPhysicalHealth"⟩ =>
                      { explanation := "危害对象是公民身体健康，不用其他主体或权利来替代。" }
            | PUNCT "、"
            | VERB .conj  -- AI 层级原文：动词短语｜妨碍国家教育制度
              | VERB "妨碍" =>
                  model impedance : ObjectId := ⟨"cn.constitution.art36.impedance"⟩ =>
                    { explanation := "以国家教育制度为对象的危害。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家教育制度
                | NOUN "国家" .nmod =>
                    model educationState := stateNature.subject =>
                      { explanation := "限定被妨碍的教育制度的国家层面。" }
                | NOUN "教育" .compound =>
                    model education : ObjectId := ⟨"cn.constitution.art36.educationalDomain"⟩ =>
                      { explanation := "制度所属领域是教育。" }
                | NOUN "制度" =>
                    model educationalSystem : ObjectId := ⟨"cn.constitution.art36.nationalEducationSystem"⟩ =>
                      { explanation := "独立的第三类对象，需要同一活动的证据。" }
            | PART "的" .mark, { explanation := "三项危害并列修饰活动。", value := .term prohibitReligiousAbuse.activity }
          | NOUN "活动" =>
              model activity : ObjectId := ⟨"cn.constitution.art36.abuseActivity"⟩ =>
                { explanation := "同一活动须关联手段和列明危害，不把两个事件拼起来。" }
      , { description := "同一次行为须以宗教为手段，并涉及三类危害之一；不据此认定制裁。" }
    | PUNCT "。"

  | S religiousIndependence source 36 "4"  -- AI 层级原文：句子｜宗教团体和宗教事务不受外国势力的支配。
    | NOUN .nsubj .any model controlledTheme : ArgumentStructure.ThetaRole := .theme  -- AI 层级原文：名词短语｜宗教团体和宗教事务
      | NOUN condition religiousGroup  -- AI 层级原文：名词短语｜宗教团体
        | NOUN "宗教" .nmod => model groupReligion := religiousFreedom.religion => { explanation := "限定第一类受保护对象。" }
        | NOUN "团体" =>
            model religiousGroup : ObjectId := ⟨"cn.constitution.art36.religiousGroup"⟩ =>
              { explanation := "受保护对象之一，不指具体团体。" }
      | CCONJ "和"
      | NOUN .conj condition religiousAffair  -- AI 层级原文：名词短语｜宗教事务
        | NOUN "宗教" .nmod =>
            model affairReligion := religiousFreedom.religion =>
              { explanation := "限定宗教事务，不把一切事务自动带入。" }
        | NOUN "事务" =>
            model religiousAffair : ObjectId := ⟨"cn.constitution.art36.religiousAffair"⟩ =>
              { explanation := "受保护对象之一，与团体不要求同时出现。" }
    | VERB condition domination  -- AI 层级原文：动词短语｜不受外国势力的支配
      | ADV "不", { explanation := "禁止外国势力支配宗教团体或宗教事务。" }
      | VERB "受" => model banControl : NKind := .prohibition =>
          { explanation := "团体和事务是禁止支配的受事。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜外国势力的支配
        | NOUN .adjunction .nmod model controllingAgent : ArgumentStructure.ThetaRole := .agent  -- AI 层级原文：名词短语·修饰｜外国势力的
          | NOUN  -- AI 层级原文：名词短语｜外国势力
            | ADJ "外国" .amod =>
                model foreignCharacter : ObjectId := ⟨"cn.constitution.art36.foreignCharacter"⟩ =>
                  { explanation := "外国性修饰所说势力，不能把正常的对外联系算成支配。" }
            | NOUN "势力" =>
                model foreignForce : ObjectId := ⟨"cn.constitution.art36.foreignForce"⟩ =>
                  { explanation := "支配来自外国势力；不能以单纯外国人身份代替。" }
          | PART "的", { explanation := "外国势力是支配者。" }
        | NOUN "支配" =>
            model domination : ObjectId := ⟨"cn.constitution.art36.domination"⟩ =>
              { explanation := "要求实质支配的证据，不把普通交往当成支配。" }
      , { description := "「支配」须有事实证明；仅有外国身份或正常对外交往，不足以认定。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ReligiousFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»

namespace SelectedScope36
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open ReligiousFreedom

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check36 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article36]).toOption
  let s ← (db.atEdition (article36.key `prohibitReligiousAbuse) epoch).toOption
  let region ← (query s `prohibitReligiousAbuse).toOption
  let endpoint ← (query s `prohibitReligiousAbuse.banAbuse).toOption
  guard (endpoint.cursor.modality == some .prohibition)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`prohibitReligiousAbuse.person, `prohibitReligiousAbuse.means, `prohibitReligiousAbuse.disruption, `prohibitReligiousAbuse.harm, `prohibitReligiousAbuse.impedance])
  guard (states.all fun a => states.all fun b => states.all fun c => states.all fun d => states.all fun e =>
    plan.evaluate (fun key =>
      if key == `prohibitReligiousAbuse.person then a else
      if key == `prohibitReligiousAbuse.means then b else
      if key == `prohibitReligiousAbuse.disruption then c else
      if key == `prohibitReligiousAbuse.harm then d else
      if key == `prohibitReligiousAbuse.impedance then e else
      .undetermined) == a.and (b.and (c.or (d.or e))))
  let s ← (db.atEdition (article36.key `religiousIndependence) epoch).toOption
  let region ← (query s `religiousIndependence).toOption
  let endpoint ← (query s `religiousIndependence.banControl).toOption
  guard (endpoint.cursor.modality == some .prohibition)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`religiousIndependence.religiousGroup, `religiousIndependence.religiousAffair, `religiousIndependence.domination])
  guard (states.all fun a => states.all fun b => states.all fun c =>
    plan.evaluate (fun key =>
      if key == `religiousIndependence.religiousGroup then a else
      if key == `religiousIndependence.religiousAffair then b else
      if key == `religiousIndependence.domination then c else
      .undetermined) == (a.or b).and c)
  guard (FactStatus.negated.and (plan.evaluate (fun _ => .established)) == .negated)
  return true
#guard History.supportedEditions.all fun e => check36 e == some true
end SelectedScope36

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.ReligiousFreedom

private def inputs36 := [GeneralPrinciple.article1,EthnicRelations.article4,RuleOfLaw.article5,PrivateProperty.article13,PublicOrder.article28,ElectoralRights.article34,article36]
private def id36 (n : String) : ObjectId := ⟨"cn.constitution.art36." ++ n⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def religion : ObjectId := ⟨"cn.constitution.art34.religion"⟩
private def stateOrgan36 : ObjectId := ⟨"cn.constitution.art5.stateOrgans"⟩
private def socialGroup36 : ObjectId := ⟨"cn.constitution.art5.socialAssociations"⟩
private def stateOrgan := stateOrgan36
private def socialGroup := socialGroup36
private def individual := RelationClaims.Category.personRef
private def coercion := id36 "coercion"
private def discrimination := id36 "discrimination"
private def believe := id36 "beliefChoice"
private def notBelieve := id36 "nonbeliefChoice"
private def believer := id36 "believerStatus"
private def nonbeliever := id36 "nonbelieverStatus"
private def coercedBelief := id36 "coercedBelief"
private def coercedNonbelief := id36 "coercedNonbelief"
private def discriminatedBelief := id36 "discriminatedBelief"
private def discriminatedNonbelief := id36 "discriminatedNonbelief"
private def coercionCitizen := citizen
private def religiousGroup := id36 "religiousGroup"
private def religiousAffair := id36 "religiousAffair"
private def foreignForce := id36 "foreignForce"
private def foreignCharacter := id36 "foreignCharacter"
private def domination := id36 "domination"
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs36 article36).getD []
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "4")).length == 6

private def paragraphQuotations :=
  (sentences.map (fun row => (row.source.provision.paragraph, row.source.quotation))).eraseDups
#guard paragraphQuotations.length == 5
#guard paragraphQuotations.contains
  ("1", "中华人民共和国公民有宗教信仰自由。")
#guard paragraphQuotations.contains
  ("2", "任何国家机关、社会团体和个人不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民。")
#guard paragraphQuotations.contains
  ("3", "国家保护正常的宗教活动。")
#guard paragraphQuotations.contains
  ("3", "任何人不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动。")
#guard paragraphQuotations.contains
  ("4", "宗教团体和宗教事务不受外国势力的支配。")

private def freedomIds36 (edition : Edition) : Option (List ObjectId) := do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `coercionAndDiscrimination) edition).toOption
  let first ← (query s `coercionAndDiscrimination.beliefFreedomIdentity).toOption
  let second ← (query s `coercionAndDiscrimination.nonbeliefFreedomIdentity).toOption
  [first.cursor,second.cursor].mapM fun c => do
    let values ← c.semanticPayloads.toOption
    let [right] := values.filter (fun b => b.meaning == some (.modality .right) && b.identity.isSome) | none
    right.identity
private def beliefStatus36 (force membership : FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `religiousFreedom) .amended2018).toOption
  let root ← (query s `religiousFreedom).toOption
  let [position] ← root.cursor.ascriptions | none
  let plan ← (interpret root).toOption
  guard (position.kind == .right && plan.inputs == [`religiousFreedom.citizen])
  return force.and (plan.evaluate (fun _ => membership))).getD .undetermined
#guard History.supportedEditions.all fun e => freedomIds36 e == some [id36 "freedomToBelieve",id36 "freedomNotToBelieve"]
#guard beliefStatus36 .established .established == .established
#guard beliefStatus36 .negated .established == .negated
#guard beliefStatus36 .established .negated == .negated
#guard beliefStatus36 .established .undetermined == .undetermined
private structure BanCase36 where
  actor : ObjectId
  patient : ObjectId
  event : ObjectId
  deriving DecidableEq
private def defaultCase : BanCase36 := ⟨⟨"case.actor"⟩,⟨"case.target"⟩,⟨"case.event"⟩⟩
private def actualBans36 (edition : Edition) (coercing : Bool) (k : BanCase36) : Option (List (FactKey BanCase36)) := do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `coercionAndDiscrimination) edition).toOption
  let field := if coercing then `coercionAndDiscrimination.coercion else `coercionAndDiscrimination.discrimination
  let expected := if coercing then `coercionAndDiscrimination.banCoercion else `coercionAndDiscrimination.banDiscrimination
  let h ← (query s field).toOption
  let modal ← (query s expected).toOption
  let frame ← (h.cursor.predicateContentFor none).toOption
  guard (frame.modal.any (fun m => m.id == modal.id && m.modality == some .prohibition))
  let rows ← (frame.participationDemands k (some k.patient)).toOption
  guard (rows.length == 6)
  return rows
private def eventRoles36 (branch : ParticipationEvidence) : Option (ObjectId × ObjectId × ObjectId) := do
  let related ← match branch.clausalContent,branch.relative with
    | some actual,[] => some actual
    | none,[actual] => some actual.actual
    | _,_ => none
  let act ← related.predicate.identity
  let item ← related.object
  return (branch.target.identity,act,item.identity)
private def sourceBans36 (coercing : Bool) (scope : FactStatus)
    (classify : ObjectRef → FactStatus) (event : ParticipationEvidence → FactStatus) : Option FactStatus := do
  let rows ← actualBans36 .enacted1982 coercing defaultCase
  let statuses ← rows.mapM fun key => do
    let .participation actual := key.role | none
    let report ← key.participationReport (scope.and (classify actual.subject.identity)) [(key,event actual)]
    return report.applicability.and report.observed
  return FactStatus.any statuses
private def positionalBan36 (coercing : Bool)
    (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Option FactStatus :=
  let (scope,organ,group,person,member,positive,negative) := facts
  sourceBans36 coercing scope (fun kind => if kind == .object stateOrgan36 then organ else if kind == .object socialGroup36 then group else if kind == individual then person else .undetermined)
    (fun branch => match eventRoles36 branch with
      | some (kind,action,_) => if kind == citizen then member.and
          (if action == (if coercing then id36 "beliefChoice" else id36 "believerStatus") then positive
           else if action == (if coercing then id36 "nonbeliefChoice" else id36 "nonbelieverStatus") then negative else .undetermined)
        else .undetermined
      | none => .undetermined)

-- Actual distinct source actors, matrix predicates, and related positive/negative event occurrences.
#guard History.supportedEditions.all fun edition => [true,false].all fun coercing =>
  (actualBans36 edition coercing defaultCase).any fun keys =>
    let rows := keys.filterMap (fun k => match k.role with | .participation r => some r | _ => none)
    let branchIds := rows.filterMap (fun r => (r.clausalContent.orElse (fun _ => r.relative.head?.map (·.actual))).map (·.predicate.occurrence))
    let ids := rows.map (·.subject.identity) |>.eraseDups
    rows.length == 6 && branchIds.eraseDups.length == 2 && ids == [.object stateOrgan,.object socialGroup,individual] &&
    rows.all (fun r => r.predicate.identity == some (if coercing then id36 "coercion" else id36 "discrimination") && r.target.identity == citizen) &&
    (rows.filter (fun r => (r.clausalContent.orElse (fun _ => r.relative.head?.map (·.actual))).any (·.negation.isSome))).length == 3
#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `coercionAndDiscrimination) .enacted1982).toOption
  let q ← (query s `coercionAndDiscrimination.quantified).toOption
  return q.cursor.binding.bind (·.meaning) == some (.quantifier .universal)).getD false
#guard positionalBan36 true
  (.established, .established, .established, .established, .established, .established, .established)
  == some .established
#guard positionalBan36 true
  (.established, .established, .negated, .negated, .established, .established, .negated)
  == some .established
#guard positionalBan36 true
  (.established, .negated, .negated, .negated, .established, .negated, .negated)
  == some .negated
#guard positionalBan36 true
  (.established, .established, .negated, .negated, .undetermined, .established, .negated)
  == some .undetermined
#guard positionalBan36 true
  (.negated, .established, .established, .established, .established, .established, .established)
  == some .negated

#guard positionalBan36 false
  (.established, .established, .established, .established, .established, .established, .established)
  == some .established
#guard positionalBan36 false
  (.established, .negated, .established, .negated, .established, .negated, .established)
  == some .established
#guard positionalBan36 false
  (.established, .established, .negated, .negated, .established, .negated, .negated)
  == some .negated
#guard positionalBan36 false
  (.established, .negated, .established, .negated, .undetermined, .established, .negated)
  == some .undetermined
#guard positionalBan36 false
  (.negated, .established, .established, .established, .established, .established, .established)
  == some .negated

-- Hold scope and citizenship fixed. Every listed actor and each protected branch
-- must work alone; an all-positive example cannot detect a dropped disjunct.
private def listedActors : List (FactStatus × FactStatus × FactStatus) :=
  [(.established, .negated, .negated), (.negated, .established, .negated),
    (.negated, .negated, .established)]
private def separateBranches : List (FactStatus × FactStatus) :=
  [(.established, .negated), (.negated, .established)]

#guard listedActors.all fun (organ, group, person) =>
  separateBranches.all fun (believing, nonbelieving) =>
    positionalBan36 true
      (.established, organ, group, person, .established, believing, nonbelieving) == some .established &&
    positionalBan36 false
      (.established, organ, group, person, .established, believing, nonbelieving) == some .established

private def normalPlan36 (scope activity normal : FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `protectNormalReligiousActivities) .amended2018).toOption
  let root ← (query s `protectNormalReligiousActivities.protection).toOption
  let actor ← (query s `protectNormalReligiousActivities.state).toOption
  let canonical ← (db.atEdition (GeneralPrinciple.article1.key `stateNature) .amended2018).toOption
  let actualState ← (query canonical `stateNature.subject).toOption
  let plan ← (interpret root).toOption
  guard (actor.cursor.objectId.toOption == actualState.cursor.objectId.toOption &&
    actualState.cursor.objectId.toOption == some state &&
    root.cursor.modality == some .duty &&
    root.node.row.group.getD .all == .all &&
    plan.inputs == [`protectNormalReligiousActivities.normal,`protectNormalReligiousActivities.activity])
  return scope.and (plan.evaluate (fun name => if name == `protectNormalReligiousActivities.normal then normal else if name == `protectNormalReligiousActivities.activity then activity else .undetermined))).getD .undetermined
#guard normalPlan36 .established .established .established == .established
#guard normalPlan36 .established .established .negated == .negated
#guard normalPlan36 .established .negated .established == .negated
#guard normalPlan36 .established .established .undetermined == .undetermined
#guard normalPlan36 .negated .established .established == .negated
private def independenceKeys36 (edition : Edition) (event : ObjectId) : Option (List (FactKey ObjectId)) := do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `religiousIndependence) edition).toOption
  let verb ← (query s `religiousIndependence.banControl).toOption
  let frame ← verb.cursor.predication.toOption
  guard (frame.modality == some .prohibition)
  let rows ← (frame.participationDemands event).toOption
  guard (rows.length == 2)
  return rows
private def independenceSource36 (scope : FactStatus)
    (targetEvidence : ParticipationEvidence → FactStatus)
    (controlEvidence : ParticipationEvidence → FactStatus) : FactStatus := (show Option FactStatus from do
  let keys ← independenceKeys36 .amended2018 ⟨"event"⟩
  let rows ← keys.mapM fun key => do
    let .participation actual := key.role | none
    guard (actual.role == .thematic .agent && actual.target.asReference == actual.subject && actual.participant.identity == .object (id36 "foreignForce") &&
      actual.nominalAction.any (·.identity == id36 "domination") &&
      actual.nominalQualifications.any (fun q => q.governor == actual.target.occurrence && q.member.identity == religion) &&
      actual.nominalQualifications.any (fun q => q.governor == actual.participant.occurrence && q.member.identity == id36 "foreignCharacter"))
    return (scope.and (targetEvidence actual)).and (controlEvidence actual)
  return FactStatus.any rows).getD .undetermined
private def independenceFor36 (scope : FactStatus) (evidence : ObjectId → FactStatus) :=
  independenceSource36 scope (fun p => evidence p.target.identity)
    (fun p => match p.participant.identity with
      | .object actor => (evidence actor).and ((p.nominalAction.map (fun a => evidence a.identity)).getD .undetermined)
      | _ => .undetermined)
private def independenceOn36 (scope : FactStatus) (outside target : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (control : ObjectId → ObjectId → ObjectId → FactStatus) :=
  independenceSource36 scope (fun p => FactStatus.all ((p.nominalQualifications.filter (·.governor == p.target.occurrence)).map fun q => classify target p.target.identity q.member.identity))
    (fun p =>
      let foreign := (p.nominalQualifications.filter (·.governor == p.participant.occurrence)).map (·.member.identity)
      match p.participant.identity with
      | .object actor => (FactStatus.all (foreign.map (classify outside actor))).and
          ((p.nominalAction.map (fun a => control outside target a.identity)).getD .undetermined)
      | _ => .undetermined)
private def cited36 {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {selected : Selected db key}
    (c : Cursor selected) (spelling : String) : Bool := (show Option Bool from do
  let [name] := c.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let origin ← (c.resolve name).toOption
  return c.spelling == spelling && origin.origin.spelling == spelling && c.node.row.exports.isEmpty).getD false
#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `religiousFreedom) .amended2018).toOption
  let root ← (query s `religiousFreedom).toOption
  let [position] ← root.cursor.ascriptions | none
  let phrase ← position.nominal.parent?
  let (head,attached) ← phrase.nominalStructure.toOption
  let [belief] := attached | none
  return head.id == position.nominal.id && cited36 belief "宗教信仰").getD false
#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `coercionAndDiscrimination) .amended2018).toOption
  let h ← (query s `coercionAndDiscrimination.coercion).toOption
  let f ← h.cursor.predicateContentFor none |>.toOption
  let subject ← f.subject
  let members ← subject.nominalSelections.toOption
  return members.any (fun m => cited36 m.member "社会团体")).getD false
#guard beliefStatus36 .established .established == .established
#guard beliefStatus36 .established .undetermined == .undetermined

private def indicators (positive : List ObjectId) (key : ObjectId) : FactStatus :=
  if positive.contains key then .established else .negated
private def indicatorBan36 (coercing : Bool) (scope : FactStatus)
    (classified : List ObjectRef) (observed : ObjectId → FactStatus) : Option FactStatus :=
  sourceBans36 coercing scope (fun actor => FactStatus.ofBool (classified.contains actor)) fun branch =>
    match branch.predicate.identity, eventRoles36 branch with
    | some action, some (citizen, _, object) => (observed citizen).and ((observed action).and (observed object))
    | _, _ => .undetermined

#guard indicatorBan36 true .established [individual] (indicators [
  (citizen), (id36 "coercion"),
  (id36 "coercedNonbelief")]) == some .established
#guard indicatorBan36 true .established [individual] (indicators [
  (citizen), (id36 "discrimination"),
  (id36 "coercedNonbelief")]) == some .negated
#guard indicatorBan36 false .established [.object socialGroup36] (indicators [
  (citizen), (id36 "discrimination"),
  (id36 "discriminatedNonbelief")]) == some .established
#guard normalPlan36 .established .established .undetermined == .undetermined
#guard independenceFor36 .established (indicators [id36 "religiousAffair",id36 "foreignForce"]) == .negated
#guard independenceFor36 .established (fun key => if key == id36 "domination" then .undetermined else .established) == .undetermined

private def witnessActor : ObjectId := ⟨"case.actor"⟩
private def witnessTarget : ObjectId := ⟨"case.target"⟩
private def witnessActivity : ObjectId := ⟨"case.activity"⟩
private def otherActivity : ObjectId := ⟨"case.other-activity"⟩

-- Test-side observations, selected by the actual native predicate and its object.
private def protectionQueries (normal actual : FactStatus) (actualTarget : ObjectId)
    (party : ObjectId := state) (classifiedDomain : ObjectId := religion) : FactStatus × FactStatus :=
  (show Option (FactStatus × FactStatus) from do
    let db ← (History.registryFor inputs36).toOption
    let s ← (db.atEdition (article36.key `protectNormalReligiousActivities) .amended2018).toOption
    let h ← (query s `protectNormalReligiousActivities.protect).toOption
    let frame ← h.cursor.predication.toOption
    guard (frame.modality == some .duty)
    let [key] ← (frame.participationDemands witnessActivity).toOption | none
    let .participation row := key.role | none
    guard (row.target.identity == id36 "activity" && row.nominalQualifications.any (fun q => q.member.identity == id36 "normal" && q.governor == row.target.occurrence))
    let scope := FactStatus.ofBool (row.subject.identity == .object party)
    let domain := FactStatus.ofBool (row.nominalQualifications.any (fun q => q.member.identity == classifiedDomain))
    let legal := normalPlan36 scope domain normal
    let status := if .object party == row.subject.identity && actualTarget == witnessActivity then actual else FactStatus.negated
    let report ← key.participationReport legal [(key,status)]
    return (report.applicability,report.observed)).getD (.undetermined,.undetermined)
#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `protectNormalReligiousActivities) .amended2018).toOption
  let h ← (query s `protectNormalReligiousActivities.protect).toOption
  let n ← (query s `protectNormalReligiousActivities.normal).toOption
  let wrong ← (db.atEdition (article36.key `religiousFreedom) .amended2018).toOption
  -- The normality operand may itself be interpreted; it is not a complete
  -- duty or governing predicate and must not accept a whole-rule query.
  return (interpret h).toOption.isNone &&
    (interpret n).toOption.any (·.inputs == [`protectNormalReligiousActivities.normal]) &&
    n.cursor.modality.isNone && (n.cursor.predicateContentFor none).toOption.isNone &&
    (query s `religiousFreedom.beliefFreedom).toOption.isNone &&
    !validate s wrong.record.site s.record.tree.rows &&
    !validate s s.record.site wrong.record.tree.rows).getD false

-- The duty does not depend on whether protection happened, and actual
-- protection does not establish that the event falls under this duty.
private def protectionStates : List FactStatus := [.established, .negated, .undetermined]
#guard protectionStates.all (fun normal =>
  protectionStates.all (fun actual => protectionQueries normal actual witnessActivity == (normal, actual)))
#guard protectionQueries .established .established otherActivity == (.established, .negated)

-- Exact actor/occasion and source event are independent observations.
private structure AbuseCase36 where
  actor : ObjectId
  patient : ObjectId
  event : ObjectId
  deriving DecidableEq
private structure AbuseDemands36 where
  actor : FactKey AbuseCase36
  method : FactKey AbuseCase36
  conduct : FactKey AbuseCase36
  harms : List (FactKey AbuseCase36)
  plan : CompiledCondition Facts
  inputs : List (Lean.Name × FactKey AbuseCase36)
private def abuseDemand36 (event : ObjectId) : Option AbuseDemands36 := do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `prohibitReligiousAbuse) .amended2018).toOption
  let h ← (query s `prohibitReligiousAbuse.carryOut).toOption
  let frame ← (h.cursor.predicateContentFor none).toOption
  let subject ← frame.subject
  let (actor,actorQuals) ← subject.qualifiedConditionObject.toOption
  let [means] := frame.distributed | none
  let [method] ← means.conditionalPredications.toOption | none
  let k : AbuseCase36 := ⟨witnessActor,witnessTarget,event⟩
  let methodKey ← (method.observationDemand k).toOption
  let target ← frame.object
  let (action,attached) ← target.nominalStructure.toOption
  let [acl] := attached | none
  let acts ← acl.relativePredications.toOption
  let rows ← acts.mapM (fun p => (p.observationDemand k).toOption)
  let conduct ← h.cursor.actionIdentity.toOption
  guard (rows.length == 3 && acl.node.row.group == some .any && frame.modal.any (·.modality == some .prohibition) &&
    conduct == id36 "conductActivity" && (← action.objectId.toOption) == id36 "abuseActivity" && actor.identity == id36 "person")
  let actorKey : FactKey AbuseCase36 := ⟨s.record.site,subject.id,k,.qualifiedMembership witnessActor actor actorQuals⟩
  let conductKey : FactKey AbuseCase36 := ⟨s.record.site,h.id,k,.relation witnessActor conduct (← action.objectId.toOption)⟩
  let root ← (query s `prohibitReligiousAbuse).toOption
  let (plan,locations) ← root.conditionInputs.toOption
  let inputs ← locations.mapM fun input => do
    let [key] := (actorKey :: methodKey :: rows).filter (fun key => match key.role with
      | .qualifiedMembership _ category _ => category.occurrence == input.binding.id
      | .predicateObservation actual => actual.predicate.occurrence == input.binding.id
      | _ => false) | none
    return (input.name,key)
  guard (plan.inputs == inputs.map Prod.fst && inputs.length == rows.length+2)
  return ⟨actorKey,methodKey,conductKey,rows,plan,inputs⟩
private def AbuseDemands36.evaluate (d : AbuseDemands36) (facts : Observations AbuseCase36) : FactStatus :=
  ((bindConditionObservations d.plan d.inputs).evaluate facts).and (d.conduct.read facts)
private def abusePlan36 (scope : FactStatus) (read : ObjectId → FactStatus) : FactStatus := (show Option FactStatus from do
  let d ← abuseDemand36 witnessActivity
  let facts ← d.inputs.mapM fun (_,key) => do
    let status ← match key.role with
      | .qualifiedMembership _ category _ => some (read category.identity)
      | .predicateObservation row => do
        let actual ← row.predicate.identity
        if actual == id36 "harm" then do
          let [qualifier] := row.qualifications.filter (fun q => q.member.identity == citizen) | none
          some ((read actual).and (read qualifier.member.identity))
        else some (read actual)
      | _ => none
    return (key,status)
  return scope.and ((bindConditionObservations d.plan d.inputs).evaluate facts)).getD .undetermined
#guard abusePlan36 .established (indicators [id36 "person",id36 "means",id36 "harm",citizen]) == .established
#guard abusePlan36 .established (indicators [id36 "person",id36 "means",id36 "harm"]) == .negated
#guard abusePlan36 .established (indicators [id36 "person",id36 "disruption"]) == .negated
#guard History.supportedEditions.all fun edition => (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let selected ← (db.atEdition (article36.key `prohibitReligiousAbuse) edition).toOption
  let q ← (query selected `prohibitReligiousAbuse.quantified).toOption
  return q.cursor.binding.bind (·.meaning) == some (.quantifier .universal)).getD false
private def caseAbuse (meansEvent : ObjectId) := (show Option FactStatus from do
  let requested ← abuseDemand36 witnessActivity
  let recorded ← abuseDemand36 meansEvent
  let values := requested.harms.map fun key => (key,match key.role with | .predicateObservation act => FactStatus.ofBool (act.predicate.identity == some (id36 "harm") && act.qualifications.any (fun q => q.member.identity == citizen)) | _ => .undetermined)
  let methodStatus := if meansEvent == witnessActivity then requested.method.read [(recorded.method,.established)] else requested.method.read [(requested.method,.negated)]
  return requested.evaluate ([(requested.actor,.established),(requested.method,methodStatus),(requested.conduct,.established)] ++ values)).getD .undetermined
#guard (show Option Bool from do
  let keys ← actualBans36 .enacted1982 true defaultCase
  let wrongActor ← actualBans36 .enacted1982 true {defaultCase with actor := ⟨"other.actor"⟩}
  let wrongPatient ← actualBans36 .enacted1982 true {defaultCase with patient := ⟨"other.patient"⟩}
  let wrongEvent ← actualBans36 .enacted1982 true {defaultCase with event := ⟨"other.event"⟩}
  let facts := keys.map fun k => (k,FactStatus.established)
  return (wrongActor ++ wrongPatient ++ wrongEvent).all (fun k => k.read facts == .undetermined)).getD false
#guard caseAbuse witnessActivity == .established
#guard caseAbuse otherActivity == .negated
#guard independenceOn36 .established witnessActor witnessTarget
  (fun id category _ => if (id == witnessActor && category == id36 "foreignForce") || (id == witnessTarget && category == id36 "religiousGroup") then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined

open CnLaw.Syntax CnLaw.Semantics.Constitution

private def group36 (index : Index Label Bindings) (parts : List String) (conjuncts : List Nat) : Bool :=
  let chars := index.text.toList.toArray
  index.nodes.toList.any fun node =>
    (node.children.mapM fun id => index.nodes[id]?).any fun children =>
      children.map (fun child => String.ofList (chars.extract child.first child.stop).toList) == parts &&
      children.zipIdx.all (fun (child,i) => (child.row.grammar.dependency == some .conj) == conjuncts.contains i)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs36 article36 (fun site index =>
  let key := if site.source.quotation.startsWith "中华人民共和国" then `religiousFreedom else if site.source.provision.paragraph == "2" then `coercionAndDiscrimination else if site.source.quotation.startsWith "国家" then `protectNormalReligiousActivities else if site.source.provision.paragraph == "3" then `prohibitReligiousAbuse else `religiousIndependence
  match key with
  | `religiousFreedom => group36 index ["宗教信仰", "自由"] []
  | `coercionAndDiscrimination =>
    group36 index ["任何", "国家机关、社会团体和个人"] [] &&
    group36 index ["国家机关", "、", "社会团体", "和", "个人"] [2, 4] &&
    group36 index ["社会", "团体"] [] &&
    group36 index ["信仰宗教", "或者", "不信仰宗教"] [2] &&
    group36 index ["信仰宗教的公民", "和", "不信仰宗教的公民"] [2] &&
    group36 index ["不得强制公民信仰宗教或者不信仰宗教", "，", "不得歧视信仰宗教的公民和不信仰宗教的公民"] [2]
  | `protectNormalReligiousActivities => group36 index ["正常的", "宗教活动"] []
  | `prohibitReligiousAbuse =>
    group36 index ["破坏社会秩序", "、", "损害公民身体健康", "、", "妨碍国家教育制度", "的"] [2, 4] &&
    group36 index ["利用宗教", "进行", "破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动"] []
  | `religiousIndependence =>
    group36 index ["宗教团体", "和", "宗教事务"] [2] && group36 index ["不", "受", "外国势力的支配"] []
  | _ => false)).isSome

#guard protectionStates.all fun status => beliefStatus36 .established status == status
#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `religiousFreedom) .enacted1982).toOption
  let root ← (query s `religiousFreedom).toOption
  let d ← (root.locatedConditionDemands (0 : Nat) witnessTarget).toOption
  let [(_,key)] := d.demands | none
  let .qualifiedMembership _ category qualifications := key.role | none
  guard (category.identity == citizen && qualifications.any (·.member.identity == state))
  let wrong := {key with role := .qualifiedMembership witnessTarget category (qualifications.map (fun q => {q with member := {q.member with identity := ⟨"wrong country"⟩}}))}
  return d.evaluate .established [(wrong,.established)] == .undetermined).getD false

private def bans36 (role : ObjectRef) (target action choice object : ObjectId) (status : FactStatus) :=
  let typed := fun (who : ObjectId) (kind : ObjectRef) => FactStatus.ofBool
    ((who == witnessActor && kind == role) ||
     (who == witnessTarget && kind == .object citizen))
  let event := fun (actor person act branch item : ObjectId) =>
    if actor == witnessActor && person == target && act == action && branch == choice && item == object
    then status else FactStatus.undetermined
  let assess := fun coercing => sourceBans36 coercing .established (typed witnessActor) fun branch =>
    match branch.predicate.identity, eventRoles36 branch with
    | some action, some (kind, choice, object) =>
      (typed witnessTarget (.object kind)).and (event witnessActor witnessTarget action choice object)
    | _, _ => .undetermined
  (assess true, assess false)

#guard [.object stateOrgan, .object socialGroup, individual].all fun role =>
  let test := bans36 role witnessTarget
  test coercion believe coercedBelief .established == (some .established, some .undetermined) &&
  test coercion notBelieve coercedNonbelief .established == (some .established, some .undetermined) &&
  test discrimination believer discriminatedBelief .established == (some .undetermined, some .established) &&
  test discrimination nonbeliever discriminatedNonbelief .established == (some .undetermined, some .established) &&
  test discrimination believer discriminatedNonbelief .established == (some .undetermined, some .undetermined) &&
  test coercion believe coercedNonbelief .established == (some .undetermined, some .undetermined) &&
  bans36 role witnessActor coercion believe coercedBelief .established == (some .undetermined, some .undetermined) &&
  test coercion believe coercedBelief .negated == (some .undetermined, some .undetermined)

-- Real branch identity is attached to its own source occurrence. Equal
-- citizen identities do not collapse the two restrictions; changing the
-- role of an actual participant with equal printed text must be rejected.
#guard (show Option Bool from do
  let keys ← actualBans36 .enacted1982 false defaultCase
  let roles := keys.filterMap fun key => match key.role with | .participation actual => some actual | _ => none
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `coercionAndDiscrimination) .enacted1982).toOption
  let wrong := s.record.tree.rows.map fun row => if row.grammar.dependency == some .acl then {row with grammar := {row.grammar with dependency := some .obj}} else row
  let cert ← certify wrong
  return (roles.map (·.target.occurrence)).eraseDups.length == 2 && cert.index.text == s.record.tree.index.text && !validate s s.record.site wrong).getD false

#guard bans36 (.object coercionCitizen) witnessTarget coercion believe coercedBelief .established == (some .negated, some .negated)

#guard protectionQueries .established .established witnessActivity ⟨"other"⟩ == (.negated,.negated)
#guard protectionQueries .established .established witnessActivity (state) ⟨"other domain"⟩ == (.negated,.established)

private def harm36 (orderStatus educationStatus : FactStatus) := (show Option FactStatus from do
  let demand ← abuseDemand36 witnessActivity
  let rows := demand.harms
  let facts ← rows.mapM fun key => do
    let .predicateObservation evidence := key.role | none
    if evidence.predicate.identity == some (id36 "disruption") then
      guard (evidence.qualifications.any (·.member.identity == id36 "publicSocialScope"))
      return (key,orderStatus)
    else if evidence.predicate.identity == some (id36 "impedance") then
      guard (evidence.qualifications.any (·.member.identity == state) && evidence.qualifications.any (·.member.identity == id36 "educationalDomain"))
      return (key,educationStatus)
    else return (key,.negated)
  return demand.evaluate ([(demand.actor,.established),(demand.method,.established),(demand.conduct,.established)] ++ facts)).getD .undetermined
#guard protectionStates.all fun status => harm36 status .negated == status && harm36 .negated status == status

private def control36 (kind recordedTarget : ObjectId) (status : FactStatus) :=
  independenceOn36 .established witnessActor witnessTarget
    (fun id category aspect => .ofBool
      ((id == witnessActor && category == foreignForce && aspect == foreignCharacter) ||
       (id == witnessTarget && category == kind && aspect == (religion))))
    (fun actor target act =>
      if actor == witnessActor && target == recordedTarget && act == domination then status else .undetermined)

#guard [religiousGroup, religiousAffair].all fun kind =>
  control36 kind otherActivity .established == .undetermined &&
  protectionStates.all fun status => control36 kind witnessTarget status == status

-- Compare the generated rule with the source group, including unknown evidence.
#guard protectionStates.all fun a => protectionStates.all fun b => normalPlan36 .established a b == a.and b

-- The actual six selected plans are checked above. Prove the shared group
-- evaluation law for arbitrary facts, including an independent outer scope.
example (scope person means disruption harm impedance : FactStatus) :
    scope.and (CnLaw.Syntax.ConditionGrouping.all.evaluate person
      [means,CnLaw.Syntax.ConditionGrouping.any.evaluate disruption [harm,impedance]]) =
      scope.and (person.and (means.and (disruption.or (harm.or impedance)))) := by
  cases person <;> cases means <;> cases disruption <;> cases harm <;> cases impedance <;> rfl

#guard (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let s ← (db.atEdition (article36.key `religiousFreedom) .enacted1982).toOption
  let root ← (query s `religiousFreedom).toOption
  let actual ← (root.locatedConditionDemands (0 : Nat) witnessTarget).toOption
  let [(name,key)] := actual.demands | none
  let assessment ← (interpretAssessment root).toOption
  return name == `religiousFreedom.citizen &&
    actual.plan.inputs == [name] && assessment.inputs == [name] &&
    freedomIds36 .enacted1982 == some [id36 "freedomToBelieve",id36 "freedomNotToBelieve"] &&
    protectionStates.all fun status =>
      let report := assessment.evaluate (fun k => if k == name then status else .undetermined)
      actual.evaluate .established [(key,status)] == status &&
      report.status == status && report.observations == [(name,status)]).getD false
#guard History.supportedEditions.all fun edition => (independenceKeys36 edition ⟨"event"⟩).any fun keys =>
  let rows := keys.filterMap fun key => match key.role with | .participation e => some e | _ => none
  (rows.map (·.subject.identity)) == [.object (id36 "religiousGroup"),.object (id36 "religiousAffair")] && rows.all (fun row =>
    row.role == .thematic .agent && row.target.asReference == row.subject &&
    row.participant.identity == .object (id36 "foreignForce") && row.nominalAction.any (·.identity == id36 "domination") &&
    row.nominalQualifications.any (fun q => q.governor == row.target.occurrence && q.member.identity == religion) &&
    row.nominalQualifications.any (fun q => q.governor == row.participant.occurrence && q.member.identity == id36 "foreignCharacter"))
#guard History.supportedEditions.all fun edition => (show Option Bool from do
  let db ← (History.registryFor inputs36).toOption
  let source ← (db.atEdition (article36.key `coercionAndDiscrimination) edition).toOption
  let actual ← (query source `coercionAndDiscrimination.individual).toOption
  let canonical ← (actual.cursor.resolve `prohibitUndermine.personTerm).toOption
  let keys ← actualBans36 edition true defaultCase
  guard (canonical.targetKey == GeneralPrinciple.article1.key `prohibitUndermine &&
    actual.cursor.objectReference.toOption == some individual &&
    canonical.origin.objectReference.toOption == some individual && actual.cursor.objectId.toOption.isNone)
  let typed := keys.filter fun key => match key.role with
    | .participation evidence => evidence.subject.identity == individual
    | _ => false
  guard (typed.length == 2)
  let .category system category := individual | none
  return typed.all fun key =>
    match key.role with
    | .participation evidence =>
      let wrong := {key with role := .participation {evidence with subject :=
        {evidence.subject with identity := .category ⟨"wrong.system"⟩ category}}}
      let concrete := {key with role := .participation {evidence with subject :=
        {evidence.subject with identity := .object category}}}
      let wrongKind := {key with role := .participation {evidence with subject :=
        {evidence.subject with identity := .category system ⟨"wrong.kind"⟩}}}
      key.read [(wrong,.established)] == .undetermined &&
      key.read [(wrongKind,.established)] == .undetermined &&
      key.read [(concrete,.established)] == .undetermined &&
      (key.qualifiedParticipationReport .established category [(key,.established)]).any
        (·.applicability == .undetermined)
    | _ => false).getD false

CNLAW-END-TESTS -/
