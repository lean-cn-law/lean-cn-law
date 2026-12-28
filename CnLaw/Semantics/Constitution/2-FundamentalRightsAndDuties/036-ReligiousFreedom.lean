import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：宗教信仰自由

第三十六条自 1982 年以来正文未改。四款规定公民的宗教信仰自由、
不受强制和歧视、正常宗教活动的保护及其界限，以及不受外国势力支配。
「正常」「利用宗教」「支配」等是待证条件；本条不据此认定具体行为或制裁。
-/
namespace CnLaw.Semantics.Constitution.ReligiousFreedom

open CnLaw.Semantics.Constitution.PublicOrder

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.ElectoralRights
open CnLaw.Semantics.Constitution.EthnicRelations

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
    | VERB model beliefRule := religiousFreedom.freedoms  -- AI 层级原文：动词短语｜有宗教信仰自由
      | VERB "有" => model entitled : NKind := .right => { explanation := "公民具有信仰自由，不以有信仰为条件。" }
      | NOUN  -- AI 层级原文：名词短语｜宗教信仰自由
        | NOUN .adjunction use_term votingAndCandidacy.religiousBeliefTerm  -- AI 层级原文：名词短语·修饰｜宗教信仰
          | NOUN "宗教" =>
              model religion := votingAndCandidacy.religion =>
                { explanation := "复用上一条的宗教限定，作为信仰自由的范围。" }
          | NOUN "信仰" =>
              model belief := votingAndCandidacy.religiousBelief =>
                { explanation := "信仰是受保障的自由范围，不是公民资格。" }
        | NOUN "自由" =>
            model freedoms : List ObjectId :=
              [⟨"cn.constitution.art36.freedomToBelieve"⟩,
                  ⟨"cn.constitution.art36.freedomNotToBelieve"⟩] =>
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
            use_term prohibitUndermine.personTerm =>
              model individual : ObjectId := ⟨"cn.constitution.art36.individual"⟩ =>
                { explanation := "引用前文的个人类别，不移植第一条的备选管辖解释。" }
    | VERB  -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教，不得歧视信仰宗教的公民和不信仰宗教的公民
      | VERB model coercionRule  -- AI 层级原文：动词短语｜不得强制公民信仰宗教或者不信仰宗教
        | AUX "不得" .aux => model banCoercion : NKind := .prohibition => { explanation := "禁止强制两种选择。" }
        | VERB "强制" =>
            model coercion : ObjectId := ⟨"cn.constitution.art36.coercion"⟩ =>
              { explanation := "强制与歧视是两项不同的行为。" }
        | S .ccomp  -- AI 层级原文：从句｜公民信仰宗教或者不信仰宗教
          | NOUN "公民" .nsubj =>
              use_term protectListedOwnership.citizenTerm =>
                model coercionCitizen := protectListedOwnership.citizen =>
                  { explanation := "对象为公民；不得用行为证据代替公民身份。" }
          | VERB  -- AI 层级原文：动词短语｜信仰宗教或者不信仰宗教
            | VERB  -- AI 层级原文：动词短语｜信仰宗教
              | VERB "信仰" =>
                  model believe : ObjectId := ⟨"cn.constitution.art36.beliefChoice"⟩ =>
                    { explanation := "强制公民作出信仰选择。" }
              | NOUN "宗教" .obj =>
                  model coercedBelief : ObjectId := ⟨"cn.constitution.art36.coercedBelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民信仰宗教。" }
            | CCONJ "或者"
            | VERB .conj  -- AI 层级原文：动词短语｜不信仰宗教
              | ADV "不" .advmod,
                { explanation := "否定第二种被强制的选择。", value := .term coercionAndDiscrimination.notBelieve }
              | VERB "信仰" =>
                  model notBelieve : ObjectId := ⟨"cn.constitution.art36.nonbeliefChoice"⟩ =>
                    { explanation := "在否定下对应不信仰，不能与前项替换。" }
              | NOUN "宗教" .obj =>
                  model coercedNonbelief : ObjectId := ⟨"cn.constitution.art36.coercedNonbelief"⟩ =>
                    { explanation := "一项禁止分支：强制公民不信仰宗教。" }
        , { description := "任何一类主体强制公民信仰宗教或不信仰宗教均落入禁止；两向择一，不要求同时发生。" }
      | PUNCT "，"
      | VERB .conj model discriminationRule  -- AI 层级原文：动词短语｜不得歧视信仰宗教的公民和不信仰宗教的公民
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
              | ADV "不" .advmod,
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

  | S protectNormalReligiousActivities source 36 "3" model protection := NKind.duty  -- AI 层级原文：句子｜国家保护正常的宗教活动。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护义务的主体；本句不指定主管机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护正常的宗教活动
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
    model abuseBan := prohibitReligiousAbuse.banAbuse
    | NOUN condition person  -- AI 层级原文：名词短语｜任何人
      | DET "任何" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何人；不要求同一主体同时实施三类危害。" }
      | NOUN "人" =>
          model person : ObjectId := ⟨"cn.constitution.art36.person"⟩ =>
            { explanation := "义务主体为任何人，不限公民。" }
    | VERB  -- AI 层级原文：动词短语｜不得利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
      | AUX "不得" => model banAbuse : NKind := .prohibition => { explanation := "禁止利用宗教进行所列活动。" }
      | VERB  -- AI 层级原文：动词短语｜利用宗教进行破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
        | VERB .adjunction condition means  -- AI 层级原文：动词短语·修饰｜利用宗教
          | VERB "利用" =>
              model means : ObjectId := ⟨"cn.constitution.art36.means"⟩ =>
                { explanation := "同一活动须利用宗教；信仰事实本身不等于利用。" }
          | NOUN "宗教" =>
              model religion := religiousFreedom.religion =>
                { explanation := "信仰事实与用作行为手段的证据分开。" }
        | VERB "进行" =>
            model carryOut : ObjectId := ⟨"cn.constitution.art36.conductActivity"⟩ =>
              { explanation := "宗教手段要用于同一次实施的活动。" }
        | NOUN  -- AI 层级原文：名词短语｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动
          | VERB .adjunction .any  -- AI 层级原文：动词短语·修饰｜破坏社会秩序、损害公民身体健康、妨碍国家教育制度的
            | VERB  -- AI 层级原文：动词短语｜破坏社会秩序
              | VERB "破坏" =>
                  model disruption : ObjectId := ⟨"cn.constitution.art36.disruption"⟩ =>
                    { explanation := "以社会秩序为对象的危害。" }
              | NOUN  -- AI 层级原文：名词短语｜社会秩序
                | NOUN "社会" =>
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
              | NOUN  -- AI 层级原文：名词短语｜公民身体健康
                | NOUN "公民" =>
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
              | NOUN  -- AI 层级原文：名词短语｜国家教育制度
                | NOUN "国家" =>
                    model educationState := stateNature.subject =>
                      { explanation := "限定被妨碍的教育制度的国家层面。" }
                | NOUN "教育" =>
                    model education : ObjectId := ⟨"cn.constitution.art36.educationalDomain"⟩ =>
                      { explanation := "制度所属领域是教育。" }
                | NOUN "制度" =>
                    model educationalSystem : ObjectId := ⟨"cn.constitution.art36.nationalEducationSystem"⟩ =>
                      { explanation := "独立的第三类对象，需要同一活动的证据。" }
            | PART "的", { explanation := "三项危害并列修饰活动。", value := .term prohibitReligiousAbuse.activity }
          | NOUN "活动" =>
              model activity : ObjectId := ⟨"cn.constitution.art36.abuseActivity"⟩ =>
                { explanation := "同一活动须关联手段和列明危害，不把两个事件拼起来。" }
      , { description := "同一次行为须以宗教为手段，并涉及三类危害之一；不据此认定制裁。",
          formalization := fun node =>
            model abuseFor :
              (FactStatus → (ObjectId → FactStatus) → FactStatus) :=
              (fun inScope e =>
                prohibitReligiousAbuse.abuseBan.activeStatus
                  (inScope, e prohibitReligiousAbuse.person, e prohibitReligiousAbuse.means,
                    e prohibitReligiousAbuse.disruption,
                    (e prohibitReligiousAbuse.harm).and (e prohibitReligiousAbuse.affectedCitizen),
                    e prohibitReligiousAbuse.impedance)) =>
            model abuseOn :
              (FactStatus → ObjectId → ObjectId → Option ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope actor event victim classified uses runs harms injury =>
                let healthHarm := match victim with
                  | some who => (classified who prohibitReligiousAbuse.affectedCitizen).and
                      (injury event who prohibitReligiousAbuse.harm prohibitReligiousAbuse.bodyHealth)
                  | none => .undetermined
                prohibitReligiousAbuse.abuseBan.activeStatus
                  (scope.and (runs actor event prohibitReligiousAbuse.carryOut prohibitReligiousAbuse.activity),
                   classified actor prohibitReligiousAbuse.person,
                   uses actor event prohibitReligiousAbuse.means prohibitReligiousAbuse.religion,
                   harms event prohibitReligiousAbuse.disruption prohibitReligiousAbuse.publicOrder,
                   healthHarm, harms event prohibitReligiousAbuse.impedance prohibitReligiousAbuse.educationalSystem)) =>
            model abuseWithContext :
              (FactStatus → ObjectId → ObjectId → Option ObjectId → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun scope actor event victim classified uses runs order education injury =>
                abuseOn scope actor event victim classified uses runs
                  (fun id act object =>
                    if act == prohibitReligiousAbuse.disruption then
                      order id act prohibitReligiousAbuse.socialScope object
                    else if act == prohibitReligiousAbuse.impedance then
                      education id act prohibitReligiousAbuse.educationState prohibitReligiousAbuse.education object
                    else .undetermined)
                  injury) => node }
    | PUNCT "。"

  | S religiousIndependence source 36 "4"  -- AI 层级原文：句子｜宗教团体和宗教事务不受外国势力的支配。
    model independence := religiousIndependence.banControl
    | NOUN .nsubj .any  -- AI 层级原文：名词短语｜宗教团体和宗教事务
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
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜外国势力的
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.ReligiousFreedom

private def sentences := article36.reviewProjection.get.sentences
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

private def first := religiousFreedom.model.expected
#guard religiousFreedom.beliefRule.effect ==
  [⟨"cn.constitution.art36.freedomToBelieve"⟩, ⟨"cn.constitution.art36.freedomNotToBelieve"⟩]
#guard religiousFreedom.beliefRule.activeStatus (.established, (fun _ => .established)) == .established
#guard religiousFreedom.beliefRule.activeStatus (.negated, (fun _ => .established)) == .negated
#guard religiousFreedom.beliefRule.activeStatus (.established, (fun _ => .negated)) == .negated
#guard religiousFreedom.beliefRule.activeStatus (.established, (fun _ => .undetermined)) == .undetermined

-- Case inputs below are independent factual observations, not author
-- models. The legal prohibition comes from the actual selected rule; the
-- related source branches retain their own event and participant evidence.
open coercionAndDiscrimination in
private def sourceBans36 (coercing : Bool) (scope : FactStatus)
    (classify : CnLaw.Objects.ObjectId → FactStatus)
    (event : SourcePredicateFrame → SourceRelatedPredicateBranch → FactStatus) : Option FactStatus := do
  let subject : SourceConditionEvidence := ⟨fun source =>
    if source.role == .nsubj then classify source.binding.value else .undetermined⟩
  let facts : NativePredicateObservationCase := {
    party := .observed (fun _ => .established)
    scope := .established
    context := fun _ _ _ => .established
    performed := fun _ _ => .undetermined
    qualification := fun _ _ _ => .undetermined
    selector := fun _ => .dependency (if coercing then .ccomp else .obj)
    related := some (fun _ governing branches => branches.map (event governing)) }
  let result ← if coercing then
    (coercionRule.queryAt .enacted1982).bind fun query =>
      (query.normativeObservations (RuleCase.mk scope subject) facts).toOption
    else (discriminationRule.queryAt .enacted1982).bind fun query =>
      (query.normativeObservations (RuleCase.mk scope subject) facts).toOption
  let (legal, positions) := result
  let [(.prohibition, [report])] := positions | none
  guard (report.frame.predicate == some (if coercing then coercion else discrimination))
  let branches := report.complements ++ report.targets.flatMap (·.predications)
  guard (branches.length == 2 && (branches.map (·.source.predicate.headSource)).eraseDups.length == 2)
  return legal.and (FactStatus.any (branches.map (·.observation)))

open coercionAndDiscrimination in
private def eventRoles36 (branch : SourceRelatedPredicateBranch) : Option (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId) := do
  let actor ← match branch.target with
    | some target => some target.head
    | none => branch.predicate.subjectBinding?.bind (·.value)
  let act ← branch.predicate.predicate
  let [item] ← branch.predicate.membersAt? .obj | none
  return (actor, act, item)

open coercionAndDiscrimination in
private def positionalBan36 (coercing : Bool)
    (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Option FactStatus :=
  let (scope, organ, group, person, citizen, positive, negative) := facts
  sourceBans36 coercing scope
    (fun kind => if kind == stateOrgan then organ else if kind == socialGroup then group
      else if kind == individual then person else .undetermined)
    (fun _ branch => match eventRoles36 branch with
      | some (kind, action, _) => if kind == coercionCitizen then
          citizen.and (if action == (if coercing then believe else believer) then positive
            else if action == (if coercing then notBelieve else nonbeliever) then negative else .undetermined)
        else .undetermined
      | none => .undetermined)

-- Each legal edition retains both independently governed prohibitions.
open coercionAndDiscrimination in
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (coercionRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some coercion &&
    query.value.effect.positions.map (·.modality.value) == [.prohibition] &&
    (query.value.effect.positions.flatMap (·.contents)).map (·.predicate) == [some coercion] &&
    query.value.effect.governing.membersAt? .nsubj == some [stateOrgan,socialGroup,individual]) &&
  (discriminationRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some discrimination &&
    query.value.effect.positions.map (·.modality.value) == [.prohibition] &&
    query.value.effect.governing.membersAt? .nsubj == some [stateOrgan,socialGroup,individual])

#guard coercionAndDiscrimination.quantified == .universal
#guard (coercionAndDiscrimination.coercionRule.queryAt .enacted1982).any (fun q => q.value.effect.positions.map (·.modality.value) == [.prohibition])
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
#guard (coercionAndDiscrimination.discriminationRule.queryAt .enacted1982).any (fun q => q.value.effect.positions.map (·.modality.value) == [.prohibition])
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

private def thirdProtection := protectNormalReligiousActivities.model.expected
#guard protectNormalReligiousActivities.state ==
  CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject
#guard protectNormalReligiousActivities.protection.effect == .duty
#guard protectNormalReligiousActivities.protection.activeStatus (.established, .established, .established) == .established
#guard protectNormalReligiousActivities.protection.activeStatus (.established, .established, .negated) == .negated
#guard protectNormalReligiousActivities.protection.activeStatus (.established, .negated, .established) == .negated
#guard protectNormalReligiousActivities.protection.activeStatus (.established, .established, .undetermined) == .undetermined
#guard protectNormalReligiousActivities.protection.activeStatus (.negated, .established, .established) == .negated

private def thirdProhibition := prohibitReligiousAbuse.model.expected
#guard prohibitReligiousAbuse.quantified == .universal
#guard prohibitReligiousAbuse.abuseBan.effect == .prohibition
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .established, .established, .established) == .established
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .negated, .established, .negated) == .established
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .established) == .established
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .negated, .negated, .negated) == .negated
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .negated, .established, .established, .established) == .negated
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .negated, .undetermined, .negated) == .undetermined
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.negated, .established, .established, .established, .established, .established) == .negated

-- Distinguish an excluded subject from a subject whose identity is unknown.
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated) == .negated
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated) == .undetermined
#guard prohibitReligiousAbuse.abuseBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated) == .established

private def fourth := religiousIndependence.model.expected
private def independenceSource36 (scope : FactStatus)
    (targetEvidence : SourceNominalFrame → FactStatus)
    (controlEvidence : SourceNominalFrame → SourceNominalQualification → FactStatus) : FactStatus :=
  ((do
    let frame ← religiousIndependence.syntax.predicateFrameAt? ⟨[]⟩
    guard (frame.modality? == some .prohibition)
    let subject ← frame.argumentAt? .nsubj
    let object ← frame.argumentAt? .obj
    let [actual] := object.nominalFrames | none
    let [authority] := actual.directQualifications.filter (·.role == .nmod) | none
    let subjects := subject.nominalFrames
    guard (!subjects.isEmpty)
    return scope.and ((FactStatus.any (subjects.map targetEvidence)).and
      (controlEvidence actual authority))) : Option FactStatus).getD .undetermined

private def independenceFor36 (scope : FactStatus) (evidence : CnLaw.Objects.ObjectId → FactStatus) :=
  independenceSource36 scope (fun target => evidence target.head)
    (fun act authority => (evidence authority.modifier.value).and (evidence act.head))

private def independenceOn36 (scope : FactStatus) (outside target : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus)
    (control : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus) :=
  ((do
    let frame ← religiousIndependence.syntax.predicateFrameAt? ⟨[]⟩
    let arg ← frame.argumentAt? .obj
    let [actual] := arg.nominalFrames | none
    let [authority] := actual.directQualifications.filter (·.role == .nmod) | none
    let [foreign] := actual.qualifications.filter (fun edge => edge.governed == authority.modifier) | none
    return independenceSource36 scope
      (fun member => FactStatus.all (member.directQualifications.map (fun qualification =>
        classify target member.head qualification.modifier.value)))
      (fun action owner => (classify outside owner.modifier.value foreign.modifier.value).and
        (control outside target action.head))) : Option FactStatus).getD .undetermined


#guard religiousIndependence.independence.effect == .prohibition
#guard religiousIndependence.independence.activeStatus (.established, .established, .established, .established)
  == .established
#guard religiousIndependence.independence.activeStatus (.established, .established, .negated, .established)
  == .established
#guard religiousIndependence.independence.activeStatus (.established, .negated, .established, .established)
  == .established
#guard religiousIndependence.independence.activeStatus (.established, .negated, .negated, .established)
  == .negated
#guard religiousIndependence.independence.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard religiousIndependence.independence.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard religiousIndependence.independence.activeStatus (.negated, .established, .established, .established)
  == .negated

open CnLaw.Objects

#guard religiousFreedom.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "宗教信仰")
#guard coercionAndDiscrimination.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "社会团体")
#guard (religiousFreedom.beliefRule.query.evaluate
  (RuleCase.mk .established (fun key : ObjectId =>
    if key == religiousFreedom.citizen then FactStatus.established else .negated))).toOption.any
      (fun result => result.status == .established)
#guard (religiousFreedom.beliefRule.query.evaluate
  (RuleCase.mk .established (fun key : ObjectId =>
    if key == religiousFreedom.citizen then FactStatus.undetermined else .established))).toOption.any
      (fun result => result.status == .undetermined)

private def indicators (positive : List ObjectId) (key : ObjectId) : FactStatus :=
  if positive.contains key then .established else .negated
open coercionAndDiscrimination in
private def indicatorBan36 (coercing : Bool) (scope : FactStatus) (observed : ObjectId → FactStatus) : Option FactStatus :=
  sourceBans36 coercing scope observed fun governing branch =>
    match governing.predicate, eventRoles36 branch with
    | some action, some (citizen, _, object) => (observed citizen).and ((observed action).and (observed object))
    | _, _ => .undetermined

#guard indicatorBan36 true .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.coercion,
  coercionAndDiscrimination.coercedNonbelief]) == some .established
#guard indicatorBan36 true .established (indicators [coercionAndDiscrimination.individual,
  coercionAndDiscrimination.coercionCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.coercedNonbelief]) == some .negated
#guard indicatorBan36 false .established (indicators [coercionAndDiscrimination.socialGroup,
  coercionAndDiscrimination.nonreligiousCitizen, coercionAndDiscrimination.discrimination,
  coercionAndDiscrimination.discriminatedNonbelief]) == some .established
#guard (protectNormalReligiousActivities.protection.query.evaluate
  (RuleCase.mk .established (⟨fun cond =>
    if cond.binding.value == protectNormalReligiousActivities.normal then FactStatus.undetermined else .established⟩
      : SourceConditionEvidence))).toOption.any (fun result => result.status == .undetermined)
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.means,
    prohibitReligiousAbuse.harm, prohibitReligiousAbuse.affectedCitizen]) == .established
#guard thirdProhibition.abuseFor .established
  (indicators [prohibitReligiousAbuse.person, prohibitReligiousAbuse.disruption]) == .negated
#guard independenceFor36 .established
  (indicators [religiousIndependence.religiousAffair, religiousIndependence.foreignForce]) == .negated
#guard independenceFor36 .established (fun key =>
  if key == religiousIndependence.domination then .undetermined else .established) == .undetermined

private def witnessActor : ObjectId := ⟨"case.actor"⟩
private def witnessTarget : ObjectId := ⟨"case.target"⟩
private def witnessActivity : ObjectId := ⟨"case.activity"⟩
private def otherActivity : ObjectId := ⟨"case.other-activity"⟩

-- Test-side observations, selected by the actual native predicate and its object.
private def protectionQueries (normal actual : FactStatus) (actualTarget : ObjectId)
    (party : ObjectId := protectNormalReligiousActivities.state)
    (classifiedDomain : ObjectId := protectNormalReligiousActivities.religiousDomain) :
    FactStatus × FactStatus :=
  let query := protectNormalReligiousActivities.protection.query
  let frame := query.tree.predicateFrameFor? (sourceNode query.name)
  let scope := match frame.bind (·.subjectBinding?) with
    | some holder => FactStatus.ofBool (holder.value == some party)
    | none => .undetermined
  let evidence : SourceConditionEvidence := ⟨fun condition =>
      match condition.role, condition.content with
      | .amod, .atomic =>
        if condition.binding.value == protectNormalReligiousActivities.normal &&
          condition.governed.any (·.value == protectNormalReligiousActivities.activity) then normal
        else .undetermined
      | .obj, .nominal nominal =>
        FactStatus.ofBool (nominal.head == protectNormalReligiousActivities.activity &&
          nominal.qualifiers.contains classifiedDomain)
      | _, _ => .undetermined⟩
  let result := query.evaluate (⟨scope,evidence,.dependency .obj,fun frame subject object =>
      if subject.value == some party && frame.predicate == some protectNormalReligiousActivities.protect &&
        object.value == some protectNormalReligiousActivities.activity &&
        witnessActivity == actualTarget then actual else .negated⟩ : RuleParticipationCase SourceConditionEvidence)
  match result.toOption with
  | some (answer, [(_, [report])]) =>
    match report.participants with
    | [entry] => (answer.status, entry.status)
    | _ => (.undetermined,.undetermined)
  | _ => (.undetermined,.undetermined)

-- The rule's name is a structural source selection, not a caller-chosen
-- lexical action, unrelated clause, or another source reading.
#guard
  let q := protectNormalReligiousActivities.protection.query
  let evidence : SourceConditionEvidence := ⟨fun _ => .established⟩
  let facts : RuleParticipationCase SourceConditionEvidence :=
    ⟨.established,evidence,.dependency .obj,fun _ _ _ => .established⟩
  (({ q with name := ``protectNormalReligiousActivities.protect }).evaluate facts).toOption.isNone &&
  (({ q with name := ``protectNormalReligiousActivities.normal }).evaluate facts).toOption.isNone &&
  (({ q with reading := religiousFreedom.beliefRule.query.reading }).evaluate facts).toOption.isNone &&
  (({ q with name := ``religiousFreedom.beliefRule }).evaluate facts).toOption.isNone


-- The duty does not depend on whether protection happened, and actual
-- protection does not establish that the event falls under this duty.
private def protectionStates : List FactStatus := [.established, .negated, .undetermined]
#guard protectionStates.all (fun normal =>
  protectionStates.all (fun actual => protectionQueries normal actual witnessActivity == (normal, actual)))
#guard protectionQueries .established .established otherActivity == (.established, .negated)

private def caseAbuse (meansEvent : ObjectId) :=
  prohibitReligiousAbuse.abuseOn .established witnessActor witnessActivity (some witnessTarget)
    (fun who kind =>
      if (who == witnessActor && kind == prohibitReligiousAbuse.person) ||
        (who == witnessTarget && kind == prohibitReligiousAbuse.affectedCitizen)
      then .established else .negated)
    (fun who event method object =>
      if who == witnessActor && event == meansEvent && method == prohibitReligiousAbuse.means &&
        object == prohibitReligiousAbuse.religion then .established else .negated)
    (fun who event act kind => if who == witnessActor && event == witnessActivity &&
      act == prohibitReligiousAbuse.carryOut && kind == prohibitReligiousAbuse.activity then .established else .negated)
    (fun _ _ _ => .negated)
    (fun event who act object => if event == witnessActivity && who == witnessTarget &&
      act == prohibitReligiousAbuse.harm && object == prohibitReligiousAbuse.bodyHealth then .established else .negated)
#guard caseAbuse witnessActivity == .established
#guard caseAbuse otherActivity == .negated
#guard independenceOn36 .established witnessActor witnessTarget
  (fun id kind _ => if (id == witnessActor && kind == religiousIndependence.foreignForce) ||
    (id == witnessTarget && kind == religiousIndependence.religiousGroup) then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined

open CnLaw.Syntax CnLaw.Semantics.Constitution

private def group36 (row : SentenceProjection) (parts : List String) (conjuncts : List Nat) :=
  row.tree.subtrees.any fun t =>
    t.children.map (String.join ∘ Tree.tokens) == parts &&
    t.children.zipIdx.all fun (child, i) =>
      (child.value.cat.dependency == some .conj) == conjuncts.contains i

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `religiousFreedom => group36 row ["宗教信仰", "自由"] []
  | `coercionAndDiscrimination =>
    group36 row ["任何", "国家机关、社会团体和个人"] [] &&
    group36 row ["国家机关", "、", "社会团体", "和", "个人"] [2, 4] &&
    group36 row ["社会", "团体"] [] &&
    group36 row ["信仰宗教", "或者", "不信仰宗教"] [2] &&
    group36 row ["信仰宗教的公民", "和", "不信仰宗教的公民"] [2] &&
    group36 row ["不得强制公民信仰宗教或者不信仰宗教", "，", "不得歧视信仰宗教的公民和不信仰宗教的公民"] [2]
  | `protectNormalReligiousActivities => group36 row ["正常的", "宗教活动"] []
  | `prohibitReligiousAbuse =>
    group36 row ["破坏社会秩序", "、", "损害公民身体健康", "、", "妨碍国家教育制度", "的"] [2, 4] &&
    group36 row ["利用宗教", "进行", "破坏社会秩序、损害公民身体健康、妨碍国家教育制度的活动"] []
  | `religiousIndependence =>
    group36 row ["宗教团体", "和", "宗教事务"] [2] && group36 row ["不", "受", "外国势力的支配"] []
  | _ => false

#guard protectionStates.all fun status =>
  (religiousFreedom.beliefRule.query.evaluate (RuleCase.mk .established
    (⟨witnessTarget,fun _ _ => .undetermined,fun person kind country =>
      if person == witnessTarget && country == GeneralPrinciple.stateNature.subject &&
        kind == PrivateProperty.protectListedOwnership.citizen then status else .undetermined⟩
      : QualifiedNominalEvidence))).toOption.any
    (fun result => result.status == status) && religiousFreedom.entitled == .right
#guard
  (religiousFreedom.beliefRule.query.evaluate (RuleCase.mk .established
    (⟨witnessTarget,fun _ _ => .undetermined,fun person kind country =>
      if person == witnessTarget && country == ⟨"wrong country"⟩ &&
        kind == PrivateProperty.protectListedOwnership.citizen then .established else .undetermined⟩
      : QualifiedNominalEvidence))).toOption.any
    (fun result => result.status == .undetermined)


open coercionAndDiscrimination in
private def bans36 (role target action choice object : ObjectId) (status : FactStatus) :=
  let typed := fun (who kind : ObjectId) => FactStatus.ofBool
    ((who == witnessActor && kind == role) ||
     (who == witnessTarget && kind == PrivateProperty.protectListedOwnership.citizen))
  let event := fun (actor person act branch item : ObjectId) =>
    if actor == witnessActor && person == target && act == action && branch == choice && item == object
    then status else FactStatus.undetermined
  let assess := fun coercing => sourceBans36 coercing .established (typed witnessActor) fun governing branch =>
    match governing.predicate, eventRoles36 branch with
    | some action, some (kind, choice, object) =>
      (typed witnessTarget kind).and (event witnessActor witnessTarget action choice object)
    | _, _ => .undetermined
  (assess true, assess false)

open coercionAndDiscrimination in
#guard [stateOrgan, socialGroup, individual].all fun role =>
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
open coercionAndDiscrimination in
#guard (discriminationRule.queryAt .enacted1982).any fun query =>
  (query.value.effect.governing.argumentAt? .obj).any (fun argument =>
    argument.nominalFrames.length == 2 &&
    (argument.nominalFrames.map (·.headBinding.source)).eraseDups.length == 2) &&
  (let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .obj else node
   query.tree.components.map (·.text) == wrong.components.map (·.text) &&
     ({query with tree := wrong, originCertificate := none}.validatedNormativeFrame .established
       (⟨fun _ => .established⟩ : SourceConditionEvidence)).toOption.isNone)

open coercionAndDiscrimination in
#guard bans36 coercionCitizen witnessTarget coercion believe coercedBelief .established == (some .negated, some .negated)

#guard protectionQueries .established .established witnessActivity ⟨"other"⟩ == (.negated,.negated)
#guard protectionQueries .established .established witnessActivity protectNormalReligiousActivities.state ⟨"other domain"⟩ == (.negated,.established)

open prohibitReligiousAbuse in
private def harm36 (orderStatus educationStatus : FactStatus) :=
  abuseWithContext .established witnessActor witnessActivity (some witnessTarget)
    (fun who kind => .ofBool (who == witnessActor && kind == person))
    (fun who id act item => .ofBool (who == witnessActor && id == witnessActivity &&
      act == means && item == religiousFreedom.religion))
    (fun who id act item => .ofBool (who == witnessActor && id == witnessActivity &&
      act == carryOut && item == activity))
    (fun id act domain item =>
      if id == witnessActivity && act == disruption && domain == socialScope &&
        item == PublicOrder.maintainPublicOrder.order then orderStatus else .undetermined)
    (fun id act state domain item =>
      if id == witnessActivity && act == impedance && state == GeneralPrinciple.stateNature.subject &&
        domain == education && item == educationalSystem then educationStatus else .undetermined)
    (fun _ _ _ _ => .negated)
#guard protectionStates.all fun status =>
  harm36 status .negated == status && harm36 .negated status == status

open religiousIndependence in
private def control36 (kind recordedTarget : ObjectId) (status : FactStatus) :=
  independenceOn36 .established witnessActor witnessTarget
    (fun id category aspect => .ofBool
      ((id == witnessActor && category == foreignForce && aspect == foreignCharacter) ||
       (id == witnessTarget && category == kind && aspect == religiousFreedom.religion)))
    (fun actor target act =>
      if actor == witnessActor && target == recordedTarget && act == domination then status else .undetermined)

open religiousIndependence in
#guard [religiousGroup, religiousAffair].all fun kind =>
  control36 kind otherActivity .established == .undetermined &&
  protectionStates.all fun status => control36 kind witnessTarget status == status

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (protectNormalReligiousActivities.syntax.fieldOccurrence? ``protectNormalReligiousActivities.protection).any fun (_, part) =>
  part.value.cat.conditionGrouping.getD .all == .all &&
  (ClauseTree.compileTuple part `normal [`activity]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b =>
      protectNormalReligiousActivities.protection.activeStatus (.established, a, b) ==
        plan.evaluate (a, b)

open CnLaw.Syntax CnLaw.Organization in
#guard (prohibitReligiousAbuse.syntax.fieldOccurrence? ``prohibitReligiousAbuse.abuseBan).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `person [`means, `disruption, `harm, `impedance]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
    states.all fun d => states.all fun e =>
      let expected := a.and (b.and (c.or (d.or e)))
      plan.evaluate (a, b, c, d, e) == expected &&
        prohibitReligiousAbuse.abuseBan.activeStatus (.established, a, b, c, d, e) == expected

open CnLaw.Syntax CnLaw.Organization in
#guard (religiousIndependence.syntax.fieldOccurrence? ``religiousIndependence.independence).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `religiousGroup [`religiousAffair, `domination]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
      let expected := (a.or b).and c
      plan.evaluate (a, b, c) == expected &&
        religiousIndependence.independence.activeStatus (.established, a, b, c) == expected
-- Kernel reduction must also work at the default budget across all 243 cases.
example (scope person means disruption harm impedance : FactStatus) :
    prohibitReligiousAbuse.abuseBan.applies (scope, person, means, disruption, harm, impedance) =
      scope.and (person.and (means.and (disruption.or (harm.or impedance)))) := by
  cases person <;> cases means <;> cases disruption <;> cases harm <;> cases impedance <;> rfl

namespace TreeQueryRegression
open CnLaw.Objects CnLaw.Syntax
private def model := (⟨religiousFreedom.model.reading, religiousFreedom.beliefRule⟩ : LegalModel _)
private abbrev Actual := RulePair.Rule (FactStatus × (ObjectId → FactStatus)) (List ObjectId) FactStatus
private def field : LegalModel.ClauseField Actual Actual :=
  ⟨``religiousFreedom.beliefRule, id⟩
private def canonicalQuery (scope : FactStatus) (facts : ObjectId → FactStatus) :=
  religiousFreedom.syntax.queryRule model field scope facts
open Lean in
run_cmd do
  let info ← getConstInfo ``canonicalQuery
  let mut body := info.value?.get!
  while body.isLambda do body := body.bindingBody!
  unless body.getAppArgs.back!.getAppFn.constName? == some ``Option.some do
    throwError "the canonical query still checks applicability twice"
#guard [FactStatus.established, .negated, .undetermined].all fun citizenship =>
  let facts := fun _ => citizenship
  (canonicalQuery .established facts).toOption.any fun answer =>
    answer.status == citizenship && answer.observations == [(`citizen, citizenship)] &&
    answer.candidate.expected == religiousFreedom.freedoms
end TreeQueryRegression

#guard article36.retainedEditions.all fun edition =>
  ((article36.nativeSourcesAt edition).filter
    (fun source => source.reading.source.provision.paragraph == "4")).any fun source =>
    (source.predicateFrames?).any fun frames => frames.any fun frame =>
      frame.modality? == some .prohibition &&
      frame.membersAt? .nsubj == some [religiousIndependence.religiousGroup,religiousIndependence.religiousAffair] &&
      (frame.argumentAt? .obj).any fun arg => arg.nominalFrames.any fun action =>
        action.head == religiousIndependence.domination &&
        action.directQualifications.any (fun edge => edge.modifier.value == religiousIndependence.foreignForce)
CNLAW-END-TESTS -/
