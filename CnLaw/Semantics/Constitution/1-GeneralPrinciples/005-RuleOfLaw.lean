import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：法治、宪法遵守与责任

1999 年新增首款，旧四款只顺移。宪法约束的对象、违反后的追究，以及个案职权、
程序和处分分别判断；不从原则、禁止或追究要求直接推出处罚权限。
-/
namespace CnLaw.Semantics.Constitution.RuleOfLaw

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article5
  retained_from .enacted1982
  where
  | S ruleOfLawState source 5 "1" retained_from .amended1999
    model stateTasks : (List (ObjectRelation Bool (ObjectId ⊕ ObjectId) ObjectId)) :=
      ([(ruleOfLawState.implementation, ruleOfLawState.governing),
        (ruleOfLawState.building, ruleOfLawState.target)].map fun (action, goal) =>
          ⟨fun isState => if isState then .inl ruleOfLawState.state else .inr goal, action⟩)
    -- AI 层级原文：句子｜中华人民共和国实行依法治国，建设社会主义法治国家。
    | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state =>
        { explanation := "复用第一条的同一国家；两项谓语均归属于该主体。" }
    | VERB  -- AI 层级原文：动词短语｜实行依法治国，建设社会主义法治国家
      | VERB  -- AI 层级原文：动词短语｜实行依法治国
        | VERB "实行" =>
            model implementation : ObjectId := ⟨"cn.constitution.art5.implementRuleOfLaw"⟩ =>
              { explanation := "把国家与依法治国的治理原则相连，不授予特定机关一项新职权。" }
        | VERB export_term lawBasedGovernanceTerm  -- AI 层级原文：动词短语｜依法治国
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依法
            | ADP "依" =>
                model byLaw : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  PropertyAttribution.mk =>
                    { explanation := "把法作为治国的依据，不修饰后面的建设目标。" }
            | NOUN "法" =>
                model basis : ObjectId := ⟨"cn.constitution.art5.governanceLegalBasis"⟩ =>
                  { explanation := "「依法」限定治国；本款未列举具体法律、机关权限或实施程序。" }
          | VERB  -- AI 层级原文：动词短语｜治国
            | VERB "治" =>
                model governs : ObjectId := ⟨"cn.constitution.art5.governUnderLaw"⟩ =>
                  { explanation := "治理对象为本句国家；治理方式由「依法」另行限定。" }
            | NOUN "国" =>
                model governedState := ruleOfLawState.state =>
                  { explanation := "治国的对象与句首同属本款所指的国家，非其他国家。" }
          , { description := "「依法」修饰治国；整个「依法治国」是国家实行的治理原则。"
              formalization := fun node =>
                model governing := ruleOfLawState.governs =>
                model governanceBasis : (PropertyAttribution ObjectId ObjectId) :=
                  (ruleOfLawState.byLaw governing ruleOfLawState.basis) =>
                model governedObject : (PropertyAttribution ObjectId ObjectId) :=
                  ⟨governing, ruleOfLawState.governedState⟩ => node }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜建设社会主义法治国家
        | VERB "建设" =>
            model building : ObjectId := ⟨"cn.constitution.art5.buildRuleOfLawState"⟩ =>
              { explanation := "建设的对象是后接的国家形态；不把目标当作某一时点已经达成。" }
        | NOUN export_term socialistRuleOfLawStateTerm  -- AI 层级原文：名词短语｜社会主义法治国家
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as socialist =>
                { explanation := "复用第一条的社会主义术语；不额外推定法治目标已实现。" }
          | NOUN  -- AI 层级原文：名词短语｜法治国家
            | NOUN "法治" =>
                model aimKind : ObjectId := ⟨"cn.constitution.art5.ruleOfLawStateKind"⟩ =>
                  { explanation := "限定建设目标的法治性质，不等同于目标已经实现。" }
            | NOUN "国家" =>
                model stateAim : ObjectId := ⟨"cn.constitution.art5.socialistRuleOfLawState"⟩ =>
                  { explanation := "国家形态是建设目标，不是现成登记的另一国家。" }
          , { description := "整个短语是建设目标，不是另登记一个现实国家。"
              formalization := fun node =>
                model target := ruleOfLawState.stateAim =>
                model goalCharacter : (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  ⟨target, (ruleOfLawState.socialist, ruleOfLawState.aimKind)⟩ => node }
      , { description := "两个谓语共享同一国家主体，但分别指向治理原则与建设目标。"
          formalization := fun node =>
            model principle : NKind := .purpose => node }
    | PUNCT "。"

  | S legalUnity source 5 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家维护社会主义法制的统一和尊严。
      source 5 "2" retained_from .amended1999
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是维护义务的主体；本句未授予具体机关处置职权。" }
    | VERB model maintenanceTargets :
      (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId)) NKind)) :=
      ((legalUnity.coordinate legalUnity.unity legalUnity.dignity).map fun quality =>
        ⟨fun isState => if isState then .inl legalUnity.state
          else .inr (legalUnity.ofSystem legalUnity.system quality), legalUnity.modality⟩)
      -- AI 层级原文：动词短语｜维护社会主义法制的统一和尊严
      | VERB "维护" =>
          model modality : NKind := .duty =>
            { explanation := "本句要求维护，不把这项义务缩成单一程序或处罚。" }
      | NOUN  -- AI 层级原文：名词短语｜社会主义法制的统一和尊严
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义法制的
          | NOUN export_term socialistLegalSystemTerm  -- AI 层级原文：名词短语｜社会主义法制
            | NOUN "社会主义" =>
                use_term stateNature.socialismTerm as socialist =>
                  { explanation := "复用社会主义术语；这里修饰法制而非国家目标。" }
            | NOUN "法制" =>
                model institutionalSystem : ObjectId := ⟨"cn.constitution.art5.socialistLegalSystem"⟩ =>
                  { explanation := "被维护的是制度；它的统一和尊严分别作为关系对象。" }
            , { description := "统一和尊严都是社会主义法制的性质；不与「社会主义法治国家」混同。"
                formalization := fun node =>
                  model system := legalUnity.institutionalSystem =>
                  model systemCharacter : (PropertyAttribution ObjectId ObjectId) :=
                    ⟨system, legalUnity.socialist⟩ => node }
          | PART "的" =>
              model ofSystem : (ObjectId → ObjectId → ObjectId × ObjectId) :=
                Prod.mk =>
                  { explanation := "把两项性质分别归于同一个法制。" }
        | NOUN  -- AI 层级原文：名词短语｜统一和尊严
          | NOUN "统一" =>
              model unity : ObjectId := ⟨"cn.constitution.art5.legalSystemUnity"⟩ =>
                { explanation := "义务涵盖法制统一；本句不直接给出裁决规范冲突的程序。" }
          | CCONJ "和" =>
              model coordinate : (ObjectId → ObjectId → List ObjectId) :=
                (fun l r => [l, r]) =>
                  { explanation := "统一和尊严都受维护。" }
          | NOUN "尊严" .conj =>
              model dignity : ObjectId := ⟨"cn.constitution.art5.legalSystemDignity"⟩ =>
                { explanation := "法制尊严与统一是两个并列的维护对象。" }
      , { description := "国家维护的是同一个法制的两项性质；不从本句推出个案处置程序。" }
    | PUNCT "。"

  | S constitutionalSupremacy source 5 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切法律、行政法规和地方性法规都不得同宪法相抵触。
      source 5 "3" retained_from .amended1999
    model rule := constitutionalSupremacy.modality
    | NOUN  -- AI 层级原文：名词短语｜一切法律、行政法规和地方性法规
      | DET "一切" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "与后面的「都」相应，三种规范都逐一受约束。" }
      | NOUN .any collect instruments condition  -- AI 层级原文：名词短语｜法律、行政法规和地方性法规
        | NOUN "法律" export_term nationalLawTerm =>
            model nationalLaw : ObjectId := ⟨"cn.constitution.art5.nationalLaw"⟩ =>
              { explanation := "这里与行政法规、地方性法规并列，区别于条文中较宽泛的「法律」用法。" }
        | PUNCT "、"
        | NOUN .conj condition adminHead export_term administrativeRegulationTerm  -- AI 层级原文：名词短语｜行政法规
          | NOUN "行政" =>
              model administrativeScope : ObjectId := ⟨"cn.constitution.art5.administrativeScope"⟩ =>
                { explanation := "行政性质限定这里的法规类别；不是对所有行政文件的判断。" }
          | NOUN "法规" =>
              model adminHead : ObjectId := ⟨"cn.constitution.art5.administrativeRegulation"⟩ =>
                { explanation := "中心词采用本短语限定的法规类别，不把两类法规混用。" }
          , { description := "本款列出的一类规范，不自动纳入部门规章。"
              formalization := fun node =>
                model administrativeRegulation := constitutionalSupremacy.adminHead => node }
        | CCONJ "和" =>
            model regulations := legalUnity.coordinate =>
                { explanation := "列明行政法规和地方性法规两类，均受不得抵触的约束。" }
        | NOUN .conj condition localHead export_term localRegulationTerm  -- AI 层级原文：名词短语｜地方性法规
          | ADJ "地方性" =>
              model localScope : ObjectId := ⟨"cn.constitution.art5.localScope"⟩ =>
                { explanation := "地方性限定这里的法规类别；不据此推定每一时点的制发机关。" }
          | NOUN "法规" =>
              model localHead : ObjectId := ⟨"cn.constitution.art5.localRegulation"⟩ =>
                { explanation := "中心词采用本短语限定的法规类别，不把两类法规混用。" }
          , { description := "这里只列规范类别，不向早期版本回填现行制发主体。"
              formalization := fun node =>
                model localRegulation := constitutionalSupremacy.localHead => node }
    | VERB condition conflict  -- AI 层级原文：动词短语｜都不得同宪法相抵触
      | ADV "都" =>
          model each : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "分别覆盖原句列出的每一类规范，不要求三类同时成立。" }
      | AUX "不得" =>
          model modality : NKind := .prohibition =>
            { explanation := "三类规范都不得抵触宪法；本句不直接裁判撤销或无效的程序和后果。" }
      | VERB  -- AI 层级原文：动词短语｜同宪法相抵触
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同宪法
          | ADP "同" =>
              model against : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                PropertyAttribution.mk =>
                  { explanation := "引出抵触的比较基准，指向宪法。" }
          | NOUN "宪法" export_term constitutionTerm =>
              model constitution : ObjectId := ⟨"cn.constitution.art5.constitution"⟩ =>
                { explanation := "抵触关系的比较基准；适用的具体版本仍以法源核对为准。" }
        | ADV "相" =>
            model checkConflict : ((ObjectId → ObjectId → FactStatus) → PropertyAttribution ObjectId ObjectId → FactStatus) :=
              (fun test link => test link.subject link.property) =>
                { explanation := "依指定基准核对抵触关系，不倒推宪法违反下位法。" }
        | VERB "抵触" =>
            model conflict : ObjectId := ⟨"cn.constitution.art5.constitutionalConflict"⟩ =>
              { explanation := "是否抵触是需要独立证据的关系，不从规范类型本身推导。" }
      , { description := "同一候选规范的类型、适用范围与抵触事实都须先核对。",
          formalization := fun node =>
            model conflictStatus :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force classified conflicts =>
                if constitutionalSupremacy.quantified == .universal &&
                   constitutionalSupremacy.each == .universal &&
                   constitutionalSupremacy.modality == .prohibition then
                  rule.activeStatus
                    (force,
                      classified,
                      constitutionalSupremacy.checkConflict conflicts
                        (constitutionalSupremacy.against constitutionalSupremacy.constitution
                          constitutionalSupremacy.conflict))
                else .undetermined) =>
            model regulationForQualifier : (ObjectId → Option ObjectId) :=
              (fun qualifier =>
                if qualifier == constitutionalSupremacy.administrativeScope then
                  some constitutionalSupremacy.administrativeRegulation
                else if qualifier == constitutionalSupremacy.localScope then
                  some constitutionalSupremacy.localRegulation
                else none) =>
            model conflictForRegulatoryQualifier :
              (FactStatus → ObjectId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → FactStatus) → Option FactStatus) :=
              (fun force qualifier classified conflicts =>
                (regulationForQualifier qualifier).map fun kind =>
                  conflictStatus force (fun candidate =>
                    if candidate == kind then classified kind else .negated) conflicts) => node }
    | PUNCT "。"

  | S complianceDuty source 5 "3" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切国家机关和武装力量、各政党和各社会团体、各企业事业组织都必须遵守宪法和法律。
      source 5 "4" retained_from .amended1999
    | NOUN  -- AI 层级原文：名词短语｜一切国家机关和武装力量、各政党和各社会团体、各企业事业组织
      | NOUN  -- AI 层级原文：名词短语｜一切国家机关和武装力量
        | DET "一切" =>
            model publicScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "覆盖并列的国家机关和武装力量。" }
        | NOUN export_term stateAuthorityTerm  -- AI 层级原文：名词短语｜国家机关
          | NOUN "国家" =>
              model organState := stateNature.subject =>
                { explanation := "限定所说国家机关所属国家，不从国家身份倒推出机关。" }
          | NOUN "机关" =>
              model stateOrganHead : ObjectId := ⟨"cn.constitution.art5.stateOrgans"⟩ =>
                { explanation := "中心词指该类机关；是否属于这类仍须核证。" }
          , { description := "「国家机关」是列举中的一类主体，不等同于某一具名机关。"
              formalization := fun node =>
                model stateOrgans := complianceDuty.stateOrganHead =>
                model stateOrganClassFor : (ObjectId → Option ObjectId) :=
                  (fun country => if country == complianceDuty.organState then some stateOrgans else none) => node }
        | CCONJ "和" =>
            model publicBodies : (CnLaw.LegalModel.ScopeQuantifier → ObjectId → ObjectId → List (CnLaw.LegalModel.ScopeQuantifier × ObjectId)) :=
              (fun q a b => [(q, a), (q, b)]) =>
                { explanation := "国家机关、武装力量共享一切的范围。" }
        | NOUN "武装力量" .conj export_term armedForcesTerm =>
            model armedForces : ObjectId := ⟨"cn.constitution.art5.armedForces"⟩ =>
              { explanation := "与国家机关并列，服从遵守义务的联系不等于机构身份相同。" }
      | PUNCT "、"
      | NOUN .conj  -- AI 层级原文：名词短语｜各政党和各社会团体
        | NOUN  -- AI 层级原文：名词短语｜各政党
          | DET "各" =>
              model partyScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一约束各政党。" }
          | NOUN "政党" =>
              model parties : ObjectId := ⟨"cn.constitution.art5.politicalParties"⟩ =>
                { explanation := "政党类别，不缩成具体单一政党。" }
        | CCONJ "和" =>
            model civilBodies : ((CnLaw.LegalModel.ScopeQuantifier × ObjectId) →
                  (CnLaw.LegalModel.ScopeQuantifier × ObjectId) → List (CnLaw.LegalModel.ScopeQuantifier × ObjectId)) :=
              (fun a b => [a, b]) =>
                { explanation := "政党和社会团体保留各自的量词。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜各社会团体
          | DET "各" =>
              model associationScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一约束各社会团体。" }
          | NOUN "社会团体" export_term socialAssociationsTerm =>
              model associations : ObjectId := ⟨"cn.constitution.art5.socialAssociations"⟩ =>
                { explanation := "另一并列主体，本句未给出登记识别标准。" }
      | PUNCT "、"
      | NOUN .conj  -- AI 层级原文：名词短语｜各企业事业组织
        | DET "各" =>
            model unitScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "企业组织、事业组织共享这个范围。" }
        | NOUN  -- AI 层级原文：名词短语｜企业事业组织
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜企业事业
            | NOUN "企业" =>
                model enterpriseKind : ObjectId := ⟨"cn.constitution.art5.enterpriseOrganization"⟩ =>
                  { explanation := "企业分支修饰组织，不加国有条件。" }
            | NOUN "事业" .conj =>
                model institutionKind : ObjectId := ⟨"cn.constitution.art5.institutionOrganization"⟩ =>
                  { explanation := "事业分支同样修饰组织，不要求同时是企业。" }
          | NOUN "组织" =>
              model unitsHead : ObjectId := ⟨"cn.constitution.art5.enterpriseAndInstitutionOrganizations"⟩ =>
                { explanation := "是企业与事业共用的中心词，不把所有组织都纳入。" }
          , { description := "「企业事业」共享「组织」，保留原文分组；不推断分类已经穷尽。"
              formalization := fun node =>
                model units := complianceDuty.unitsHead =>
                model unitConstituent :
                  (ObjectId → Option ObjectId) :=
                  (fun kind => if kind == complianceDuty.enterpriseKind || kind == complianceDuty.institutionKind
                    then some units else none) => node }
    | VERB  -- AI 层级原文：动词短语｜都必须遵守宪法和法律
      | ADV "都" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖列明主体，不要求同一主体同时属于所有类别。" }
      | AUX "必须" =>
          model modality : NKind := .duty =>
            { explanation := "规定规范遵守义务，不授予个案职权。" }
      | VERB "遵守" =>
          model compliance : ObjectId := ⟨"cn.constitution.art5.complyWithLaw"⟩ =>
            { explanation := "对象为后接的宪法和法律。" }
      | NOUN  -- AI 层级原文：名词短语｜宪法和法律
        | NOUN "宪法" =>
            use_term constitutionalSupremacy.constitutionTerm as constitution =>
              { explanation := "复用前句的宪法术语；这里是遵守义务的对象之一。" }
        | CCONJ "和" =>
            model sources := legalUnity.coordinate =>
                { explanation := "每类主体分别遵守宪法和法律。" }
        | NOUN "法律" .conj =>
            model laws : ObjectId := ⟨"cn.constitution.art5.complianceLaws"⟩ =>
              { explanation := "此处作为遵守义务的对象，不按前款并列中的类型解释自动缩限。" }
      , { description := "所列主体类别满足其一即可；遵守对象包括宪法和法律，不把法律缩成前款的规范类型。"
          formalization := fun node =>
            model complianceFor :
              (FactStatus → (ObjectId → FactStatus) →
                Option (List (PropertyAttribution ObjectId (ObjectId × NKind)))) :=
              (fun force belongs =>
                let cases := complianceDuty.publicBodies complianceDuty.publicScope
                    complianceDuty.stateOrgans complianceDuty.armedForces ++
                  complianceDuty.civilBodies (complianceDuty.partyScope, complianceDuty.parties)
                    (complianceDuty.associationScope, complianceDuty.associations) ++
                  [(complianceDuty.unitScope, complianceDuty.units)]
                let listed := cases.foldl (fun status (scope, category) =>
                  status.or (if scope == .universal then belongs category else .undetermined))
                  FactStatus.negated
                if complianceDuty.quantified != .universal || complianceDuty.modality != .duty then none
                else
                  match force.and listed with
                  | .undetermined => none
                  | .negated => some []
                  | .established =>
                    some ((complianceDuty.sources complianceDuty.constitution complianceDuty.laws).map fun source =>
                      ⟨source, (complianceDuty.compliance, complianceDuty.modality)⟩)) =>
            model complianceForSubject :
              (FactStatus → ObjectId → (ObjectId → Option (ObjectId × FactStatus)) →
                Option (List (PropertyAttribution ObjectId (ObjectId × NKind)))) :=
              (fun force actor evidence =>
                complianceFor force fun category =>
                  match evidence category with
                  | some (witness, status) => if witness == actor then status else .undetermined
                  | none => .undetermined) =>
            -- 只问指定的企业或事业分支能否给出义务。空列表只排除该分支，
            -- 不能代替同一主体的总体结论；总体查询用 complianceForSubject。
            model complianceForUnit :
              (FactStatus → ObjectId → FactStatus →
                Option (List (PropertyAttribution ObjectId (ObjectId × NKind)))) :=
              (fun force kind establishedKind =>
                match complianceDuty.unitConstituent kind with
                | some category =>
                    complianceFor force fun candidate =>
                      if candidate == category then establishedKind else .negated
                | none => none) => node }
    | PUNCT "。"

  | S accountability source 5 "3" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切违反宪法和法律的行为，必须予以追究。
      source 5 "4" retained_from .amended1999
    | NOUN  -- AI 层级原文：名词短语｜一切违反宪法和法律的行为
      | DET "一切" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖符合条件的行为，不仅限于前句列举的主体。" }
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜违反宪法和法律的
        | VERB "违反" =>
            model violation : ObjectId := ⟨"cn.constitution.art5.violatesApplicableLaw"⟩ =>
              { explanation := "是否违反需对同一行为和适用的具体法源另行核查。" }
        | NOUN .any model rule := accountability.modality  -- AI 层级原文：名词短语｜宪法和法律
          | NOUN "宪法" =>
              use_term constitutionalSupremacy.constitutionTerm as constitution =>
                { explanation := "违反所涉法源之一。" }
          | CCONJ "和" =>
              model violationSources : (ObjectId → ObjectId → ObjectId × ObjectId) :=
                Prod.mk =>
                  { explanation := "并列两项守法依据，任一违反事实须落在同一行为上。" }
          | NOUN "法律" .conj =>
              model laws := complianceDuty.laws =>
                { explanation := "与宪法并列，针对各自适用规范核查违规事实，不要求同一行为同时违反两者。" }
        | PART "的" =>
            model qualifiesConduct : ((ObjectId → ObjectId → Bool) → ObjectId → ObjectId × FactStatus → FactStatus) :=
              (fun same act evidence => if same act evidence.1 then evidence.2 else .undetermined) =>
                { explanation := "把违反事实限定到待判断的行为，其他行为的证据不代入。" }
      | NOUN "行为" =>
          model matchesConduct : (ObjectId → ObjectId → Bool) := (· == ·) =>
            { explanation := "触发义务的违规证据必须属于本次判断的同一行为，不能用别的行为代替。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜必须予以追究
      | AUX "必须" =>
          model modality : NKind := .duty =>
            { explanation := "规定追究要求，不推定个案责任已经成立。" }
      | VERB  -- AI 层级原文：动词短语｜予以追究
        | VERB "予以" =>
            model actOnEstablished : (FactStatus → NKind → ObjectId → Option (NKind × ObjectId)) :=
              (fun found norm action => if found == .established then some (norm, action) else none) =>
                { explanation := "把已证违规触发的要求落实到「追究」这个动作，不推定已经追究。" }
        | VERB "追究" =>
            model pursuit : ObjectId := ⟨"cn.constitution.art5.pursueAccountability"⟩ =>
              { explanation := "追究是规范所要求的动作，责任性质、程序和执行主体须另核。" }
        , { description := "确立追究要求；本句不指定何种责任、处罚、程序或执行机关。"
            formalization := fun node =>
              model accountabilityAction := accountability.pursuit => node }
      , { description := "在法源适用且同一行为的违规事实确立时触发追究义务。",
          formalization := fun node =>
            model accountabilityStatus :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force check =>
                if accountability.quantified == .universal && accountability.modality == .duty then
                  let (constitution, laws) := accountability.violationSources
                    accountability.constitution accountability.laws
                  accountability.rule.activeStatus (force, check constitution accountability.violation,
                    check laws accountability.violation)
                else .undetermined) =>
            model accountabilityOutcome :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                FactStatus × Option (NKind × ObjectId)) :=
              (fun force check =>
                let status := accountabilityStatus force check
                (status, accountability.actOnEstablished status accountability.modality
                  accountability.accountabilityAction)) =>
            model accountabilityOutcomeFor :
              (FactStatus → ObjectId → (ObjectId → ObjectId → Option (ObjectId × FactStatus)) →
                FactStatus × Option (NKind × ObjectId)) :=
              (fun force conduct check =>
                accountabilityOutcome force fun law relation =>
                  match check law relation with
                  | some evidence =>
                      accountability.qualifiesConduct accountability.matchesConduct conduct evidence
                  | none => .undetermined) => node }
    | PUNCT "。"

  | S noPrivilege source 5 "4" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜任何组织或者个人都不得有超越宪法和法律的特权。
      source 5 "5" retained_from .amended1999
    model rule := noPrivilege.modality
    | NOUN  -- AI 层级原文：名词短语｜任何组织或者个人
      | DET "任何" =>
          model subjects : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "组织和个人均不预先排除，具体主体类型另核。" }
      | NOUN .any model eligible  -- AI 层级原文：名词短语｜组织或者个人
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model organization : ObjectId := ⟨"cn.constitution.art5.organizations"⟩ =>
                { explanation := "复用主体类别的术语标识，不从第一条自动采用某个限缩解释。" }
        | CCONJ "或者", { explanation := "组织或个人任一类别成立即可。", value := .term noPrivilege.eligible.combinePair }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model person : ObjectId := ⟨"cn.constitution.art5.persons"⟩ =>
                { explanation := "主体可属于个人分支，不要求同时是组织。" }
    | VERB condition privilege  -- AI 层级原文：动词短语｜都不得有超越宪法和法律的特权
      | ADV "都" =>
          model each : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "把禁令分别加在两类主体上，不要求主体既是人又是组织。" }
      | AUX "不得" =>
          model modality : NKind := .prohibition =>
            { explanation := "禁止持有超越宪法与法律的特权；不直接生成处罚或程序。" }
      | VERB "有" =>
          model possession : ObjectId := ⟨"cn.constitution.art5.holdsPrivilege"⟩ =>
            { explanation := "表明主体与所称特权的持有关系，不禁止普通的依法权限。" }
      | NOUN  -- AI 层级原文：名词短语｜超越宪法和法律的特权
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜超越宪法和法律的
          | VERB "超越" =>
              model exceeds : ObjectId := ⟨"cn.constitution.art5.exceedsConstitutionAndLaws"⟩ =>
                { explanation := "只核特权是否超越这一规范边界，不把字面优惠当成已证。" }
          | NOUN  -- AI 层级原文：名词短语｜宪法和法律
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "宪法是这里的规范边界之一。" }
            | CCONJ "和" =>
                model boundaries := complianceDuty.sources =>
                    { explanation := "分别保留宪法和法律作为规范边界。" }
            | NOUN "法律" .conj =>
                model laws := complianceDuty.laws =>
                  { explanation := "与宪法并列，不借用前款并列中的狭义法律类型。" }
          | PART "的" =>
              model restrictedPrivilege : (ObjectId → ObjectId → List ObjectId → PropertyAttribution ObjectId (ObjectId × List ObjectId)) :=
                (fun obj rel laws => ⟨obj, (rel, laws)⟩) =>
                  { explanation := "只有所持特权超越所列规范边界，才属于本句的禁止对象。" }
        | NOUN "特权" =>
            model privilege : ObjectId := ⟨"cn.constitution.art5.extraLegalPrivilege"⟩ =>
              { explanation := "禁令指超越宪法和法律的特权，不把任何依法设定的权限或豁免都视为违法。" }
      , { description := "任一主体分支均适用；具体权利须先有证据证明超越了宪法和法律。",
          formalization := fun node =>
            model privilegeStatus :
              (FactStatus → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → List ObjectId → FactStatus) → FactStatus) :=
              (fun force subject violates =>
                if noPrivilege.subjects == .universal && noPrivilege.each == .universal &&
                   noPrivilege.modality == .prohibition then
                  let target := noPrivilege.restrictedPrivilege noPrivilege.privilege noPrivilege.exceeds
                    (noPrivilege.boundaries noPrivilege.constitution noPrivilege.laws)
                  noPrivilege.rule.activeStatus (force, subject noPrivilege.organization, subject noPrivilege.person,
                    violates noPrivilege.possession target.subject target.property.1 target.property.2)
                else .undetermined) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RuleOfLaw

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

namespace CnLaw.ConstitutionArticle5Checks
open CnLaw CnLaw.LegalModel CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw

#guard
  [("1982-12-04", "3"), ("1988-04-12", "3"),
   ("1993-03-29", "3"), ("1999-03-15", "4"),
   ("2004-03-14", "4"), ("2018-03-11", "4")].all fun (edition, paragraph) =>
    let citing := { complianceDuty.model.reading.source with provision.edition := edition }
    (complianceDuty.lawsRef.resolve? citing).any fun use =>
      use.value == complianceDuty.laws && use.target.provision.edition == edition &&
        use.target.provision.paragraph == paragraph
#guard (complianceDuty.lawsRef.resolve?
    { complianceDuty.model.reading.source with provision.edition := "unregistered" }).isNone

#guard (ruleOfLawStateHistory.ruleAt? .amended1993).isNone
#guard (ruleOfLawStateHistory.ruleAt? .amended1999).any (·.reading.source.provision.paragraph == "1")
#guard (legalUnity.modelAt .enacted1982).any (·.reading.source.provision.paragraph == "1")
#guard (legalUnity.modelAt .amended2018).any (·.reading.source.provision.paragraph == "2")
#guard
  let targets edition := (legalUnity.modelAt edition).map fun m =>
    m.expected.maintenanceTargets.map (·.participants false)
  let expected := some [.inr (legalUnity.system, legalUnity.unity),
    .inr (legalUnity.system, legalUnity.dignity)]
  targets .enacted1982 == expected && targets .amended2018 == expected
private def exactAddresses (edition : String) :=
  (article5.reviewProjection.sentences.filter (·.source.provision.edition == edition)).map
    (·.source.provision.paragraph)

#guard exactAddresses "1982-12-04" == ["1", "2", "3", "3", "4"]
#guard exactAddresses "1993-03-29" == ["1", "2", "3", "3", "4"]
#guard exactAddresses "1999-03-15" == ["1", "2", "3", "4", "4", "5"]
#guard exactAddresses "2018-03-11" == ["1", "2", "3", "4", "4", "5"]
#guard article5.reviewProjection.sentences.length == 33
#guard article5.reviewProjection.sentences.all fun row =>
  String.join row.tree.tokens == row.source.quotation


#guard constitutionalSupremacy.model.expected.rule.activeStatus
  (.established, (fun _ => .established), .established) == .established
#guard constitutionalSupremacy.model.expected.rule.activeStatus
  (.established, (fun _ => .undetermined), .established) == .undetermined
#guard constitutionalSupremacy.model.expected.rule.activeStatus
  (.established, (fun _ => .established), .negated) == .negated
example : complianceDuty.stateAuthorityTerm.exportedModel.value =
    complianceDuty.stateOrganClassFor := rfl
#guard complianceDuty.stateOrganClassFor complianceDuty.organState == some complianceDuty.stateOrgans
#guard complianceDuty.stateOrganClassFor ⟨"unrelated-state"⟩ == none
#guard [complianceDuty.enterpriseKind, complianceDuty.institutionKind].all (fun kind =>
  (complianceDuty.complianceForUnit .established kind .established).any (fun duties => duties.length == 2))
#guard (complianceDuty.complianceForUnit .established complianceDuty.enterpriseKind .undetermined).isNone
#guard (complianceDuty.complianceForUnit .established ⟨"unlisted-organization"⟩ .established).isNone

#guard accountability.violationSources accountability.constitution accountability.laws ==
  (accountability.constitution, accountability.laws)
#guard noPrivilege.boundaries noPrivilege.constitution noPrivilege.laws ==
  [noPrivilege.constitution, noPrivilege.laws]
#guard accountability.model.expected.rule.activeStatus
  (.established, .established, .negated) == .established
#guard accountability.model.expected.rule.activeStatus
  (.established, .negated, .established) == .established
#guard match accountability.model.expected.rule.conclusion (.established, .negated, .established) with
  | .ok .duty => true
  | _ => false
#guard noPrivilege.model.expected.rule.activeStatus
  (.established, .negated, .established, .established) == .established
#guard noPrivilege.model.expected.rule.activeStatus
  (.established, .established, .negated, .undetermined) == .undetermined
#guard noPrivilege.model.expected.rule.activeStatus
  (.established, .negated, .negated, .established) == .negated
#guard complianceDuty.constitution == constitutionalSupremacy.constitution
#guard complianceDuty.laws != constitutionalSupremacy.nationalLaw

#guard ruleOfLawState.stateTasks.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl ruleOfLawState.state, .inr ruleOfLawState.governing, ruleOfLawState.implementation),
   (.inl ruleOfLawState.state, .inr ruleOfLawState.target, ruleOfLawState.building)]
#guard ruleOfLawState.governanceBasis.subject == ruleOfLawState.governing
#guard ruleOfLawState.governanceBasis.property == ruleOfLawState.basis
#guard ruleOfLawState.goalCharacter.subject == ruleOfLawState.target
#guard ruleOfLawState.goalCharacter.property == (ruleOfLawState.socialist, ruleOfLawState.aimKind)
#guard constitutionalSupremacy.conflictForRegulatoryQualifier .established
  constitutionalSupremacy.localScope (fun key =>
    if key == constitutionalSupremacy.administrativeRegulation then .established else .negated)
  (fun _ _ => .established) == some .negated
#guard constitutionalSupremacy.conflictForRegulatoryQualifier .established
  constitutionalSupremacy.administrativeScope (fun _ => .established) (fun _ _ => .undetermined) ==
    some .undetermined
#guard constitutionalSupremacy.regulationForQualifier ⟨"unsupported-regulation-qualifier"⟩ == none
#guard legalUnity.maintenanceTargets.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl legalUnity.state, .inr (legalUnity.system, legalUnity.unity), .duty),
   (.inl legalUnity.state, .inr (legalUnity.system, legalUnity.dignity), .duty)]
#guard ((ruleOfLawState.termEntries.filter (·.declaresTerm)).flatMap
  (fun entry => (entry.fixedSources.getD [entry.source]).map (·.provision.edition))).eraseDups ==
    ["1999-03-15", "2004-03-14", "2018-03-11"]
#guard (constitutionalSupremacy.termEntries.filter (·.declaresTerm)).any
  (fun r => r.spelling == "地方性法规" && r.source.provision.paragraph == "3")

#guard [constitutionalSupremacy.nationalLaw, constitutionalSupremacy.administrativeRegulation,
  constitutionalSupremacy.localRegulation].all fun kind =>
    constitutionalSupremacy.conflictStatus .established
      (fun id => if id == kind then .established else .negated)
      (fun instrument relation =>
        if instrument == constitutionalSupremacy.constitution &&
           relation == constitutionalSupremacy.conflict then .established else .undetermined)
      == .established
#guard constitutionalSupremacy.conflictStatus .established
  (fun id => if id == constitutionalSupremacy.localRegulation then .established else .negated)
  (fun _ _ => .undetermined) == .undetermined
#guard constitutionalSupremacy.conflictStatus .established
  (fun _ => .negated) (fun _ _ => .established) == .negated

#guard [complianceDuty.stateOrgans, complianceDuty.armedForces, complianceDuty.parties,
  complianceDuty.associations, complianceDuty.units].all fun category =>
    (complianceDuty.complianceFor .established
      (fun key => if key == category then .established else .negated)).any
        (fun duties => duties.map (·.subject) == [complianceDuty.constitution, complianceDuty.laws] &&
          duties.all (fun d => d.property == (complianceDuty.compliance, .duty)))
#guard (complianceDuty.complianceFor .established
  (fun key => if key == complianceDuty.associations then .undetermined else .negated)).isNone
#guard (complianceDuty.complianceFor .established (fun _ => .negated)).any List.isEmpty

#guard [accountability.constitution, accountability.laws].all fun source =>
  accountability.accountabilityStatus .established (fun law relation =>
    if law == source && relation == accountability.violation then .established else .negated)
      == .established
#guard accountability.accountabilityStatus .established
  (fun law _ => if law == accountability.constitution then .undetermined else .negated) == .undetermined
#guard accountability.accountabilityOutcome .established
  (fun law _ => if law == accountability.laws then .established else .negated) ==
    (.established, some (.duty, accountability.accountabilityAction))
#guard accountability.accountabilityOutcome .established (fun _ _ => .undetermined) ==
    (.undetermined, none)
#guard accountability.accountabilityOutcomeFor .established ⟨"this-conduct"⟩ (fun law _ =>
  if law == accountability.laws then some (⟨"this-conduct"⟩, .established)
  else some (⟨"this-conduct"⟩, .negated)) ==
  (.established, some (.duty, accountability.accountabilityAction))
#guard accountability.accountabilityOutcomeFor .established ⟨"this-conduct"⟩ (fun law _ =>
  if law == accountability.laws then some (⟨"different-conduct"⟩, .established)
  else some (⟨"this-conduct"⟩, .negated)) == (.undetermined, none)


#guard [noPrivilege.organization, noPrivilege.person].all fun actor =>
  noPrivilege.privilegeStatus .established
    (fun category => if category == actor then .established else .negated)
    (fun holding object exceeds sources =>
      if holding == noPrivilege.possession && object == noPrivilege.privilege &&
         exceeds == noPrivilege.exceeds && sources == [noPrivilege.constitution, noPrivilege.laws]
      then .established else .undetermined) == .established
#guard noPrivilege.privilegeStatus .established
  (fun category => if category == noPrivilege.person then .established else .negated)
  (fun _ _ _ _ => .undetermined) == .undetermined
#guard noPrivilege.privilegeStatus .established
  (fun _ => .negated) (fun _ _ _ _ => .established) == .negated

#guard exactAddresses "1988-04-12" == ["1", "2", "3", "3", "4"]
#guard exactAddresses "2004-03-14" == ["1", "2", "3", "4", "4", "5"]
#guard [Edition.enacted1982, .amended1988, .amended1993].all fun e =>
  (ruleOfLawStateHistory.ruleAt? e).isNone
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  (ruleOfLawStateHistory.ruleAt? e).any (·.reading.source.provision.paragraph == "1")

private def key (s : String) : ObjectId := ⟨"cn.constitution.art5." ++ s⟩

#guard ruleOfLawState.governedObject.subject == key "governUnderLaw" &&
  ruleOfLawState.governedObject.property == ⟨"cn-prc"⟩
#guard legalUnity.systemCharacter.subject == key "socialistLegalSystem" &&
  legalUnity.systemCharacter.property == GeneralPrinciple.stateNature.ideology
#guard legalUnity.maintenanceTargets.map (fun r => r.participants false) ==
  [.inr (key "socialistLegalSystem", key "legalSystemUnity"),
   .inr (key "socialistLegalSystem", key "legalSystemDignity")]

private def subjectDuties (witness : ObjectId) (category : String) (status : Organization.FactStatus) :=
  complianceDuty.complianceForSubject .established ⟨"actor"⟩ fun id =>
    if id == key category then some (witness, status) else some (⟨"actor"⟩, .negated)

#guard ["stateOrgans", "armedForces", "politicalParties", "socialAssociations",
  "enterpriseAndInstitutionOrganizations"].all fun category =>
    (subjectDuties ⟨"actor"⟩ category .established).any (fun duties =>
      duties.map (fun r => (r.subject, r.property)) ==
        [key "constitution", key "complianceLaws"].map fun law =>
          (law, key "complyWithLaw", NKind.duty)) &&
    (subjectDuties ⟨"other"⟩ category .established).isNone &&
    (subjectDuties ⟨"actor"⟩ category .negated).any List.isEmpty &&
    (subjectDuties ⟨"actor"⟩ category .undetermined).isNone
#guard (complianceDuty.complianceForSubject .established ⟨"actor"⟩ (fun _ => none)).isNone
#guard constitutionalSupremacy.conflictStatus .established (fun _ => .established)
  (fun instrument _ => if instrument == key "nationalLaw" then .established else .negated) == .negated
#guard noPrivilege.privilegeStatus .established (fun _ => .established)
  (fun _ _ _ sources => if sources == [key "constitution", key "nationalLaw"] then .established
    else .undetermined) == .undetermined

private def statuses : List Organization.FactStatus := [.established, .negated, .undetermined]

-- Hold the underlying facts fixed and vary only the applicability of this article.
#guard statuses.all fun force =>
  let conflict := constitutionalSupremacy.conflictStatus force
    (fun k => if k == constitutionalSupremacy.localRegulation then .established else .negated)
    (fun _ _ => .established)
  let (status, consequence) := accountability.accountabilityOutcomeFor force ⟨"this-conduct"⟩
    (fun law _ => some (⟨"this-conduct"⟩,
      if law == accountability.constitution then .established else .negated))
  let privilege := noPrivilege.privilegeStatus force
    (fun k => if k == noPrivilege.organization then .established else .negated)
    (fun _ _ _ _ => .established)
  conflict == force && status == force && privilege == force &&
    consequence == (if force == .established then some (.duty, accountability.accountabilityAction) else none)

-- All 3⁶ combinations of applicability and five independent membership facts.
#guard statuses.all fun force => statuses.all fun organs => statuses.all fun military =>
  statuses.all fun parties => statuses.all fun associations => statuses.all fun units =>
    let facts := [("stateOrgans", organs), ("armedForces", military), ("politicalParties", parties),
      ("socialAssociations", associations), ("enterpriseAndInstitutionOrganizations", units)]
    let actual := complianceDuty.complianceForSubject force ⟨"actor"⟩ fun category =>
      (facts.find? fun row => key row.1 == category).map fun row => (⟨"actor"⟩, row.2)
    if force == .negated || facts.all (·.2 == .negated) then actual.any List.isEmpty
    else if force == .established && facts.any (·.2 == .established) then
      actual.any fun duties => duties.map (fun r => (r.subject, r.property)) ==
        [key "constitution", key "complianceLaws"].map fun law =>
          (law, key "complyWithLaw", NKind.duty)
    else actual.isNone

-- A rejected enterprise route says nothing about the institution route.
-- The other four categories are explicitly negative in this example.
#guard [complianceDuty.enterpriseKind, complianceDuty.institutionKind].all fun branch =>
  statuses.all fun force => statuses.all fun proof =>
    let actual := complianceDuty.complianceForUnit force branch proof
    if force == .negated || proof == .negated then actual.any List.isEmpty
    else if force == .established && proof == .established then
      actual.any fun duties => duties.map (·.subject) == [key "constitution", key "complianceLaws"]
    else actual.isNone

#guard (statuses.map fun institution =>
  (complianceDuty.complianceForSubject .established ⟨"actor"⟩ fun category =>
    some (⟨"actor"⟩, if category == key "enterpriseAndInstitutionOrganizations"
      then Organization.FactStatus.negated.or institution else .negated)).map List.length) ==
  [some 2, some 0, none]


-- Independently read the condition operands in source order.
open CnLaw.Organization in
#guard (accountability.syntax.fieldOccurrence? ``accountability.rule).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .any &&
  (ClauseTree.compilePredicates part).toOption.any fun plan =>
    plan.inputs == [`constitution, `laws] &&
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun x => states.all fun y =>
      let read := fun k => if k == accountability.constitution then x else if k == accountability.laws then y else .undetermined
      plan.evaluate (read, fun _ => .undetermined) ==
        accountability.rule.activeStatus (.established, x, y)

open CnLaw.Syntax CnLaw.Organization in
#guard (noPrivilege.syntax.fieldOccurrence? ``noPrivilege.rule).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `organization [`person, `privilege]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
      let expected := (a.or b).and c
      plan.evaluate (a, b, c) == expected &&
        noPrivilege.rule.activeStatus (.established, a, b, c) == expected

-- Each matching type is sufficient. Contradiction remains a separate fact.
open constitutionalSupremacy in
#guard instruments == [nationalLaw, administrativeRegulation, localRegulation]
open constitutionalSupremacy in
#guard statuses.all fun force => statuses.all fun law => statuses.all fun admin =>
  statuses.all fun localRule => statuses.all fun clash =>
    let classify := fun key =>
      if key == nationalLaw then law else if key == administrativeRegulation then admin
      else if key == localRegulation then localRule else .undetermined
    let expected := force.and (((law.or admin).or localRule).and clash)
    constitutionalSupremacy.rule.activeStatus (force, classify, clash) == expected &&
      conflictStatus force classify (fun _ _ => clash) == expected

end CnLaw.ConstitutionArticle5Checks
CNLAW-END-TESTS -/
