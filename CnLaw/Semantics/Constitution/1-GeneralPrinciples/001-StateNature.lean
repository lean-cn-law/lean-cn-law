import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Competition
import CnLaw.Semantics.Constitution.EditionRegistry

namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Objects

/-! ## 第1条：国家性质、根本制度与禁止破坏

第一款说明中华人民共和国的国家性质，并区分工人阶级领导、工农联盟基础
与人民民主专政之间的修饰关系。第二款分别说明社会主义制度的根本地位、
中国共产党领导的特征和不得破坏社会主义制度。末句复用前文的制度解释；
句法备选和解释分歧均留在各自节点，不从条文本身推出个案事实或处罚。
-/

private def socialismReadings : Syntax.Static.Readings :=
  ⟨[`article1SocialismGeneral, `article1SocialismAtDate, `article1SocialismFromFirst],
    some `article1SocialismFromFirst⟩


/- AI：本条的形式化、解释说明和证明由 OpenAI Dot 改写；词节点上的引文仍为法条原文。 -/
formalized_article article1
  retained_from .enacted1982
  where
  | S stateNature source 1 "1"
    -- AI 层级原文：句子｜中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。
    | PROPN "中华人民共和国" export_term prcTerm =>
        model subject : ObjectId := ⟨"cn-prc"⟩ =>
          { explanation := "本节点定义条文所指的国家对象，并保留既有标识。"
            scopeFacets := [⟨"主体", "只标识所指国家，不认定成立日期、组织类别或权限。"⟩] }
    | VERB  -- AI 层级原文：动词短语｜是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家
      | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "把中华人民共和国归为国家；后续短语限定这里的「社会主义」。"
            scopeFacets := [⟨"述谓", "这是国家归类，不是对象等同，也不授予职权。"⟩] }
      | NOUN
        -- AI 层级原文：名词短语｜工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家
        , { description := "「社会主义国家」指由前述社会主义性质限定的国家。" }
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义
          , { description := "整个制度短语先修饰社会主义。" }
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜工人阶级领导的、以工农联盟为基础的人民民主专政的
            , { description := "带有两项限定的人民民主专政，经「的」修饰社会主义。"
                syntaxCandidates := [{ key := some `directStateQualifier, fromTargets := [`socialismTerm], target := `stateTerm, reason := "本款采用与「的」相邻的「社会主义」为修饰对象。此候选不参与法律推理。" }] }
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜工人阶级领导的、以工农联盟为基础的人民民主专政
              | S .acl  -- AI 层级原文：从句｜工人阶级领导的、以工农联盟为基础的
                , { description := "前两项限定人民民主专政。"
                    syntaxCandidates := [{
                      key := some `threeQualifiersOfState
                      modifiers := [[`leadershipPhrase], [`foundationPhrase],
                        [`peoplesDemocraticDictatorshipTerm, `politicalSystem]]
                      fromTargets := [`peoplesDemocraticDictatorshipTerm,`peoplesDemocraticDictatorshipTerm,`socialismTerm]
                      target := `stateTerm
                      reason := "第二、三项之间没有同样的分隔，故前两项成组更自然。" ++
                        "这不是排除候选的规则；候选尚不参与法律推理。" }] }
                  | S as leadershipRef  -- AI 层级原文：从句｜工人阶级领导的
                    | NOUN .nsubj export_term workerClassTerm
                      model workers : ObjectId := ⟨"cn.constitution.workerClass"⟩
                      -- AI 层级原文：名词短语｜工人阶级
                      , { description := "「工人阶级」作为整体属于社会阶级类别；本款未规定成员认定标准。" }
                      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜工人
                        , { description := "「工人」限定「阶级」的词义；本条并未规定个案成员资格。" }
                        | NOUN "工" =>
                            model workerStatus : ObjectId := ⟨"cn.constitution.art1.worker"⟩ =>
                                { explanation := "给出工人身份的限定，不仅凭该字断言任何人的身份。" }
                        | NOUN "人" =>
                            model workerPersonKind := CnLaw.Objects.RelationClaims.Category.personRef =>
                                { explanation := "指人的通用类别，不据本款认定工人阶级成员。" }
                      | NOUN "阶级" =>
                          model workerClassHead := CnLaw.Objects.RelationClaims.Category.socialClassRef =>
                            { explanation := "是社会阶级类别；「工人」限定它，不凭词形认定成员。" }
                    | VERB "领导" export_term workerLeadershipTerm =>
                        model leading : ObjectId := ⟨"cn.constitution.art1.workerLeadership"⟩ =>
                          { explanation := "在本款定义工人阶级领导这一动作；具体关系和适用时点按本款核对。"
                            scopeFacets := [⟨"动作范围", "限于工人阶级的领导，不直接认定某机关或个人有具体权限。"⟩] }
                    | PART "的"
                        , { explanation := "把工人阶级领导接到人民民主专政。"
                            scopeFacets := [⟨"修饰范围", "直接限定「人民民主专政」；整个制度短语再修饰「社会主义」。"⟩] }
                    , { description := "由「工人」限定「阶级」，「领导」及其后的「的」把领导关系接到人民民主专政。"
                        syntaxRef := some `leadershipPhrase }
                  | PUNCT "、"
                      , { explanation := "标记同一并列组；此处已识别的成员是领导性质和基础性质。"
                          scopeFacets := [⟨"并列范围", "顿号标记分隔，不表示两项互为条件。"⟩] }
                  | S .conj as foundationRef  -- AI 层级原文：从句｜以工农联盟为基础的
                    | ADP "以"
                        , { explanation := "引出「以……为基础」的关系，后接作为基础的对象。"
                            scopeFacets := [⟨"关系起点", "仅在「以……为基础」结构中引出作为基础的工农联盟。"⟩] }
                    | NOUN .obl export_term workerPeasantAllianceTerm
                      model alliance : ObjectId := ⟨"cn.constitution.workerPeasantAlliance"⟩
                      -- AI 层级原文：名词短语｜工农联盟
                      , { description := "「工农联盟」是独立的联盟对象；工农限定构成方向，不据此确认成员资格、实际参加或排除其他参与者。" }
                      | NOUN as allianceConstituentLabels  -- AI 层级原文：名词短语｜工农
                        , { description := "「工」与「农」在词内并列，不能据此认定任何具体成员。" }
                        | NOUN "工" => model allianceWorkers := stateNature.workerStatus =>
                          { explanation := "指工人，复用「工人阶级」中的同一个时变身份。"
                            scopeFacets := [⟨"身份范围", "用于识别同一时点的工人候选，不直接认定联盟成员。"⟩] }
                        | NOUN "农" .conj =>
                            model peasantStatus : ObjectId := ⟨"cn.constitution.art1.peasant"⟩ =>
                                { explanation := "指农民，复用时变个人身份；本款不规定具体认定标准。"
                                  scopeFacets := [⟨"身份范围", "用于识别同一时点的农民候选，不直接认定联盟成员。"⟩] }
                      | NOUN "联盟" =>
                          model allianceHead : ObjectId := ⟨"cn.constitution.workerPeasantAlliance"⟩ =>
                            { explanation := "联盟为中心词；工农限定其构成方向，不认定个案成员。" }
                    | VERB "为" []
                        , { explanation := "与「以」配对，连接工农联盟和基础限定。"
                            scopeFacets := [⟨"关系连接", "把工农联盟接到基础限定，不是独立的等同判断。"⟩] }
                    | NOUN "基础" =>
                        model foundationRelation : ObjectId := ⟨"cn.constitution.art1.foundation"⟩ =>
                          { explanation := "限定工农联盟与人民民主专政的基础关系；按时点读取本款解释。"
                            relationSlot := .identity
                            scopeFacets := [⟨"限定范围", "记录工农联盟是该政治制度的基础，不等于第二款所说的根本制度地位。"⟩] }
                    | PART "的"
                        , { explanation := "把工农联盟为基础接到人民民主专政。"
                            scopeFacets := [⟨"修饰范围", "直接限定人民民主专政，不凭此确定任何人的参与。"⟩] }
                    , { description := "「以……为基础」以工农联盟为宾语，整个短语限定人民民主专政。"
                        syntaxRef := some `foundationPhrase }
              | NOUN "人民民主专政" export_term peoplesDemocraticDictatorshipTerm =>
                    model regime : ObjectId := ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩ =>
                    { explanation := "对象类别是政治制度。"
                      scopeFacets := [⟨"概念范围", "指人民民主专政这一政治制度，不从词项推出具体机关权限。"⟩,
                        ⟨"构词", "整个用语作名词；「专政」可有动作义，但本句不把「民主」定为其方式状语。"⟩] }
            | PART "的",
                  { explanation := "把带有两项限定的人民民主专政接到「社会主义」。"
                    syntaxRef := some `politicalSystem
                    scopeFacets := [⟨"修饰范围", "直接修饰「社会主义」，不凭此节点单独认定国家的制度。"⟩] }
          | NOUN "社会主义" export_term socialismTerm =>
                  model ideology : ObjectId := ⟨"cn.constitution.socialism"⟩ =>
                    { explanation := "引用同一个社会主义概念；本款用前面的制度短语限定它。"
                      value := .temporalConcept ideology
                      scopeFacets := [⟨"概念范围", "在这里说明国家的社会主义性质；其具体含义按时点和法源核对。"⟩,
                        ⟨"计数与指称", "别处可用「这种社会主义」区分主义类型。本处用它说明国家性质，原文没在数主义，也不据此断定有多少项制度。"⟩] }
        | NOUN "国家" export_term stateTerm =>
            model category : ObjectRef := (.organizationType ⟨"state"⟩) =>
              { explanation := "「国家」是本款归类关系的类别端，不是另一个组织。"
                scopeFacets :=
                  [⟨"类别范围",
                    "本款只给该组织作明文归类；国家类别的含义可依法源和时点区分，本款不是其他组织的认定标准，也不判断国际承认。"⟩] }
    | PUNCT "。"

  | S fundamentalSystem source 1 "2"  -- AI 层级原文：句子｜社会主义制度是中华人民共和国的根本制度。
    | NOUN export_term socialistSystemTerm  -- AI 层级原文：名词短语｜社会主义制度
      | NOUN "社会主义" =>
          use_term stateNature.socialismTerm as socialismInterpretations =>
              { explanation := "本款未另选时沿用第一款的限定；另有一般读法与 2018 年语境读法。"
                interpretations := socialismReadings
                value := .temporalConcept stateNature.ideology
                scopeFacets := [⟨"含义", "用同一个具体制度核对不同社会主义读法的结果。"⟩] }
      | NOUN "制度" =>
          model classification : ObjectId := ⟨"cn.constitution.socialistSystem"⟩
              =>
              { explanation := "具体制度是否符合条件，由「社会主义制度」短语的解释按时点核查。"
                scopeFacets := [⟨"概念范围", "此处保留归类条件；是否符合，要对具体对象核对。"⟩] }
      , { description := "「制度」提供待归类的对象；本短语继承「社会主义」的读法，不另选一次。"
          scope := [
            ("计数与指称", "原文没有指定制度项数；2018 年语境读法还须核对相应时点实际实行的制度。")]
          inheritInterpretations := socialismInterpretations }
    | VERB  -- AI 层级原文：动词短语｜是中华人民共和国的根本制度
      , { description := "述部把同一个制度对象的归类和它相对于中华人民共和国的根本地位联系起来。" }
      | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "针对同一个制度对象和同一个时点，核对所选解释的判断与根本地位记录是否一致。"
            scopeFacets := [⟨"述谓", "两边核对同一个制度对象，不把两个名词短语建成集合。"⟩] }
      | NOUN  -- AI 层级原文：名词短语｜中华人民共和国的根本制度
        , { description := "右侧所指是中华人民共和国的根本制度，不是一般的制度类别。" }
        | PROPN .adjunction  -- AI 层级原文：专名短语·修饰｜中华人民共和国的
          | PROPN "中华人民共和国" =>
              use_term stateNature.prcTerm as owner =>
                { explanation := "复用第一款定义的同一国家对象。"
                  scopeFacets := [⟨"主体", "只标识相对于谁判断根本制度。"⟩] }
          | PART "的"
            , { explanation := "以中华人民共和国为参照，判断具体制度是否具有根本地位。"
                scopeFacets := [⟨"归属", "「的」只确定参照对象，不在此处判定哪个制度具有根本地位。"⟩] }
        | NOUN export_term fundamentalSystemTerm  -- AI 层级原文：名词短语｜根本制度
          | ADJ "根本" =>
              model role : ObjectId := ⟨"cn.constitution.fundamental"⟩ =>
                  { explanation := "「根本」限定制度相对于中华人民共和国的地位，按查询时点核对。"

                    scopeFacets := [⟨"限定范围", "本节点不规定哪些制度属于社会主义；该判断由左侧短语给出。"⟩] }
          | NOUN "制度"
            , { explanation := "核对具体制度对象相对于中华人民共和国的根本地位；原文未给项数。"
                scopeFacets := [⟨"地位范围", "「制度」本身不说明哪个制度具有根本地位，也不说明制度项数。"⟩] }
          , { description := "「根本制度」是按时点读取的制度地位。"
              scope := [("计数与指称", "原文没有指定项数。右侧核对同一制度对象在该时点的根本地位，不从词形推断数量。")] }
    | PUNCT "。"

  | S partyLeadership source 1 "2" inserted_from .amended2018
    model feature
    -- AI 层级原文：句子｜中国共产党领导是中国特色社会主义最本质的特征。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中国共产党领导
      | PROPN "中国共产党" .nsubj export_term cpcTerm =>
          model party : ObjectId := ⟨"cn-cpc"⟩ =>
            { relationSlot := .participant ⟨"role.actor"⟩
              explanation := "本节点定义本句所指的中国共产党组织对象，并保留既有标识。"
              scopeFacets := [⟨"主体", "只标识所指组织；本句的生效时点不是其成立日期，也不据此推定具体职权。"⟩] }
      | VERB "领导" export_term partyLeadershipTerm =>
          model leading : ObjectId := ⟨"cn.constitution.art1.partyLeadership"⟩ =>
            { relationSlot := .participant ⟨"role.action"⟩
              explanation := "在本句定义党的领导动作；与第一款同字，不因此沿用第一款的解释或推定具体职权。"
              scopeFacets := [⟨"动作范围", "只指本句所述的党的领导，不推定具体职权。"⟩] }
    | VERB  -- AI 层级原文：动词短语｜是中国特色社会主义最本质的特征
      , { description := "「是」连接左项与右项特征，不把组织本身等同于特征。" }
      | AUX "是" .cop =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "把中国共产党领导连接到中国特色社会主义，具体限定由特征节点给出。"
            value := .termAtType partyLeadership.feature
            scopeFacets := [⟨"述谓", "把党的领导关系作为该主义的特征，不把主体等同于特征。"⟩] }
      | NOUN  -- AI 层级原文：名词短语｜中国特色社会主义最本质的特征
        | NOUN "中国特色社会主义" .nmod export_term socialismWithChineseCharacteristicsTerm =>
              model featureSubject : ObjectId := ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩ =>
                { relationSlot := .participant ⟨"role.subject"⟩
                  explanation := "与既有主义概念共用身份和解释；不指某日实行的具体制度。"
                  scopeFacets := [
                    ⟨"概念范围", "指时变中国特色社会主义这个主义概念，不指某时点实行的一项具体制度。"⟩,
                    ⟨"构词", "可以识别「中国特色」和「社会主义」，但不能由构词自动引入其他条文的读法。"⟩] }
        | NOUN export_term mostEssentialFeatureTerm  -- AI 层级原文：名词短语｜最本质的特征
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜最本质的
            | ADV "最" .advmod =>
                model degree : ObjectId := ⟨"cn.constitution.art1.highestDegree"⟩ =>
                    { relationSlot := .attribute ⟨"property.degree"⟩
                      explanation := "最高程度副词，修饰本质性，不规定数值门槛或唯一最高项。"

                      scopeFacets := [⟨"程度范围", "只限定本质程度，不给出数值门槛，也不据此证明唯一。"⟩] }
            | NOUN "本质" =>
                model essence : ObjectId := ⟨"cn.constitution.art1.essentialFeature"⟩ =>
                    { relationSlot := .attribute ⟨"property.feature-kind"⟩
                      explanation := "本质性是对特征的定性限定；本句另由程度副词修饰它。"
                      scopeFacets := [⟨"限定范围", "限定特征是否本质；程度由「最」另行限定。"⟩] }
            | PART "的"
              , { explanation := "把由最和本质组合成的限定接到特征上。"
                  scopeFacets := [⟨"修饰范围", "把「最本质」这一限定接到特征关系上，不改变主义对象的身份。"⟩] }
            , { description := "「最」给出本质特征关系的程度属性。" }
          -- AI：先由角色确定整条特征关系，再在相应时点查询该关系的程度属性。
          | NOUN "特征" =>
              model featureId : ObjectId := ⟨"relation.feature.socialism-with-chinese-characteristics.party-leadership"⟩ =>
                { relationSlot := .identity
                  explanation := "把中国特色社会主义与中国共产党领导连接为有时效、有法源的特征关系。"
                  value := .termAtType partyLeadership.feature
                  scopeFacets := [⟨"关系范围", "只指相应时点的最本质特征，不将党的领导等同于该主义。"⟩] }
    | PUNCT "。"

  | S prohibitUndermine source 1 "2" model modality : CnLaw.NKind := .prohibition
    -- AI 层级原文：句子｜禁止任何组织或者个人破坏社会主义制度。
    | VERB  -- AI 层级原文：动词短语｜禁止任何组织或者个人破坏社会主义制度
      , { description := "「禁止」作用于其后的行为描述，不是在枚举两类主体的处罚。" }
      | VERB "禁止"
          , { value := .term prohibitUndermine.modality
              explanation := "这条禁令属于中华人民共和国宪法；针对后述行为，不把中华人民共和国当作破坏行为的主体。"
              scopeFacets := [
                ⟨"规范后果", "只判断行为是否受该禁令约束，不在此判定处罚。"⟩] }
      | S  -- AI 层级原文：从句｜任何组织或者个人破坏社会主义制度
        , { description := "「任何组织或者个人」是「破坏」的主语；整个从句是「禁止」的内容。" }
        | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" =>
              model subjectQuantifier : ScopeQuantifier := .universal =>
                  { explanation := "禁令逐一针对组织或个人；「任何」不决定受保护制度的含义。"
                    value := (.term (subjectQuantifier.holds (α := ObjectId)))
                    scopeFacets := [⟨"量化", "逐一覆盖适用范围内的具体组织或个人，而不是只比较两个主体类别。"⟩,
                      ⟨"条件", "本条未为组织、个人另设登记地或国籍认定标准；个案范围由有依据的法源或显式传入解释核对。"⟩] }
          | NOUN .any as actorCategories  -- AI 层级原文：名词短语｜组织或者个人
            , { description := "「组织或者个人」是破坏行为的主体类别范围；个案身份与管辖另行核对。" }
            | NOUN "组织" export_term organizationTerm =>
                model organizationCategory := CnLaw.Objects.RelationClaims.Category.organizationRef =>
                  { explanation := "通用身份分类体系中的组织类别，不限定登记地，也不据本条认定个案管辖。" }
            | CCONJ "或者", { explanation := "连接组织与个人类别，满足任一分支即可。" }
            | NOUN "个人" .conj export_term personTerm =>
                model personCategory := CnLaw.Objects.RelationClaims.Category.personRef =>
                  { explanation := "通用身份分类体系中的人类别；本条不定义国籍或个案身份认定标准。" }
        | VERB  -- AI 层级原文：动词短语｜破坏社会主义制度
          , { description := "「破坏」及其宾语构成被禁止的行为；不在这一层判定什么实际行为构成破坏。" }
          | VERB "破坏" export_term damageTerm =>
              model action : ObjectId := ⟨"cn.constitution.art1.damage"⟩ =>
                { explanation := "禁令所指的动作；按时点和法源查询解释，具体事实是否构成破坏须另核。"
                  scopeFacets := [⟨"动作范围", "只指禁令中的破坏动作，个案是否构成破坏另须核对。"⟩] }
          | NOUN .obj as systemReading use_term fundamentalSystem.socialistSystemTerm  -- AI 层级原文：名词短语｜社会主义制度
            | NOUN "社会主义" =>
                use_term stateNature.socialismTerm =>
                    { explanation := "复用本款首句的社会主义读法，不在末句另立标准。"
                      value := .temporalConcept stateNature.ideology
                      scopeFacets := [⟨"概念范围", "未另选时沿用第一款的限定；客体仍须按本款的制度归类核对。"⟩] }
            | NOUN "制度" =>
                model systemHead : ObjectId := ⟨"cn.constitution.art1.systemCategory"⟩ =>
                  { explanation := "是受保护的制度类别；只有款首所选解释核对这一制度是否属于社会主义。" }
            , { description := "「社会主义制度」直接复用款首术语及其解释；本句只确定它是「破坏」的宾语。" }
    | PUNCT "。"

namespace SystemReadings
open CnLaw.Syntax.Static CnLaw.Syntax.NodeCompetition CnLaw.TemporalValidity

abbrev Query (t : Type) := ObjectClassificationQuery t ObjectId ObjectId ObjectId ObjectId
  (ContextualClassification ObjectId)

private def socialist : ObjectId := ⟨"cn.constitution.socialism"⟩
private def chinese : ObjectId := ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩
private def regime : ObjectId := ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩
private def owner : ObjectId := ⟨"cn-prc"⟩

/-- 一般读法只要求同一对象符合社会主义的归类依据。 -/
def generalReading : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretClassification (fun _ c => c.criterion) socialist

/-- 2018 年语境读法另核当时实际实行的制度及其两项归类。 -/
def datedReading (context : RequiredEditionContext) : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretDesignation context owner ⟨"cn.constitution.inUse"⟩
    (fun query actual =>
      query.classifiesAt (fun _ c => c.criterion) socialist actual true ∧
      query.classifiesAt (fun _ c => c.criterion) chinese actual true)

/-- 回指第一款的读法还要求人民民主专政的独立归类依据。 -/
def qualifiedReading (window : ProvisionWindow) : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretRefinement window socialist
    (fun _ c => c.criterion) (fun _ c => c.regimeCriterion regime)

def candidates (window : ProvisionWindow) (context : RequiredEditionContext) (t : Type) :
    Array (Candidate (Query t) t Bool) :=
  #[classificationCandidate `article1SocialismGeneral window generalReading,
    classificationCandidate `article1SocialismAtDate window (datedReading context),
    classificationCandidate `article1SocialismFromFirst window (qualifiedReading window)]

private def comparisonClock : EditionClock Bool :=
  { legalDay := fun t => if t then 20180311 else 20180310 }

/-- 在同一组对象及两个示例日期上给出三个有区别的判断。 -/
def comparisons (meaning nature : ConceptReading) (window : ProvisionWindow)
    (context : RequiredEditionContext) (active : ∀ now, window.inForceAt comparisonClock now)
    (dated : context.window.inForceAt comparisonClock true) :
    Comparisons socialismReadings (Query Bool) Bool Bool := by
  let current : ObjectId := ⟨"synthetic-current"⟩
  let other : ObjectId := ⟨"synthetic-other"⟩
  let criteria (answer : Option Bool) (key : ObjectId) (r : ConceptReading) :
      ContextualClassification ObjectId r :=
    { criterion := ⟨r, fun object =>
        if key == socialist then object = current ∨ object = other else object = current⟩
      regimeCriterion := fun requested =>
        if requested == regime then
          answer.map (fun result => ⟨nature, fun object =>
            if object == other then some result else none⟩)
        else none }
  let query (answer : Option Bool) (now : Bool) :
      ObjectClassificationQuery Bool ObjectId ObjectId ObjectId ObjectId
        (ContextualClassification ObjectId) :=
    { instant := now, clock := comparisonClock
      object := other
      classification :=
        ⟨fun _ _ => [meaning], fun _ key r => [criteria answer key r], fun _ _ => true⟩
      observed := fun _ _ => True
      selectedAt := fun key _ => some ⟨meaning, criteria answer key meaning⟩
      facts := [⟨owner, ⟨"cn.constitution.inUse"⟩,
        current, ⟨id⟩, .recorded meaning.source⟩] }
  let classified (answer : Option Bool) (key object : ObjectId)
      (proof : (criteria answer key meaning).criterion.expected object) :
      (query answer true).classifiesAt (fun _ selected => selected.criterion)
        key object true :=
    (query answer true).classifiesAt_of_selected (fun _ selected => selected.criterion)
      key object true ⟨meaning, criteria answer key meaning⟩ trivial rfl
      (List.Mem.head _) rfl (List.Mem.head _) rfl ⟨fun _ => rfl, fun _ => proof⟩

  let general (answer : Option Bool) :
      (generalReading).judgesObjectAt (query answer true) true :=
    classified answer socialist other (Or.inr rfl)
  let atDate (answer : Option Bool) :
      (datedReading context).judgesObjectAt (query answer true) false :=
    ⟨dated, trivial, current, rfl,
      ⟨classified answer socialist current (Or.inl rfl), classified answer chinese current rfl⟩,
      by simp [query, current, other]⟩
  let fromFirst (answer now : Bool) :
      (qualifiedReading window).judgesObjectAt
        (query (some answer) now) answer := by
    refine ⟨?_, trivial, ⟨meaning, criteria (some answer) socialist meaning⟩, rfl,
      List.Mem.head _, List.Mem.head _, rfl, _, rfl, rfl, true, answer, ?_, ?_, ?_⟩
    · exact active now
    · exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
    · rfl
    · cases answer <;> rfl

  -- 回指不依赖 2018 年语境；没有制度限定的证据时不判定。
  have earlierVersion : (qualifiedReading window).judgesObjectAt (query (some true) false) true :=
    fromFirst true false
  have noUnprovedRegime (answer : Bool) :
      ¬ (qualifiedReading window).judgesObjectAt (query none true) answer :=
    (query none true).refinement_unresolved_of_missing
      window socialist (fun _ c => c.criterion)
      (fun _ c => c.regimeCriterion regime)
      ⟨meaning, criteria none socialist meaning⟩ rfl rfl answer
  let certs : Array (Certificate (candidates window context Bool)) :=
    #[Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨1, by change 1 < 3; decide⟩ (by intro h; cases h)
        (query none true) true true (active true) ⟨active true, dated⟩ (general none) (atDate none),
      Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some false) true) true true (active true) (active true)
        (general (some false)) (fromFirst false true),
      Certificate.opposite
        ⟨1, by change 1 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some true) true) true false ⟨active true, dated⟩ (active true)
        (atDate (some true)) (fromFirst true true)]
  exact ⟨by decide, candidates window context Bool, by simp [candidates, classificationCandidate, socialismReadings], certs, by
    intro i j lt
    simp [coverage, certs, Certificate.opposite, min_def, max_def]
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    change i.val < j.val at lt
    omega⟩

private def commonWindow : ProvisionWindow :=
  articlePreparedWindows.retainedWindow (articlePreparedWindows.recordedFrom .enacted1982)

private def featureWindow : RecordedWindow :=
  RecordedWindow.fromDay (articlePreparedWindows.retainedWindow [.amended2018])

/-- The comparison witnesses use the registered 2018 context. No later
sentence is looked up while interpreting the earlier text. -/
def certifyAt2018 (db : Registry Edition) : Except Failure Unit := do
  let some ref := articlePreparedWindows.referenceFor? .amended2018 | throw .missingEvidence
  let atDate := CnLaw.Edition.WindowLookup.unique Edition.amended2018 ref
  let current ← select db (article1.key `fundamentalSystem) atDate
  let leadership ← select db (article1.key `partyLeadership) atDate
  let term ← query current `fundamentalSystem.socialismInterpretations
  let first ← term.cursor.resolve `stateNature.socialismTerm
  unless first.targetKey == article1.key `stateNature && first.origin.identity == some socialist do
    throw .wrongSource
  let regimeHit ← query first.target `stateNature.regime
  let feature ← query leadership `partyLeadership.featureSubject
  let reference ← query current `fundamentalSystem.owner
  let country ← reference.cursor.resolve `stateNature.prcTerm
  unless regimeHit.cursor.identity == some regime && feature.cursor.identity == some chinese &&
      country.targetKey == first.targetKey && country.origin.identity == some owner do
    throw .wrongSource
  let meaning : ConceptReading :=
    { source := current.record.site.source, methods := [.systematic],
      conclusion := "制度归类", scopeNote := "同一对象与时点" }
  let nature : ConceptReading :=
    { source := first.target.record.site.source, methods := [.literal],
      conclusion := "国家性质", scopeNote := "第一款的独立限定" }
  let context : RequiredEditionContext := ⟨leadership.record.site.source, featureWindow⟩
  let proof := comparisons meaning nature commonWindow context
    (by intro now; cases now <;> rfl) (by rfl)
  let contest ← proof.bind term.cursor
  let ban ← select db (article1.key `prohibitUndermine) atDate
  let inherited ← query ban `prohibitUndermine.systemReading
  let cited ← inherited.cursor.resolve `fundamentalSystem.socialistSystemTerm
  let anchor ← cited.origin.readingAnchor
  unless cited.targetKey == article1.key `fundamentalSystem && anchor.id == term.id &&
      cited.target.record.site == current.record.site do throw .wrongSource
  let inheritedContest ← proof.bind anchor
  for request in [none, some `article1SocialismGeneral, some `article1SocialismAtDate,
      some `article1SocialismFromFirst] do
    let choice ← contest.choose request
    let reuse ← inheritedContest.choose request
    unless choice.key == request.getD `article1SocialismFromFirst && reuse.key == choice.key do
      throw .conflict
  let .error .missingField := inheritedContest.choose (some `notDeclared) | throw .conflict

end SystemReadings
end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
import CnLawNational.N.Constitution.S001
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.ConstitutionArticle1Checks
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Syntax
open CnLaw.Objects (ObjectId TemporalObjectRelation)
open CnLaw.TemporalValidity (Day)
open CnLaw.Semantics.Constitution
open CnLaw.Syntax.Static CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
open CnLaw.Organization CnLaw.Objects CnLaw.Semantics.Shared.LegalIdentityRelations

private def nature := "中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。"
private def system := "社会主义制度是中华人民共和国的根本制度。"
private def feature := "中国共产党领导是中国特色社会主义最本质的特征。"
private def ban := "禁止任何组织或者个人破坏社会主义制度。"

#guard (⟨"property.degree"⟩ : ObjectId).under ⟨"property"⟩
#guard !(⟨"property.degree"⟩ : ObjectId).under ⟨"prop"⟩
#guard (⟨"property.01"⟩ : ObjectId).path? == some (Lean.Name.str `property "01")
#guard decide ((⟨"property.01"⟩ : ObjectId) ≠ ⟨"property.1"⟩)
#guard ["", ".degree", "degree.", "property..degree", "行政.集体", "cn-prc", "property.01"].all
  (fun key => (⟨key⟩ : ObjectId).key == key)
#guard !(⟨"property..degree"⟩ : ObjectId).under ⟨"property"⟩
#guard (⟨"property..degree"⟩ : ObjectId).path?.isNone

private def database := CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature.nature.review.registry

private def selected (e : Edition) (owner : Lean.Name) :
    Option (Selected database (article1.key owner)) := do
  let ref ← articlePreparedWindows.referenceFor? e
  (select database (article1.key owner) (.unique e ref)).toOption

variable {key : ProvisionId}

private def node (s : Selected database key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def objectAt (s : Selected database key) (name : Lean.Name) : Option ObjectId :=
  (node s name).bind (·.identity)

private def meaning (s : Selected database key) : LegalModel.ConceptReading :=
  { source := s.record.site.source, methods := [.literal], conclusion := "本句", scopeNote := "仅限选中版次" }

example (s : Selected database key) {name : Lean.Name} (hit : Hit s name) :
    database.corpus key s.ref = some (evidence hit).site ∧
      s.record.tree.index.nodes[(evidence hit).id]? = some hit.node :=
  evidence_exact hit

private def children (s : Selected database key) (parent : String) (expected : List String) :=
  let index := s.record.tree.index
  let slice := fun (n : Occurrence Label Bindings) =>
    ((index.text.drop n.first).take (n.stop - n.first)).toString
  index.nodes.any fun p => !p.children.isEmpty && slice p == parent &&
    p.children.filterMap (fun i => index.nodes[i]?.map slice) == expected

private def structureOK (s : Selected database key) :=
  s.record.tree.index.text == s.record.site.source.quotation &&
  (let q := s.record.site.source.quotation
   if q == nature then
      children s "工农联盟" ["工农", "联盟"] && children s "工农" ["工", "农"] &&
      children s "工人阶级领导的、以工农联盟为基础的人民民主专政"
        ["工人阶级领导的、以工农联盟为基础的", "人民民主专政"] &&
      children s "工人阶级领导的、以工农联盟为基础的" ["工人阶级领导的", "、", "以工农联盟为基础的"]
   else if q == system then children s "中华人民共和国的根本制度" ["中华人民共和国的", "根本制度"]
   else if q == feature then children s "最本质的特征" ["最本质的", "特征"]
   else children s "禁止任何组织或者个人破坏社会主义制度" ["禁止", "任何组织或者个人破坏社会主义制度"] &&
      children s "任何组织或者个人" ["任何", "组织或者个人"] &&
      children s "组织或者个人" ["组织", "或者", "个人"])

#guard supportedEditions.all fun e =>
  let owners := [`stateNature,`fundamentalSystem,`partyLeadership,`prohibitUndermine]
  let sentences := owners.filterMap fun owner => do
    let s ← selected e owner
    guard (structureOK s)
    return s.record.site.source.quotation
  sentences == [nature, system] ++ (if e == .amended2018 then [feature] else []) ++ [ban]

#guard (supportedEditions.map fun e =>
  ([`stateNature,`fundamentalSystem,`partyLeadership,`prohibitUndermine].filter fun owner =>
    (selected e owner).isSome).length).sum == 19

#guard (supportedEditions.zip (supportedEditions.drop 1)).all fun (a,b) =>
  article1.checkTransition database a b []
#guard !article1.checkTransition database .amended2004 .amended2018 [.inserted (.ordinary 1,`partyLeadership)]
#guard !({article1 with sentences := article1.sentences.map fun s => {s with inserted := false}} : Article Edition Label Bindings).checkTransition
  database .amended2004 .amended2018 []
#guard (article1.sentences.filter (·.inserted)).map (·.owner) == [`partyLeadership]

private def windows := articlePreparedWindows.windowIndex article1.domain.editions

#guard [("1982-12-04", 19821204), ("1988-04-12", 19880412), ("1993-03-29", 19930329),
    ("1999-03-15", 19990315), ("2004-03-14", 20040314), ("2018-03-11", 20180311)].all fun (edition, day) =>
  supportedEditions.all fun e => Id.run do
    let some s := selected e `fundamentalSystem | return false
    let .ok current := select database (article1.key `fundamentalSystem)
      (windows.selectionAtLegalDay day) | return false
    let .ok c := query current `fundamentalSystem.classification | return false
    let ix := current.record.tree.index
    let tokens := ix.nodes.toList.filter fun n => n.children.isEmpty
    let same := validate current s.record.site s.record.tree.rows
    return current.ref.key == edition && same == (s.ref.key == edition) &&
      c.node.first == 4 && c.node.stop == 6 && tokens[1]?.map (·.first) == some 4 &&
      c.cursor.identity == some ⟨"cn.constitution.socialistSystem"⟩ &&
      (evidence c).site == current.record.site

#guard supportedEditions.all fun e => Id.run do
  let some s := selected e `fundamentalSystem | return false
  let field := `fundamentalSystem.classification
  let rows := s.record.tree.rows
  let changed := rows.map fun r =>
    if r.names.contains field then {r with names := r.names.erase field}
    else if decide (r.shape = .token "制度") then {r with names := field :: r.names}
    else r
  return decide (changed.map (·.shape) = rows.map (·.shape)) &&
    (changed.filter (·.names.contains field)).length == 1 && !validate s s.record.site changed

private def checkNature (s : Selected database key) : Option Unit := do
  let subject ← node s `stateNature.subject
  let classHead ← node s `stateNature.workerClassHead
  let person ← node s `stateNature.workerPersonKind
  let workerClassHead ← (← classHead.binding).referent
  let workerPersonKind ← (← person.binding).referent
  let object ← objectAt s `stateNature.workers
  let workerStatus ← objectAt s `stateNature.workerStatus
  let peasantStatus ← objectAt s `stateNature.peasantStatus
  let alliance ← objectAt s `stateNature.alliance
  let regime ← objectAt s `stateNature.regime
  let foundation ← node s `stateNature.foundationRef
  guard (subject.identity == some ⟨"cn-prc"⟩ && workerStatus != peasantStatus &&
    workerClassHead == RelationClaims.Category.socialClassRef &&
    workerPersonKind == RelationClaims.Category.personRef &&
    (← foundation.role .obl).identity == some alliance &&
    (← node s `stateNature.allianceHead).identity == some alliance &&
    (← node s `stateNature.allianceConstituentLabels).children.map (·.map (·.identity)) ==
      some [some workerStatus, some peasantStatus])
  for (name,word) in [(`stateNature.subject,"中华人民共和国"),(`stateNature.workerPersonKind,"人"),
      (`stateNature.workerClassHead,"阶级"),(`stateNature.allianceHead,"联盟")] do
    let hit ← node s name
    guard (decide (hit.node.row.shape = .token word) && hit.binding.isSome)
  for (name,term) in [(`stateNature.subject,`stateNature.prcTerm),
      (`stateNature.workers,`stateNature.workerClassTerm),
      (`stateNature.alliance,`stateNature.workerPeasantAllianceTerm),
      (`stateNature.ideology,`stateNature.socialismTerm)] do
    guard ((← node s name).node.row.exports.contains term)
  let reading := meaning s
  let basis := CnLaw.LegalModel.PropertyBasis.recorded reading.source
  let key := CnLaw.Objects.RelationClaims.classificationKey
  let life := CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.class-life"⟩ object ⟨id⟩ basis true
  let classClaim := CnLaw.Objects.RelationClaims.classificationRecord ⟨"fixture.classification"⟩
    CnLaw.Objects.RelationClaims.identitySystem object CnLaw.Objects.RelationClaims.Category.socialClass
    ⟨id⟩ basis true
  let evidence : RelationClaims.EvidenceAt Bool := ⟨true, [⟨key, [reading], []⟩], [life, classClaim], fun _ _ => true⟩
  guard (evidence.classificationAt object workerClassHead == some true &&
    evidence.classificationAt object workerPersonKind == none &&
    evidence.classificationAt object (.category ⟨"fixture.other-system"⟩ CnLaw.Objects.RelationClaims.Category.socialClass) == none &&
    evidence.classificationAt object (.object object) == none &&
    evidence.classificationAt object .unidentified == none &&
    ({ evidence with records := [life] }).classificationAt object workerClassHead == none &&
    ({ evidence with instant := false }).classificationAt object workerClassHead == none &&
    ({ evidence with definitions := [] }).classificationAt object workerClassHead == none)

-- No relation meaning, or more than one selected meaning, leaves the answer unknown.
  let object : ObjectId := ⟨"fixture.worker"⟩
  let kind : ObjectId := ⟨"relation.classification"⟩
  let holder : ObjectId := ⟨"role.subject"⟩
  let recordId : ObjectId := ⟨"fixture.classification"⟩
  let observed : TemporalObjectRelation Bool ObjectId (Option ObjectId) ObjectId ObjectId Bool LawSource.SourceText :=
    ⟨fun role => if role == holder then some object else none,
      ⟨recordId, [], [⟨recordId, kind, true, ⟨id⟩, .recorded reading.source⟩]⟩⟩
  let evidence : RelationClaims.EvidenceAt Bool := ⟨true, [⟨kind, [reading], []⟩], [observed], fun _ i => i⟩
  guard (evidence.answer kind [(holder, object)] == some true &&
    ({ evidence with instant := false }).answer kind [(holder, object)] == none &&
    ({ evidence with definitions := [] }).answer kind [(holder, object)] == none &&
    ({ evidence with definitions := [⟨kind, [reading, reading], []⟩] }).answer kind [(holder, object)] == none &&
    evidence.answer kind [(holder, ⟨"fixture.other"⟩)] == none)

-- Worker evidence belongs to one person, identity and instant.
  let worker : ObjectId := ⟨"fixture.identity.worker"⟩
  let other : ObjectId := ⟨"fixture.identity.other"⟩
  let holder : ObjectId := ⟨"role.holder"⟩
  let source := reading.source
  let id : ObjectId := ⟨"fixture.relation.identity"⟩
  let record (value : Bool) : TemporalObjectRelation Bool ObjectId (Option ObjectId)
      ObjectId ObjectId Bool CnLaw.LawSource.SourceText :=
    ⟨fun role => if role == holder then some worker else none,
      ⟨id, [], [⟨id, workerStatus, value, ⟨fun instant => instant⟩, .recorded source⟩]⟩⟩
  let answer := TemporalObjectRelation.uniqueAttributeAtFor [record true]
  guard (answer [(holder, worker)] (fun _ _ => true) workerStatus true == some true &&
    answer [(holder, worker)] (fun _ _ => true) workerStatus false == none &&
    answer [(holder, other)] (fun _ _ => true) workerStatus true == none &&
    answer [(holder, worker)] (fun _ _ => true) peasantStatus true == none &&
    TemporalObjectRelation.uniqueAttributeAtFor [record true, record false]
      [(holder, worker)] (fun _ _ => true) workerStatus true == none)
  let kind ← objectAt s `stateNature.foundationRelation
  let period := articlePreparedWindows.retainedWindow (articlePreparedWindows.recordedFrom .enacted1982)
  let relation : LegalModel.TemporalRelation Day ObjectId ObjectId ObjectId :=
    ⟨regime, kind, alliance, ⟨fun d => period.statusAtInstant TemporalValidity.dateClock d == .inForce⟩,
      .recorded reading.source, true⟩
  let answer := LegalModel.TemporalRelation.uniqueTruthAt [relation] (fun _ _ => true)
  guard (answer regime kind alliance 19821203 == none &&
    answer regime kind alliance 19821204 == some true && answer alliance kind regime 19821204 == none)

#guard ((selected .enacted1982 `stateNature).bind checkNature).isSome

private def descend {s : Selected database key} (root : Cursor s) (path : List Nat) : Option (Cursor s) :=
  path.foldlM (fun c i => do (← c.children)[i]?) root

private def checkFeature (s : Selected database key) : Option Unit := do
  let root ← Cursor.at? s (s.record.tree.index.nodes.size - 1)
  let reading := meaning s
  let subject ← objectAt s `partyLeadership.featureSubject
  let party ← objectAt s `partyLeadership.party
  let leading ← objectAt s `partyLeadership.leading
  let essence ← objectAt s `partyLeadership.essence
  let degreeId ← objectAt s `partyLeadership.degree
  let country : ObjectId := ⟨"cn-prc"⟩
  let .ok feature := root.relation articlePreparedWindows TemporalValidity.dateClock reading | none
  guard (feature.history.id == (← objectAt s `partyLeadership.featureId) &&
    (← descend root [1,1,1,1]).identity == some feature.history.id &&
    (← descend root [0,0]).identity == some party &&
    (← descend root [0,1]).identity == some leading &&
    (← descend root [1,1,1,0,0]).identity == some degreeId)
  let rows := s.record.tree.rows
  let slots := rows.filterMap (·.grammar.slot)
  guard ((slots.filter fun slot => match slot with | .participant _ => true | _ => false).length == 3 &&
    (slots.filter fun slot => match slot with | .attribute _ => true | _ => false).length == 2)
  let changed := rows.map fun row =>
    if decide (row.grammar.slot = some (.participant ⟨"role.actor"⟩)) then
      {row with grammar := {row.grammar with slot := some (.participant ⟨"role.action"⟩)}}
    else row
  guard (decide (changed.map (·.shape) = rows.map (·.shape)) && !validate s s.record.site changed)
  let some n := selected .amended2018 `stateNature | none
  guard (objectAt n `stateNature.leading != some leading)
  let source := reading.source
  let roles : List (ObjectId × ObjectId) :=
    [(⟨"role.subject"⟩, subject),(⟨"role.actor"⟩, party),(⟨"role.action"⟩, leading)]
  let fromThisReading := fun (r : LegalModel.ConceptReading) (_ : Day) => r.source == source
  let degree := fun participants allowed =>
    TemporalObjectRelation.uniqueAttributeAtFor [feature] participants allowed ⟨"property.degree"⟩
  let kind := TemporalObjectRelation.uniqueAttributeAtFor [feature] roles fromThisReading
    ⟨"property.feature-kind"⟩
  guard (kind 20180310 == none && kind 20180311 == some essence &&
    feature.history.readings.map (·.source) == [source] &&
    degree roles (fun _ _ => true) 20180310 == none &&
    degree roles.reverse (fun _ _ => true) 20180311 == some degreeId &&
    degree roles (fun _ _ => false) 20180311 == none &&
    degree [(⟨"role.actor"⟩, country)]
      (fun _ _ => true) 20180311 == none &&
    degree (roles ++ [(⟨"role.unsupported"⟩, country)])
      (fun _ _ => true) 20180311 == none)

#guard (selected .enacted1982 `partyLeadership).isNone
#guard ((selected .amended2018 `partyLeadership).bind checkFeature).isSome

private def systemRole : Option Unit := do
  let s ← selected .amended2018 `fundamentalSystem
  let role ← objectAt s `fundamentalSystem.role
  let .ok owner := (← node s `fundamentalSystem.owner).resolve `stateNature.prcTerm | none
  let country ← owner.origin.identity
  let source := s.record.site.source
  let object : ObjectId := ⟨"fixture-system"⟩
  let other : ObjectId := ⟨"other-system"⟩
  let record : LegalModel.TemporalRelation Day ObjectId ObjectId ObjectId :=
    ⟨object, role, country, ⟨fun day => day == 20180311⟩, .recorded source, true⟩
  let answer := fun records who =>
    LegalModel.TemporalRelation.uniqueTruthAt records (fun _ _ => true) who role country
  guard (country.key == "cn-prc" && answer [record] object 20180311 == some true &&
    answer [record] other 20180311 == none && answer [record] object 20180312 == none &&
    answer [] object 20180311 == none)

#guard systemRole.isSome

private def sampleActor : ObjectId := ⟨"test-actor"⟩

private def identityAnswer (organization restricted : Bool) (recorded : Option Bool)
    (accepted current : Bool) : Option Bool := do
  let s ← selected .amended2018 `prohibitUndermine
  let n ← selected .amended2018 `stateNature
  let country ← objectAt n `stateNature.subject
  -- Explicitly supplied test scope, not a reading adopted by Article 1.
  let scope : ActorIdentityScope := if !restricted then {}
    else if organization then { registrationIn := some country }
    else { nationalityOf := some country }
  let source := s.record.site.source
  let orgCategory := CnLaw.Objects.RelationClaims.Category.organization
  let personCategory := CnLaw.Objects.RelationClaims.Category.person
  let classification := CnLaw.Objects.RelationClaims.classificationRecord
    (system := CnLaw.Objects.RelationClaims.identitySystem)
  let basis := CnLaw.LegalModel.PropertyBasis.recorded source
  let history : IdentityHistory Bool LawSource.SourceText :=
    ⟨recorded.toList.map fun answer =>
        ⟨sampleActor, (), country, ⟨fun _ => true⟩, basis, !answer⟩,
     recorded.toList.map fun answer =>
        ⟨sampleActor, (), country, ⟨fun _ => true⟩, basis, answer⟩,
     [CnLaw.Objects.RelationClaims.existenceRecord
        ⟨"fixture.article1.actor-life"⟩ sampleActor ⟨fun _ => true⟩ basis true,
      classification ⟨"fixture.article1.is-organization"⟩ sampleActor orgCategory ⟨id⟩ basis true,
      classification ⟨"fixture.article1.is-organization"⟩ sampleActor orgCategory ⟨not⟩ basis false,
      classification ⟨"fixture.article1.is-person"⟩ sampleActor personCategory ⟨id⟩ basis false,
      classification ⟨"fixture.article1.is-person"⟩ sampleActor personCategory ⟨not⟩ basis true]⟩
  let facts : DatedActorObservation Bool Unit LawSource.SourceText :=
    ⟨sampleActor, (), current, { legalDay := fun _ => 20180311 }, history, fun _ _ => accepted⟩
  match facts.condition scope (if organization then orgCategory else personCategory) with
  | .established => some true
  | .excluded => some false
  | .requires _ => none

#guard [true, false].all fun organization =>
  [some true, some false, none].all fun recorded =>
    [true, false].all fun accepted =>
      [true, false].all fun current =>
        identityAnswer organization false recorded accepted current ==
          (if accepted then some (current == organization) else none) &&
        identityAnswer organization true recorded accepted current ==
          (if !accepted then none
           else if current != organization then some false
           else recorded.map (fun value => if organization then value else !value))



-- The actual Article 1 query takes caller-supplied identity scopes. Known
-- category evidence suffices for the unqualified reading; a supplied
-- registration restriction remains unresolved without its own evidence.
private def callerScopeAnswer (scope : ActorIdentityScope)
    (wrongEvent beforeEffect missingClassification : Bool) : Option FactStatus := do
  let s ← selected .amended2018 `prohibitUndermine
  let source := s.record.site.source
  let basis := CnLaw.LegalModel.PropertyBasis.recorded source
  let history : IdentityHistory Bool LawSource.SourceText :=
    ⟨[], [], if missingClassification then [] else [
      CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.actor-life"⟩ sampleActor
        ⟨fun _ => true⟩ basis true,
      CnLaw.Objects.RelationClaims.classificationRecord ⟨"fixture.organization"⟩
        CnLaw.Objects.RelationClaims.identitySystem sampleActor
        CnLaw.Objects.RelationClaims.Category.organization ⟨fun _ => true⟩ basis true,
      CnLaw.Objects.RelationClaims.classificationRecord ⟨"fixture.person"⟩
        CnLaw.Objects.RelationClaims.identitySystem sampleActor
        CnLaw.Objects.RelationClaims.Category.person ⟨fun _ => true⟩ basis false]⟩
  let c ← node s `prohibitUndermine.actorCategories
  let group ← c.coordination
  guard (decide (c.node.row.group = some .any))
  let categories ← group.members.mapM fun member => do (← member.binding).referent
  guard (categories == [RelationClaims.Category.organizationRef,RelationClaims.Category.personRef])
  guard ((← node s `prohibitUndermine.organizationCategory).node.row.exports.contains `prohibitUndermine.organizationTerm &&
    (← node s `prohibitUndermine.personCategory).node.row.exports.contains `prohibitUndermine.personTerm)
  let action ← objectAt s `prohibitUndermine.action
  let .ok target := (← node s `prohibitUndermine.systemReading).resolve
    `fundamentalSystem.socialistSystemTerm | none
  let .ok owner := (← node target.target `fundamentalSystem.owner).resolve `stateNature.prcTerm | none
  let country ← owner.origin.identity
  let classification ← objectAt target.target `fundamentalSystem.classification
  let event := (country,action,classification)
  let facts : DatedActorObservation Bool (ObjectId × ObjectId × ObjectId) LawSource.SourceText :=
    ⟨sampleActor, (country, if wrongEvent then ⟨"fixture.other-act"⟩ else action, classification),
      true, { legalDay := fun _ => if beforeEffect then 19821203 else 20180311 },
      history, fun _ _ => true⟩
  let (ref,period) ← articlePreparedWindows.resolve s.edition
  guard (ref == s.ref)
  facts.queryCategories period event categories
    (fun category => if category == RelationClaims.Category.organizationRef then scope else {})

#guard callerScopeAnswer {} false false false == some .established
#guard callerScopeAnswer { registrationIn := some ⟨"fixture.jurisdiction"⟩ } false false false ==
  some .undetermined
#guard callerScopeAnswer {} false false true == some .undetermined
#guard (callerScopeAnswer {} true false false).isNone
#guard (callerScopeAnswer {} false true false).isNone

-- Independent 2018 snapshot. Source alignment alone cannot satisfy these checks.
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature
private def snapshot : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11",
    items := CnLawNational.N.Constitution.S001.items }
private def bindings : List (CheckedSentence.Binding Edition) :=
  [CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature.nature,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature.system,
   party, CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature.ban]

private def results (base : Snapshot) (bs : List (CheckedSentence.Binding Edition)) :=
  bs.map fun b => CheckedSentence.verdict b base

#guard results snapshot bindings == List.replicate 4 .agrees
#guard bindings.all fun b => (CheckedSentence.regressions b snapshot).all id
#guard results snapshot (bindings.map fun b => {b with review := {b.review with effects := []}}) ==
  List.replicate 4 .unavailable
#guard results snapshot (bindings.map fun b =>
  {b with review := {b.review with effects := b.review.effects ++ b.review.effects}}) ==
    List.replicate 4 .unavailable
#guard results {snapshot with edition := "2004-03-14"} bindings == List.replicate 4 .unavailable
#guard results snapshot (bindings.map fun b => if b.review.owner == `stateNature then
  {b with review := {b.review with kind := .power}} else b) ==
    [.unavailable, .agrees, .agrees, .agrees]
#guard results {snapshot with items := snapshot.items.map fun i =>
  {i with rules := i.rules.map fun r => if r.quote == CnLaw.ConstitutionArticle1Checks.nature then
    {r with kind := .power} else r}} bindings == [.differs, .agrees, .agrees, .agrees]

private def wrongActor : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 1 then
        { item with rules := item.rules.map fun rule => { rule with who := rule.what } }
      else item }
#guard results wrongActor bindings == List.replicate 4 .differs
private def doubled : Snapshot :=
  { snapshot with items := snapshot.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 1 then { item with rules := item.rules ++ item.rules }
      else item }
#guard results doubled bindings == List.replicate 4 .unavailable

end CnLaw.ConstitutionArticle1Checks
CNLAW-END-TESTS -/
