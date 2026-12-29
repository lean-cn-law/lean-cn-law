import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

/-!
# 全国人民代表大会常务委员会的职权

由各版明列的项目树读取常委会职权。区分行权条件、动作修饰和直接对象；
联结的分句分别保留，既不移用提请条件，也不证明权限已实际行使。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteePowers

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax

formalized_article article67
  retained_from .enacted1982
  source 67
  where
  | S powers source "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会行使下列职权：（一）解释宪法，监督宪法的实施；（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；（四）解释法律；（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；（十三）决定驻外全权代表的任免；（十四）决定同外国缔结的条约和重要协定的批准和废除；（十五）规定军人和外交人员的衔级制度和其他专门衔级制度；（十六）规定和决定授予国家的勋章和荣誉称号；（十七）决定特赦；（十八）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；（十九）决定全国总动员或者局部动员；（二十）决定全国或者个别省、自治区、直辖市的戒严；（二十一）全国人民代表大会授予的其他职权。
    | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as committee =>
        { explanation := "第一层统领主体适用于所有编号项。" }
    | VERB
      -- AI 层级原文：动词短语｜行使下列职权：（一）解释宪法，监督宪法的实施；（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；（四）解释法律；（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；（十三）决定驻外全权代表的任免；（十四）决定同外国缔结的条约和重要协定的批准和废除；（十五）规定军人和外交人员的衔级制度和其他专门衔级制度；（十六）规定和决定授予国家的勋章和荣誉称号；（十七）决定特赦；（十八）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；（十九）决定全国总动员或者局部动员；（二十）决定全国或者个别省、自治区、直辖市的戒严；（二十一）全国人民代表大会授予的其他职权。
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm as exerciseListed =>
            { explanation := "统领各项职权的行使。" }
      | NOUN  -- AI 层级原文：名词短语｜下列职权
        | DET .adjunction .det  -- AI 层级原文：DET·修饰｜下列
          | DET "下列"
            , { explanation := "指向下文所列各项。" }
        | NOUN "职权" => model modality : NKind := .power => { explanation := "各项是依法授予的职权，不证明已经行使。" }
      | PUNCT "："
      | VERB as items
        -- AI 层级原文：动词短语｜（一）解释宪法，监督宪法的实施；（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；（四）解释法律；（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；（十三）决定驻外全权代表的任免；（十四）决定同外国缔结的条约和重要协定的批准和废除；（十五）规定军人和外交人员的衔级制度和其他专门衔级制度；（十六）规定和决定授予国家的勋章和荣誉称号；（十七）决定特赦；（十八）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；（十九）决定全国总动员或者局部动员；（二十）决定全国或者个别省、自治区、直辖市的戒严；（二十一）全国人民代表大会授予的其他职权。
        | VERB source "1[1].1"  -- AI 层级原文：动词短语｜（一）解释宪法，监督宪法的实施；
          | PUNCT "（一）"
          | VERB  -- AI 层级原文：动词短语｜解释宪法
            | VERB "解释" =>
                model interpretConstitutionBinding : ObjectId := ⟨"cn.action.interpretConstitution"⟩ =>
                  { explanation := "解释宪法是本项明确的一项权能，不等同于监督实施。" }
            | NOUN "宪法" .obj =>
                use_term constitutionalSupremacy.constitutionTerm as interpretedConstitution =>
                  { explanation := "此处引用宪法。" }
          | PUNCT "，"
          | VERB .conj  -- AI 层级原文：动词短语｜监督宪法的实施
            | VERB "监督" =>
                model superviseImplementationBinding : ObjectId := ⟨"cn.action.superviseConstitutionImplementation"⟩ =>
                  { explanation := "监督的是宪法的实施，不是监督宪法本身。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜宪法的实施
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜宪法的
                | NOUN "宪法" =>
                    use_term constitutionalSupremacy.constitutionTerm as supervisedConstitution =>
                      { explanation := "此处引用宪法。" }
                | PART "的"
                  , { explanation := "连接宪法与其实施。" }
              | NOUN "实施" =>
                  model implementation : ObjectId := ⟨"cn.constitution.art67.implementation"⟩ =>
                    { explanation := "监督对象是宪法的实施。" }
          | PUNCT "；"
        | VERB source "1[1].2"
          -- AI 层级原文：动词短语｜（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；
          | PUNCT "（二）"
          | VERB  -- AI 层级原文：动词短语｜制定和修改除应当由全国人民代表大会制定的法律以外的其他法律
            | VERB  -- AI 层级原文：动词短语｜制定和修改
              | VERB "制定" =>
                  model enactStatuteBinding : ObjectId := ⟨"cn.action.enactStatute"⟩ =>
                    { explanation := "制定其他法律。" }
              | CCONJ "和"
                , { explanation := "制定和修改共用后面的法律范围。" }
              | VERB "修改" .conj =>
                  model amendStatuteBinding : ObjectId := ⟨"cn.action.amendStatute"⟩ =>
                    { explanation := "修改其他法律。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜除应当由全国人民代表大会制定的法律以外的其他法律
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜除应当由全国人民代表大会制定的法律以外的
                | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜除应当由全国人民代表大会制定的法律以外
                  | ADP "除" =>
                      model exclusionStartBinding : ObjectId := ⟨"cn.qualifier.exclusionStart"⟩ =>
                        { explanation := "引出保留给全国人大的立法范围。" }
                  | VERB  -- AI 层级原文：动词短语｜应当由全国人民代表大会制定
                    | AUX "应当" =>
                        model mandatedEnactmentBinding : ObjectId := ⟨"cn.qualifier.mandatedEnactment"⟩ =>
                          { explanation := "排除标准是法律要求由全国人大制定。" }
                    | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
                      | ADP "由"
                        , { explanation := "引出应当制定法律的机关。" }
                      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress1 =>
                          { explanation := "此处对象是全国人大，而非常委会。" }
                    | VERB "制定" =>
                        model enactingBodyBinding : ObjectId := ⟨"cn.qualifier.enactingBody"⟩ =>
                          { explanation := "本分支所修饰的是既有规范的制定行为。" }
                  | PART "的"
                    , { explanation := "把制定主体限定接到法律。" }
                  | NOUN "法律" =>
                      use_term constitutionalSupremacy.nationalLawTerm as nationalLaw2_1 =>
                        { explanation := "此处引用法律，保留本项对范围的限定。" }
                  | NOUN "以外" =>
                      model outsideReservedLegislationBinding : ObjectId := ⟨"cn.qualifier.outsideReservedLegislation"⟩ =>
                        { explanation := "专由全国人大制定的法律排除于此授权。" }
                | PART "的"
                  , { explanation := "把排除条件限定到其他法律。" }
              | DET "其他" =>
                  model otherLawsBinding : ObjectId := ⟨"cn.qualifier.otherLaws"⟩ =>
                    { explanation := "其他法律受前述排除范围限制。" }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm as nationalLaw2_2 =>
                    { explanation := "此处引用法律，保留本项对范围的限定。" }
          | PUNCT "；"
        | VERB source "1[1].3"
          -- AI 层级原文：动词短语｜（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；
          | PUNCT "（三）"
          | VERB
            -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触
            | VERB .contrast
              | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
                | ADP "在"
                  , { explanation := "引出闭会时间范围。" }
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress2 =>
                    { explanation := "此处对象是全国人大，而非常委会。" }
                | NOUN "闭会" =>
                    model congressInRecessBinding : ObjectId := ⟨"cn.qualifier.congressInRecess"⟩ =>
                      { explanation := "全国人大闭会须针对实际行权时点核定。" }
                | NOUN "期间" =>
                    model boundedRecessPeriodBinding : ObjectId := ⟨"cn.qualifier.boundedRecessPeriod"⟩ =>
                      { explanation := "本项条件限定于闭会期间。" }
              | PUNCT "，" .punct
              | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会制定的法律
                | ADP "对" =>
                    model preposedLegislativeObjectBinding : ArgumentStructure.ThetaRole := .theme =>
                      { explanation := "指示前置法律对象而非时间条件。" }
                | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会制定的法律
                  | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民代表大会制定的
                    | VERB  -- AI 层级原文：动词短语｜全国人民代表大会制定
                      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress3 =>
                          { explanation := "此处对象是全国人大，而非常委会。" }
                      | VERB "制定" =>
                          model enactingBody2Binding : ObjectId := ⟨"cn.qualifier.enactingBody"⟩ =>
                            { explanation := "本分支所修饰的是既有规范的制定行为。" }
                    | PART "的"
                      , { explanation := "把制定主体接到法律。" }
                  | NOUN "法律" =>
                      use_term constitutionalSupremacy.nationalLawTerm as nationalLaw3_1 =>
                        { explanation := "此处引用法律，保留本项对范围的限定。" }
              | VERB  -- AI 层级原文：动词短语｜进行部分补充和修改
                | VERB "进行" .compound
                  , { explanation := "支撑后续两个并列行为，不独立设定另一项职权。" }
                | VERB  -- AI 层级原文：动词短语｜部分补充和修改
                  | ADV "部分" .advmod =>
                      model partialExtentBinding : ObjectId := ⟨"cn.qualifier.partialExtent"⟩ =>
                        { explanation := "补充及修改只及法律的一部分。" }
                  | VERB  -- AI 层级原文：动词短语｜补充和修改
                    | VERB "补充" =>
                        model supplementEnactedLawPartBinding : ObjectId := ⟨"cn.action.supplementEnactedLawPart"⟩ =>
                          { explanation := "仅补充全国人大制定的法律的一部分。" }
                    | CCONJ "和"
                      , { explanation := "补充和修改共受部分与闭会限定。" }
                    | VERB "修改" .conj =>
                        model amendEnactedLawPartBinding : ObjectId := ⟨"cn.action.amendEnactedLawPart"⟩ =>
                          { explanation := "仅修改全国人大制定的法律的一部分。" }
            | PUNCT "，"
            | CCONJ "但是"
              , { explanation := "引出对局部补充和修改的限制。" }
            | VERB  -- AI 层级原文：动词短语｜不得同该法律的基本原则相抵触
              | AUX "不得" .aux =>
                  model prohibitedConflictBinding : NKind := .prohibition =>
                    { explanation := "抵触同一法律的基本原则的行为被禁止。" }
              | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同该法律的基本原则
                | ADP "同"
                  , { explanation := "引出不得抵触的比较对象。" }
                | NOUN .obl  -- AI 层级原文：名词短语｜该法律的基本原则
                  | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜该法律的
                    | DET "该" =>
                        model sameBoundLawBinding : ObjectId := ⟨"cn.qualifier.sameBoundLaw"⟩ =>
                          { explanation := "回指全国人大制定的前述法律。" }
                    | NOUN "法律" =>
                        use_term constitutionalSupremacy.nationalLawTerm as nationalLaw3_2 =>
                          { explanation := "此处引用法律，保留本项对范围的限定。" }
                    | PART "的"
                      , { explanation := "把该法限定到其基本原则。" }
                  | ADJ "基本" .amod =>
                      model basicPrinciplesBinding : ObjectId := ⟨"cn.qualifier.basicPrinciples"⟩ =>
                        { explanation := "相抵触所对照的是该法律的基本原则。" }
                  | NOUN "原则" =>
                      model principlesOfSameLawBinding : ObjectId := ⟨"cn.qualifier.principlesOfSameLaw"⟩ =>
                        { explanation := "指该法律本身的原则。" }
              | VERB "相抵触" =>
                  model conflictWithBasicPrinciplesBinding : ObjectId := ⟨"cn.qualifier.conflictWithBasicPrinciples"⟩ =>
                    { explanation := "抵触该法基本原则的补充或修改被排除。" }
          | PUNCT "；"
        | VERB source "1[1].4"  -- AI 层级原文：动词短语｜（四）解释法律；
          | PUNCT "（四）"
          | VERB  -- AI 层级原文：动词短语｜解释法律
            | VERB "解释" =>
                model interpretStatuteBinding : ObjectId := ⟨"cn.action.interpretStatute"⟩ =>
                  { explanation := "解释法律另列于第四项，不能以宪法解释代替。" }
            | NOUN "法律" .obj =>
                use_term constitutionalSupremacy.nationalLawTerm as interpretedStatute =>
                  { explanation := "此处引用法律，保留本项对范围的限定。" }
          | PUNCT "；"
        | VERB source "1[1].5"
          -- AI 层级原文：动词短语｜（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；
          | PUNCT "（五）"
          | VERB
            -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
              | ADP "在"
                , { explanation := "引出闭会时间范围。" }
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress4 =>
                  { explanation := "此处对象是全国人大，而非常委会。" }
              | NOUN "闭会" =>
                  model congressInRecess2Binding : ObjectId := ⟨"cn.qualifier.congressInRecess"⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。" }
              | NOUN "期间" =>
                  model boundedRecessPeriod2Binding : ObjectId := ⟨"cn.qualifier.boundedRecessPeriod"⟩ =>
                    { explanation := "本项条件限定于闭会期间。" }
            | PUNCT "，"
            | VERB  -- AI 层级原文：动词短语｜审查和批准
              | VERB "审查" =>
                  model reviewAdjustmentBinding : ObjectId := ⟨"cn.action.reviewAdjustment"⟩ =>
                    { explanation := "审查执行中必须作的部分调整。" }
              | CCONJ "和"
                , { explanation := "审查和批准共用调整方案。" }
              | VERB "批准" .conj =>
                  model approveAdjustmentBinding : ObjectId := ⟨"cn.action.approveAdjustment"⟩ =>
                    { explanation := "批准执行中必须作的部分调整。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案
              | S .adjunction .acl  -- AI 层级原文：从句·修饰｜国民经济和社会发展计划、国家预算在执行过程中所必须作的
                | NOUN  -- AI 层级原文：名词短语｜国民经济和社会发展计划、国家预算
                  | NOUN  -- AI 层级原文：名词短语｜国民经济和社会发展计划
                    | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国民经济和社会发展
                      | NOUN "国民经济" =>
                          model nationalEconomyBinding : ObjectId := ⟨"cn.qualifier.nationalEconomy"⟩ =>
                            { explanation := "共同限定所涉计划。" }
                      | CCONJ "和"
                        , { explanation := "国民经济和社会发展共同限定计划。" }
                      | NOUN "社会发展" .conj =>
                          model socialDevelopmentBinding : ObjectId := ⟨"cn.qualifier.socialDevelopment"⟩ =>
                            { explanation := "与国民经济并列限定计划。" }
                    | NOUN "计划" =>
                        model economicAndSocialDevelopmentPlanBinding : ObjectId := ⟨"cn.qualifier.economicAndSocialDevelopmentPlan"⟩ =>
                          { explanation := "调整的第一类依据是国民经济和社会发展计划。" }
                  | PUNCT "、"
                  | NOUN "国家预算" .conj =>
                      model stateBudgetBinding : ObjectId := ⟨"cn.qualifier.stateBudget"⟩ =>
                        { explanation := "调整的第二类依据是国家预算。" }
                | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜在执行过程中所必须作
                  | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在执行过程中
                    | ADP "在"
                      , { explanation := "引出计划或预算的执行过程。" }
                    | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜执行过程中
                      | NOUN "执行" =>
                          model implementationOfPlanOrBudgetBinding : ObjectId := ⟨"cn.qualifier.implementationOfPlanOrBudget"⟩ =>
                            { explanation := "调整须与该计划或预算的实际执行有关。" }
                      | NOUN "过程" =>
                          model courseOfImplementationBinding : ObjectId := ⟨"cn.qualifier.courseOfImplementation"⟩ =>
                            { explanation := "必须调整的需要出现在执行过程中。" }
                      | ADP "中"
                        , { explanation := "在执行过程中发生。" }
                  | PART "所"
                    , { explanation := "引出所必须作的调整。" }
                  | AUX "必须" =>
                      model requiredAdjustmentBinding : ObjectId := ⟨"cn.qualifier.requiredAdjustment"⟩ =>
                        { explanation := "部分调整必须在执行中确有必要。" }
                  | VERB "作" =>
                      model makeAdjustmentBinding : ObjectId := ⟨"cn.qualifier.makeAdjustment"⟩ =>
                        { explanation := "所必须作的是后面的部分调整方案。" }
                | PART "的"
                  , { explanation := "把必要性修饰接到调整方案。" }
              | ADJ "部分" .amod =>
                  model partialExtent2Binding : ObjectId := ⟨"cn.qualifier.partialExtent"⟩ =>
                    { explanation := "批准对象限于部分调整。" }
              | NOUN "调整方案" =>
                  model adjustmentProposalBinding : ObjectId := ⟨"cn.qualifier.adjustmentProposal"⟩ =>
                    { explanation := "审查批准的直接对象是调整方案，不是原计划或整份预算。" }
          | PUNCT "；"
        | VERB source "1[1].6"
          -- AI 层级原文：动词短语｜（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；
          | PUNCT "（六）"
          | VERB  -- AI 层级原文：动词短语｜监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作
            | VERB "监督" =>
                model superviseInstitutionalWorkBinding : ObjectId := ⟨"cn.action.superviseInstitutionalWork"⟩ =>
                  { explanation := "监督所列机关的工作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国务院、中央军事委员会、最高人民法院和最高人民检察院的工作
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院、中央军事委员会、最高人民法院和最高人民检察院的
                | NOUN  -- AI 层级原文：名词短语｜国务院、中央军事委员会、最高人民法院和最高人民检察院
                  | PROPN "国务院" =>
                      model premierInstitution : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution) =>
                        { explanation := "此处明指国务院这一机关。" }
                  | PUNCT "、"
                  | PROPN "中央军事委员会" .conj =>
                      model militaryChairInstitution : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.militaryChairInstitution) =>
                        { explanation := "此处明指中央军事委员会这一机关。" }
                  | PUNCT "、"
                  | PROPN "国家监察委员会" .conj retained_from .amended2018 =>
                      model directorInstitution : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.directorInstitution) =>
                        { explanation := "此处明指国家监察委员会这一机关。" }
                  | PUNCT "、" retained_from .amended2018
                  | PROPN "最高人民法院" .conj =>
                      model courtInstitution : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.courtInstitution) =>
                        { explanation := "此处明指最高人民法院这一机关。" }
                  | CCONJ "和"
                    , { explanation := "继续列举职务监督所涉及的机关。" }
                  | PROPN "最高人民检察院" .conj =>
                      model procuratorInstitution : CnLaw.Objects.ObjectRef := (.object CnLaw.Semantics.Constitution.StateInstitution.powers.procuratorInstitution) =>
                        { explanation := "此处明指最高人民检察院这一机关。" }
                | PART "的"
                  , { explanation := "所列机关共同限定工作。" }
              | NOUN "工作" =>
                  model institutionalWorkBinding : ObjectId := ⟨"cn.qualifier.institutionalWork"⟩ =>
                    { explanation := "监督对象是明列机关的工作。" }
          | PUNCT "；"
        | VERB source "1[1].7"
          -- AI 层级原文：动词短语｜（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；
          | PUNCT "（七）"
          | VERB  -- AI 层级原文：动词短语｜撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令
            | VERB "撤销" =>
                model annulStateCouncilInstrumentBinding : ObjectId := ⟨"cn.action.annulStateCouncilInstrument"⟩ =>
                  { explanation := "撤销同上位法相抵触的国务院文件。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国务院制定的同宪法、法律相抵触的行政法规、决定和命令
              | S .adjunction .acl  -- AI 层级原文：从句·修饰｜国务院制定的
                , { description := "制定机关限定待撤销的每种文件。", adjunctDistribution := .distributive }
                | VERB  -- AI 层级原文：动词短语｜国务院制定
                  | PROPN "国务院" .nsubj =>
                      model premierInstitution2 := powers.premierInstitution =>
                        { explanation := "此处明指国务院这一机关。" }
                  | VERB "制定" =>
                      model enactingBody3Binding : ObjectId := ⟨"cn.qualifier.enactingBody"⟩ =>
                        { explanation := "本分支所修饰的是既有规范的制定行为。" }
                | PART "的"
                  , { explanation := "制定机关限定待撤销的文件。" }
              | S .adjunction .acl  -- AI 层级原文：从句·修饰｜同宪法、法律相抵触的
                , { description := "各文种分别受抵触条件限定。", adjunctDistribution := .distributive }
                | VERB  -- AI 层级原文：动词短语｜同宪法、法律相抵触
                  | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同宪法、法律
                    | ADP "同"
                      , { explanation := "引出抵触的对照规范。" }
                    | NOUN .obl  -- AI 层级原文：名词短语｜宪法、法律
                      | NOUN "宪法" =>
                          use_term constitutionalSupremacy.constitutionTerm as constitution7_1 =>
                            { explanation := "此处引用宪法。" }
                      | PUNCT "、"
                      | NOUN "法律" .conj =>
                          use_term constitutionalSupremacy.nationalLawTerm as nationalLaw7_2 =>
                            { explanation := "此处引用法律，保留本项对范围的限定。" }
                  | VERB "相抵触" =>
                      model conflictingInstrumentBinding : ObjectId := ⟨"cn.qualifier.conflictingInstrument"⟩ =>
                        { explanation := "以国务院文件与宪法或法律相抵触为对象条件。" }
                | PART "的"
                  , { explanation := "抵触条件限定所列文件。" }
              | NOUN  -- AI 层级原文：名词短语｜行政法规、决定和命令
                | NOUN "行政法规" =>
                    model administrativeRegulationBinding : ObjectId := ⟨"cn.qualifier.administrativeRegulation"⟩ =>
                      { explanation := "国务院所制定的行政法规。" }
                | PUNCT "、"
                | NOUN "决定" .conj =>
                    model stateCouncilDecisionBinding : ObjectId := ⟨"cn.qualifier.stateCouncilDecision"⟩ =>
                      { explanation := "国务院所制定的决定。" }
                | CCONJ "和"
                  , { explanation := "并列国务院的决定和命令。" }
                | NOUN "命令" .conj =>
                    model stateCouncilOrderBinding : ObjectId := ⟨"cn.qualifier.stateCouncilOrder"⟩ =>
                      { explanation := "国务院所制定的命令。" }
          | PUNCT "；"
        | VERB source "1[1].8"
          -- AI 层级原文：动词短语｜（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；
          | PUNCT "（八）"
          | VERB
            -- AI 层级原文：动词短语｜撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议
            | VERB "撤销" =>
                model annulLocalInstrumentBinding : ObjectId := ⟨"cn.action.annulLocalInstrument"⟩ =>
                  { explanation := "撤销同上位法相抵触的地方文件。" }
            | NOUN .obj
              -- AI 层级原文：名词短语｜省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议
              | S .adjunction .acl  -- AI 层级原文：从句·修饰｜省、自治区、直辖市国家权力机关制定的
                , { description := "制定者限定每种地方文书。", adjunctDistribution := .distributive }
                | VERB  -- AI 层级原文：动词短语｜省、自治区、直辖市国家权力机关制定
                  | NOUN .nsubj  -- AI 层级原文：名词短语｜省、自治区、直辖市国家权力机关
                    | NOUN .adjunction .nmod
                      | NOUN "省" =>
                          model provinceBinding : ObjectId := ⟨"cn.qualifier.province"⟩ =>
                            { explanation := "地区范围之一为省。" }
                      | PUNCT "、"
                      | NOUN "自治区" .conj =>
                          model autonomousRegionBinding : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩ =>
                            { explanation := "地区范围之一为自治区。" }
                      | PUNCT "、"
                      | NOUN "直辖市" .conj =>
                          model directMunicipalityBinding : ObjectId := ⟨"cn.qualifier.directMunicipality"⟩ =>
                            { explanation := "地区范围之一为直辖市。" }
                    | NOUN "国家权力机关" =>
                        model localStatePowerOrganBinding : ObjectId := ⟨"cn.qualifier.localStatePowerOrgan"⟩ =>
                          { explanation := "限于省级明列地区的国家权力机关。" }
                  | VERB "制定" =>
                      model enactingBody4Binding : ObjectId := ⟨"cn.qualifier.enactingBody"⟩ =>
                        { explanation := "本分支所修饰的是既有规范的制定行为。" }
                | PART "的"
                  , { explanation := "制定者限定后面的地方文件。" }
              | S .adjunction .acl  -- AI 层级原文：从句·修饰｜同宪法、法律和行政法规相抵触的
                , { description := "抵触条件分别限定地方文书。", adjunctDistribution := .distributive }
                | VERB  -- AI 层级原文：动词短语｜同宪法、法律和行政法规相抵触
                  | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同宪法、法律和行政法规
                    | ADP "同"
                      , { explanation := "引出上位规范。" }
                    | NOUN .obl  -- AI 层级原文：名词短语｜宪法、法律和行政法规
                      | NOUN "宪法" =>
                          use_term constitutionalSupremacy.constitutionTerm as constitution8_1 =>
                            { explanation := "此处引用宪法。" }
                      | PUNCT "、"
                      | NOUN "法律" .conj =>
                          use_term constitutionalSupremacy.nationalLawTerm as nationalLaw8_2 =>
                            { explanation := "此处引用法律，保留本项对范围的限定。" }
                      | CCONJ "和"
                        , { explanation := "行政法规与宪法和法律并列。" }
                      | NOUN "行政法规" .conj =>
                          model administrativeRegulation2Binding : ObjectId := ⟨"cn.qualifier.administrativeRegulation"⟩ =>
                            { explanation := "地方文件的对照规范包括行政法规。" }
                  | VERB "相抵触" =>
                      model conflictingInstrument2Binding : ObjectId := ⟨"cn.qualifier.conflictingInstrument"⟩ =>
                        { explanation := "以地方文件同宪法、法律或行政法规相抵触为对象条件。" }
                | PART "的"
                  , { explanation := "抵触条件限定地方文件。" }
              | NOUN  -- AI 层级原文：名词短语｜地方性法规和决议
                | NOUN "地方性法规" =>
                    model localRegulationBinding : ObjectId := ⟨"cn.qualifier.localRegulation"⟩ =>
                      { explanation := "第一类撤销对象为地方性法规。" }
                | CCONJ "和"
                  , { explanation := "地方性法规与决议并列。" }
                | NOUN "决议" .conj =>
                    model localResolutionBinding : ObjectId := ⟨"cn.qualifier.localResolution"⟩ =>
                      { explanation := "第二类撤销对象为决议。" }
          | PUNCT "；"
        | VERB source "1[1].9"
          -- AI 层级原文：动词短语｜（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；
          | PUNCT "（九）"
          | VERB
            -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
              | ADP "在"
                , { explanation := "引出闭会条件。" }
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress5 =>
                  { explanation := "此处对象是全国人大，而非常委会。" }
              | NOUN "闭会" =>
                  model congressInRecess3Binding : ObjectId := ⟨"cn.qualifier.congressInRecess"⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。" }
              | NOUN "期间" =>
                  model boundedRecessPeriod3Binding : ObjectId := ⟨"cn.qualifier.boundedRecessPeriod"⟩ =>
                    { explanation := "本项条件限定于闭会期间。" }
            | PUNCT "，"
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据国务院总理的提名
              | ADP "根据"
                , { explanation := "引出本次提名。" }
              | NOUN  -- AI 层级原文：名词短语｜国务院总理的提名
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院总理的
                  | NOUN  -- AI 层级原文：名词短语｜国务院总理
                    | PROPN "国务院" =>
                        model premierInstitution3 := powers.premierInstitution =>
                          { explanation := "此处明指国务院这一机关。" }
                    | NOUN "总理" =>
                        model premierOffice : ObjectId := ⟨"cn.office.premier"⟩ =>
                          { explanation := "提名人是国务院总理。" }
                  | PART "的"
                    , { explanation := "总理限定提名的来源。" }
                | NOUN "提名" =>
                    model nominationForThisAppointmentBinding : ObjectId := ⟨"cn.qualifier.nominationForThisAppointment"⟩ =>
                      { explanation := "证据须是本次总理提名。" }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseCabinetNomineeBinding : ObjectId := ⟨"cn.action.chooseCabinetNominee"⟩ =>
                  { explanation := "在闭会及总理提名条件下决定本项职位人选。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜部长、委员会主任、审计长、秘书长的人选
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜部长、委员会主任、审计长、秘书长的
                | NOUN "部长" =>
                    model ministerOffice : ObjectId := ⟨"cn.office.minister"⟩ =>
                      { explanation := "明列人选之一。" }
                | PUNCT "、"
                | NOUN "委员会主任" .conj =>
                    model commissionDirectorOffice : ObjectId := ⟨"cn.office.commissionDirector"⟩ =>
                      { explanation := "明列人选之一。" }
                | PUNCT "、"
                | NOUN "审计长" .conj =>
                    model auditorGeneralOffice : ObjectId := ⟨"cn.office.auditorGeneral"⟩ =>
                      { explanation := "明列人选之一。" }
                | PUNCT "、"
                | NOUN "秘书长" .conj =>
                    model secretaryGeneralOffice : ObjectId := ⟨"cn.office.secretaryGeneral"⟩ =>
                      { explanation := "明列人选之一。" }
                | PART "的"
                  , { explanation := "共同限定人选的职位。" }
              | NOUN "人选" =>
                  model personToBeChosenBinding : ObjectId := ⟨"cn.qualifier.personToBeChosen"⟩ =>
                    { explanation := "只决定所列职位的人选。" }
          | PUNCT "；"
        | VERB source "1[1].10"
          -- AI 层级原文：动词短语｜（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；
          | PUNCT "（十）"
          | VERB
            -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
              | ADP "在"
                , { explanation := "引出闭会条件。" }
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress6 =>
                  { explanation := "此处对象是全国人大，而非常委会。" }
              | NOUN "闭会" =>
                  model congressInRecess4Binding : ObjectId := ⟨"cn.qualifier.congressInRecess"⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。" }
              | NOUN "期间" =>
                  model boundedRecessPeriod4Binding : ObjectId := ⟨"cn.qualifier.boundedRecessPeriod"⟩ =>
                    { explanation := "本项条件限定于闭会期间。" }
            | PUNCT "，"
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据中央军事委员会主席的提名
              | ADP "根据"
                , { explanation := "引出主席提名。" }
              | NOUN  -- AI 层级原文：名词短语｜中央军事委员会主席的提名
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中央军事委员会主席的
                  | NOUN  -- AI 层级原文：名词短语｜中央军事委员会主席
                    | PROPN "中央军事委员会" =>
                        model militaryChairInstitution2 := powers.militaryChairInstitution =>
                          { explanation := "此处明指中央军事委员会这一机关。" }
                    | NOUN "主席" =>
                        model militaryChairOffice : ObjectId := ⟨"cn.office.militaryChair"⟩ =>
                          { explanation := "提名人是中央军事委员会主席。" }
                  | PART "的"
                    , { explanation := "军委主席限定提名来源。" }
                | NOUN "提名" =>
                    model nominationForThisAppointment2Binding : ObjectId := ⟨"cn.qualifier.nominationForThisAppointment"⟩ =>
                      { explanation := "证据须是本次军委主席提名。" }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseMilitaryNomineeBinding : ObjectId := ⟨"cn.action.chooseMilitaryNominee"⟩ =>
                  { explanation := "在闭会及军委主席提名条件下决定其他组成人员人选。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜中央军事委员会其他组成人员的人选
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中央军事委员会其他组成人员的
                | PROPN "中央军事委员会" =>
                    model militaryChairInstitution3 := powers.militaryChairInstitution =>
                      { explanation := "此处明指中央军事委员会这一机关。" }
                | DET "其他" =>
                    model otherMilitaryMembersBinding : ObjectId := ⟨"cn.qualifier.otherMilitaryMembers"⟩ =>
                      { explanation := "排除中央军事委员会主席。" }
                | NOUN "组成人员" =>
                    model otherMilitaryMembers2Binding : ObjectId := ⟨"cn.qualifier.otherMilitaryMembers"⟩ =>
                      { explanation := "人选限军委其他组成人员。" }
                | PART "的"
                  , { explanation := "其他组成人员限定人选职位。" }
              | NOUN "人选" =>
                  model personToBeChosen2Binding : ObjectId := ⟨"cn.qualifier.personToBeChosen"⟩ =>
                    { explanation := "只决定军委其他组成人员的人选。" }
          | PUNCT "；"
        | VERB retained_from .amended2018 source "1[1].11"
          -- AI 层级原文：动词短语｜（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；

          | PUNCT "（十一）"
          | VERB  -- AI 层级原文：动词短语｜根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据国家监察委员会主任的提请
              | ADP "根据"
                , { explanation := "引出国家监察委员会主任提请。" }
              | NOUN  -- AI 层级原文：名词短语｜国家监察委员会主任的提请
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家监察委员会主任的
                  | NOUN  -- AI 层级原文：名词短语｜国家监察委员会主任
                    | PROPN "国家监察委员会" .nmod =>
                        model directorInstitution2 := powers.directorInstitution =>
                          { explanation := "此处明指国家监察委员会这一机关。" }
                    | NOUN "主任" =>
                        model supervisionSubmitter : ObjectId := ⟨"cn.office.supervisionDirector"⟩ =>
                          { explanation := "提请主体是国家监察委员会主任。" }
                  | PART "的"
                    , { explanation := "主任限定提请来源。" }
                | NOUN "提请" =>
                    model supervisionSubmission : ObjectId := ⟨"cn.constitution.art67.supervisionSubmission"⟩ =>
                      { explanation := "监察委主任的提请须针对这次任免。" }
            | PUNCT "，"
            | VERB "任免" =>
                model directSupervisionAppointmentBinding : ObjectId := ⟨"cn.action.appointAndRemoveSupervisionOfficials"⟩ =>
                  { explanation := "该项由常委会直接任免所列两种职务，不是全国人大选举监察委主任。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国家监察委员会副主任、委员
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家监察委员会
                , { description := "该机关分别限定副主任与委员。", adjunctDistribution := .distributive }
                | PROPN "国家监察委员会" =>
                    model directorInstitution3 := powers.directorInstitution =>
                      { explanation := "此处明指国家监察委员会这一机关。" }
              | NOUN  -- AI 层级原文：名词短语｜副主任、委员
                | NOUN "副主任" =>
                    model supervisionDeputyDirectorBinding : ObjectId := ⟨"cn.qualifier.supervisionDeputyDirector"⟩ =>
                      { explanation := "国家监察委员会的副主任。" }
                | PUNCT "、"
                | NOUN "委员" .conj =>
                    model supervisionMemberBinding : ObjectId := ⟨"cn.qualifier.supervisionMember"⟩ =>
                      { explanation := "国家监察委员会的委员。" }
          | PUNCT "；"
        | VERB source "1[1].11" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；
            source "1[1].12" retained_from .amended2018
          | PUNCT "（十一）" through .amended2004
          | PUNCT "（十二）" retained_from .amended2018
          | VERB
            -- AI 层级原文：动词短语｜根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据最高人民法院院长的提请
              | ADP "根据"
                , { explanation := "引出最高人民法院院长的提请。" }
              | NOUN  -- AI 层级原文：名词短语｜最高人民法院院长的提请
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜最高人民法院院长的
                  | NOUN  -- AI 层级原文：名词短语｜最高人民法院院长
                    | PROPN "最高人民法院" .nmod =>
                        model courtInstitution2 := powers.courtInstitution =>
                          { explanation := "此处明指最高人民法院这一机关。" }
                    | NOUN "院长" =>
                        model courtSubmitter : ObjectId := ⟨"cn.office.courtPresident"⟩ =>
                          { explanation := "提请主体是最高人民法院院长。" }
                  | PART "的"
                    , { explanation := "院长限定提请来源。" }
                | NOUN "提请" =>
                    model courtSubmission : ObjectId := ⟨"cn.constitution.art67.courtSubmission"⟩ =>
                      { explanation := "法院院长的提请只约束本次法院人事事项。" }
            | PUNCT "，"
            | VERB "任免" =>
                model directCourtAppointmentBinding : ObjectId := ⟨"cn.action.appointAndRemoveCourtOfficials"⟩ =>
                  { explanation := "该项是直接任免，不是批准或选举。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜最高人民法院副院长、审判员、审判委员会委员和军事法院院长
              | NOUN  -- AI 层级原文：名词短语｜最高人民法院副院长
                | PROPN "最高人民法院" .nmod =>
                    model courtInstitution3 := powers.courtInstitution =>
                      { explanation := "此处明指最高人民法院这一机关。" }
                | NOUN "副院长" =>
                    model supremeCourtDeputyPresidentBinding : ObjectId := ⟨"cn.qualifier.supremeCourtDeputyPresident"⟩ =>
                      { explanation := "最高人民法院副院长。" }
              | PUNCT "、"
              | NOUN "审判员" .conj =>
                  model supremeCourtJudgeBinding : ObjectId := ⟨"cn.qualifier.supremeCourtJudge"⟩ =>
                    { explanation := "最高人民法院审判员。" }
              | PUNCT "、"
              | NOUN .conj  -- AI 层级原文：名词短语｜审判委员会委员
                | NOUN "审判委员会" .nmod =>
                    model supremeCourtJudicialCommitteeBinding : ObjectId := ⟨"cn.qualifier.supremeCourtJudicialCommittee"⟩ =>
                      { explanation := "限定随后所列委员的委员会。" }
                | NOUN "委员" =>
                    model supremeCourtJudicialCommitteeMemberBinding : ObjectId := ⟨"cn.qualifier.supremeCourtJudicialCommitteeMember"⟩ =>
                      { explanation := "最高人民法院审判委员会委员。" }
              | CCONJ "和"
                , { explanation := "军事法院院长与前列最高人民法院职位同属这一任免分句。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜军事法院院长
                | PROPN "军事法院" .nmod =>
                    model militaryCourtBinding : ObjectId := ⟨"cn.qualifier.militaryCourt"⟩ =>
                      { explanation := "后项院长所在的军事法院。" }
                | NOUN "院长" =>
                    model militaryCourtPresidentBinding : ObjectId := ⟨"cn.qualifier.militaryCourtPresident"⟩ =>
                      { explanation := "军事法院院长。" }
          | PUNCT "；"
        | VERB source "1[1].12" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；
            source "1[1].13" retained_from .amended2018
          | PUNCT "（十二）" through .amended2004
          | PUNCT "（十三）" retained_from .amended2018
          | VERB
            -- AI 层级原文：动词短语｜根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据最高人民检察院检察长的提请
              | ADP "根据"
                , { explanation := "引出最高人民检察院检察长提请。" }
              | NOUN  -- AI 层级原文：名词短语｜最高人民检察院检察长的提请
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜最高人民检察院检察长的
                  | NOUN  -- AI 层级原文：名词短语｜最高人民检察院检察长
                    | PROPN "最高人民检察院" .nmod =>
                        model procuratorInstitution2 := powers.procuratorInstitution =>
                          { explanation := "此处明指最高人民检察院这一机关。" }
                    | NOUN "检察长" =>
                        model procuratorSubmitter : ObjectId := ⟨"cn.office.procuratorGeneral"⟩ =>
                          { explanation := "第一分句明示最高人民检察院检察长，不是检察院或省级检察长。" }
                  | PART "的"
                    , { explanation := "检察长限定提请的来源。" }
                | NOUN "提请" =>
                    model procuratorSubmission : ObjectId := ⟨"cn.constitution.art67.procuratorSubmission"⟩ =>
                      { explanation := "第一分句的特定提请须针对本次所列职务的直接任免。" }
            | PUNCT "，"
            | VERB "任免" =>
                model directProcuratorAppointmentBinding : ObjectId := ⟨"cn.action.appointAndRemoveProcuratorialOfficials"⟩ =>
                  { explanation := "第一分句的直接任免不同于第二分句的批准。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长
              | NOUN  -- AI 层级原文：名词短语｜最高人民检察院副检察长
                | PROPN "最高人民检察院" .nmod =>
                    model procuratorInstitution3 := powers.procuratorInstitution =>
                      { explanation := "此处明指最高人民检察院这一机关。" }
                | NOUN "副检察长" =>
                    model procuratorDeputy : ObjectId := ⟨"cn.constitution.art67.procuratorDeputy"⟩ =>
                      { explanation := "最高人民检察院副检察长。" }
              | PUNCT "、"
              | NOUN "检察员" .conj =>
                  model procurator : ObjectId := ⟨"cn.constitution.art67.procurator"⟩ =>
                    { explanation := "本项明列检察员。" }
              | PUNCT "、"
              | NOUN .conj  -- AI 层级原文：名词短语｜检察委员会委员
                | NOUN "检察委员会" .nmod =>
                    model supremeProcuratorateCommitteeBinding : ObjectId := ⟨"cn.qualifier.supremeProcuratorateCommittee"⟩ =>
                      { explanation := "限定随后所列委员的委员会。" }
                | NOUN "委员" =>
                    model procuratorialCommittee : ObjectId := ⟨"cn.constitution.art67.procuratorialCommittee"⟩ =>
                      { explanation := "最高人民检察院检察委员会委员。" }
              | CCONJ "和"
                , { explanation := "军事检察院检察长与前列职位同属直接任免路线。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜军事检察院检察长
                | PROPN "军事检察院" .nmod =>
                    model militaryProcuratorateBinding : ObjectId := ⟨"cn.qualifier.militaryProcuratorate"⟩ =>
                      { explanation := "限定随后所列检察长的机关。" }
                | NOUN "检察长" =>
                    model militaryProcuratorHead : ObjectId := ⟨"cn.constitution.art67.militaryProcuratorHead"⟩ =>
                      { explanation := "军事检察院检察长，不是省级检察长。" }
          | PUNCT "，"
          | CCONJ "并且"
            , { explanation := "承接另一条批准路线，不把前句的提请移给本句。" }
          | VERB .conj  -- AI 层级原文：动词短语｜批准省、自治区、直辖市的人民检察院检察长的任免
            | VERB "批准" =>
                model approveProvincialAppointmentBinding : ObjectId := ⟨"cn.action.approveProvincialProcuratorAppointmentOrRemoval"⟩ =>
                  { explanation := "第二分句行使批准权，不替代地方的具体任免。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜省、自治区、直辖市的人民检察院检察长的任免
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的人民检察院检察长的
                | NOUN  -- AI 层级原文：名词短语｜省、自治区、直辖市的人民检察院检察长
                  | NOUN .adjunction .nmod
                    | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、自治区、直辖市的
                      | NOUN "省" =>
                          model province2Binding : ObjectId := ⟨"cn.qualifier.province"⟩ =>
                            { explanation := "地区范围之一为省。" }
                      | PUNCT "、"
                      | NOUN "自治区" .conj =>
                          model autonomousRegion2Binding : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩ =>
                            { explanation := "地区范围之一为自治区。" }
                      | PUNCT "、"
                      | NOUN "直辖市" .conj =>
                          model directMunicipality2Binding : ObjectId := ⟨"cn.qualifier.directMunicipality"⟩ =>
                            { explanation := "地区范围之一为直辖市。" }
                      | PART "的"
                        , { explanation := "三个省级地区共同限定其人民检察院。" }
                    | NOUN "人民检察院" =>
                        model provincialProcuratorateBinding : ObjectId := ⟨"cn.qualifier.provincialProcuratorate"⟩ =>
                          { explanation := "省、自治区、直辖市的人民检察院。" }
                  | NOUN "检察长" =>
                      model provincialProcuratorOffice : ObjectId := ⟨"cn.constitution.art67.provincialProcuratorOffice"⟩ =>
                        { explanation := "省、自治区、直辖市的人民检察院检察长，不能与军事检察院检察长互用。" }
                | PART "的"
                  , { explanation := "地方检察长限定批准所涉的任免。" }
              | NOUN "任免" =>
                  model underlyingProvincialAppointment : ObjectId := ⟨"cn.constitution.art67.underlyingProvincialAppointment"⟩ =>
                    { explanation := "本次被批准的省级检察长任免事项；不得以别案、别职或中央直接任免代入。" }
          | PUNCT "；"
        | VERB source "1[1].13" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十三）决定驻外全权代表的任免；
            source "1[1].14" retained_from .amended2018
          | PUNCT "（十三）" through .amended2004
          | PUNCT "（十四）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定驻外全权代表的任免
            | VERB "决定" =>
                model decideForeignRepresentativeAppointmentBinding : ObjectId := ⟨"cn.action.decideForeignRepresentativeAppointment"⟩ =>
                  { explanation := "决定驻外全权代表的任免。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜驻外全权代表的任免
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜驻外全权代表的
                | NOUN "驻外全权代表" =>
                    model plenipotentiaryRepresentativeAbroadBinding : ObjectId := ⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩ =>
                      { explanation := "明列的驻外全权代表。" }
                | PART "的"
                  , { explanation := "代表限定所决定的任免对象。" }
              | NOUN "任免" =>
                  model underlyingAppointmentAndRemovalBinding : ObjectId := ⟨"cn.qualifier.underlyingAppointmentAndRemoval"⟩ =>
                    { explanation := "作为决定对象的任免。" }
          | PUNCT "；"
        | VERB source "1[1].14" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十四）决定同外国缔结的条约和重要协定的批准和废除；
            source "1[1].15" retained_from .amended2018
          | PUNCT "（十四）" through .amended2004
          | PUNCT "（十五）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定同外国缔结的条约和重要协定的批准和废除
            | VERB "决定" =>
                model decideTreatyActionBinding : ObjectId := ⟨"cn.action.decideTreatyAction"⟩ =>
                  { explanation := "决定同外国缔结的条约和重要协定的批准和废除。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定的批准和废除
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜同外国缔结的条约和重要协定的
                , { description := "两类文书均为批准和废除的对象。", adjunctDistribution := .distributive }
                | NOUN  -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定
                  | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜同外国缔结的
                    , { description := "缔结相对方分别限定条约和重要协定。", adjunctDistribution := .distributive }
                    | VERB  -- AI 层级原文：动词短语｜同外国缔结
                      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同外国
                        | ADP "同"
                          , { explanation := "引出缔结相对方。" }
                        | NOUN "外国" .obl =>
                            model foreignCounterpartyBinding : ObjectId := ⟨"cn.qualifier.foreignCounterparty"⟩ =>
                              { explanation := "缔约相对方是外国。" }
                      | VERB "缔结" =>
                          model concludedWithForeignStateBinding : ObjectId := ⟨"cn.qualifier.concludedWithForeignState"⟩ =>
                            { explanation := "共同限定条约和重要协定。" }
                    | PART "的"
                      , { explanation := "缔结条件限定条约和重要协定。" }
                  | NOUN  -- AI 层级原文：名词短语｜条约和重要协定
                    | NOUN "条约" =>
                        model treatyBinding : ObjectId := ⟨"cn.qualifier.treaty"⟩ =>
                          { explanation := "第一类缔约文书。" }
                    | CCONJ "和"
                      , { explanation := "同一决定范围下的两种文书。" }
                    | NOUN .conj  -- AI 层级原文：名词短语｜重要协定
                      | ADJ "重要" .amod =>
                          model importantAgreementBinding : ObjectId := ⟨"cn.qualifier.importantAgreement"⟩ =>
                            { explanation := "重要只修饰协定。" }
                      | NOUN "协定" =>
                          model agreementBinding : ObjectId := ⟨"cn.qualifier.agreement"⟩ =>
                            { explanation := "第二类缔约文书是重要协定。" }
                | PART "的"
                  , { explanation := "所列文书共同限定批准和废除。" }
              | NOUN  -- AI 层级原文：名词短语｜批准和废除
                | NOUN "批准" =>
                    model approvalOfAgreementBinding : ObjectId := ⟨"cn.qualifier.approvalOfAgreement"⟩ =>
                      { explanation := "决定事项之一是批准。" }
                | CCONJ "和"
                  , { explanation := "两项处理方式并列。" }
                | NOUN "废除" .conj =>
                    model abrogationOfAgreementBinding : ObjectId := ⟨"cn.qualifier.abrogationOfAgreement"⟩ =>
                      { explanation := "决定事项之一是废除。" }
          | PUNCT "；"
        | VERB source "1[1].15" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十五）规定军人和外交人员的衔级制度和其他专门衔级制度；
            source "1[1].16" retained_from .amended2018
          | PUNCT "（十五）" through .amended2004
          | PUNCT "（十六）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜规定军人和外交人员的衔级制度和其他专门衔级制度
            | VERB "规定" =>
                model prescribeRankSystemsBinding : ObjectId := ⟨"cn.action.prescribeRankSystems"⟩ =>
                  { explanation := "规定明列或其他专门衔级制度。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜军人和外交人员的衔级制度和其他专门衔级制度
              | NOUN  -- AI 层级原文：名词短语｜军人和外交人员的衔级制度
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜军人和外交人员的
                  | NOUN  -- AI 层级原文：名词短语｜军人和外交人员
                    | NOUN "军人" =>
                        model militaryPersonnelBinding : ObjectId := ⟨"cn.qualifier.militaryPersonnel"⟩ =>
                          { explanation := "衔级制度的第一类适用人员。" }
                    | CCONJ "和"
                      , { explanation := "两类人员共同限定其衔级制度。" }
                    | NOUN "外交人员" .conj =>
                        model diplomaticPersonnelBinding : ObjectId := ⟨"cn.qualifier.diplomaticPersonnel"⟩ =>
                          { explanation := "衔级制度的第二类适用人员。" }
                  | PART "的"
                    , { explanation := "人员限定衔级制度。" }
                | NOUN "衔级制度" =>
                    model rankSystemBinding : ObjectId := ⟨"cn.qualifier.rankSystem"⟩ =>
                      { explanation := "为军人和外交人员规定的衔级制度。" }
              | CCONJ "和"
                , { explanation := "连接明列衔级制度和其他专门制度。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜其他专门衔级制度
                | DET "其他" =>
                    model otherSpecialRanksBinding : ObjectId := ⟨"cn.qualifier.otherSpecialRanks"⟩ =>
                      { explanation := "加入其他专门衔级制度。" }
                | ADJ "专门" .amod, { explanation := "限定其他专门衔级制度。" }
                | NOUN "衔级制度" =>
                    model specialRankSystem2Binding : ObjectId := ⟨"cn.qualifier.specialRankSystem"⟩ =>
                      { explanation := "保留其他专门衔级制度。" }
          | PUNCT "；"
        | VERB source "1[1].16" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十六）规定和决定授予国家的勋章和荣誉称号；
            source "1[1].17" retained_from .amended2018
          | PUNCT "（十六）" through .amended2004
          | PUNCT "（十七）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜规定和决定授予国家的勋章和荣誉称号
            | VERB  -- AI 层级原文：动词短语｜规定和决定
              | VERB "规定" =>
                  model prescribeAwardsBinding : ObjectId := ⟨"cn.action.prescribeAwards"⟩ =>
                    { explanation := "规定国家勋章和荣誉称号的授予。" }
              | CCONJ "和"
                , { explanation := "规定与决定共享授予对象。" }
              | VERB "决定" .conj =>
                  model decideAwardsBinding : ObjectId := ⟨"cn.action.decideAwards"⟩ =>
                    { explanation := "决定授予国家勋章和荣誉称号。" }
            | VERB .xcomp  -- AI 层级原文：动词短语｜授予国家的勋章和荣誉称号
              | VERB "授予" =>
                  model awardBestowalBinding : ObjectId := ⟨"cn.qualifier.awardBestowal"⟩ =>
                    { explanation := "规定与决定均以授予为对象。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家的勋章和荣誉称号
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的
                  , { description := "国家限定勋章及荣誉称号。", adjunctDistribution := .distributive }
                  | NOUN "国家" =>
                      model nationalAwardBinding : ObjectId := ⟨"cn.qualifier.nationalAward"⟩ =>
                        { explanation := "限定国家级勋章和荣誉称号。" }
                  | PART "的"
                    , { explanation := "国家限定勋章及荣誉称号。" }
                | NOUN  -- AI 层级原文：名词短语｜勋章和荣誉称号
                  | NOUN "勋章" =>
                      model nationalMedalBinding : ObjectId := ⟨"cn.qualifier.nationalMedal"⟩ =>
                        { explanation := "授予对象之一。" }
                  | CCONJ "和"
                    , { explanation := "连接两类国家荣誉。" }
                  | NOUN "荣誉称号" .conj =>
                      model honoraryTitleBinding : ObjectId := ⟨"cn.qualifier.honoraryTitle"⟩ =>
                        { explanation := "授予对象之一。" }
          | PUNCT "；"
        | VERB source "1[1].17" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十七）决定特赦；
            source "1[1].18" retained_from .amended2018
          | PUNCT "（十七）" through .amended2004
          | PUNCT "（十八）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定特赦
            | VERB "决定" =>
                model decideSpecialPardonBinding : ObjectId := ⟨"cn.action.decideSpecialPardon"⟩ =>
                  { explanation := "决定特赦。" }
            | NOUN "特赦" .obj =>
                model specialPardonBinding : ObjectId := ⟨"cn.qualifier.specialPardon"⟩ =>
                  { explanation := "该项明列决定特赦。" }
          | PUNCT "；"
        | VERB source "1[1].18" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十八）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；
            source "1[1].19" retained_from .amended2018
          | PUNCT "（十八）" through .amended2004
          | PUNCT "（十九）" retained_from .amended2018
          | VERB
            -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
              | ADP "在"
                , { explanation := "引出必要的闭会条件。" }
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress7 =>
                  { explanation := "此处对象是全国人大，而非常委会。" }
              | NOUN "闭会" =>
                  model congressInRecess5Binding : ObjectId := ⟨"cn.qualifier.congressInRecess"⟩ =>
                    { explanation := "全国人大闭会须针对实际行权时点核定。" }
              | NOUN "期间" =>
                  model boundedRecessPeriod5Binding : ObjectId := ⟨"cn.qualifier.boundedRecessPeriod"⟩ =>
                    { explanation := "本项条件限定于闭会期间。" }
            | PUNCT "，"
            | VERB .adjunction .advcl
              -- AI 层级原文：动词短语·修饰｜如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况
              | ADV "如果" =>
                  model ifCircumstanceBinding : ObjectId := ⟨"cn.qualifier.ifCircumstance"⟩ =>
                    { explanation := "引出第二层实体条件。" }
              | VERB "遇到" =>
                  model encounterTriggerBinding : ObjectId := ⟨"cn.qualifier.encounterTrigger"⟩ =>
                    { explanation := "须出现后列两个触发情形之一。" }
              | NOUN  -- AI 层级原文：名词短语｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况
                | NOUN .adjunction
                  -- AI 层级原文：名词短语·修饰｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的
                  | VERB  -- AI 层级原文：动词短语｜国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约
                    | VERB  -- AI 层级原文：动词短语｜国家遭受武装侵犯
                      | NOUN "国家" =>
                          model stateAsAffectedPartyBinding : ObjectId := ⟨"cn.qualifier.stateAsAffectedParty"⟩ =>
                            { explanation := "受侵犯的是国家。" }
                      | VERB "遭受" =>
                          model byArmedAttackBinding : ObjectId := ⟨"cn.qualifier.byArmedAttack"⟩ =>
                            { explanation := "国家遭受的情形须为武装侵犯。" }
                      | NOUN "武装侵犯" =>
                          model armedAttackBinding : ObjectId := ⟨"cn.qualifier.armedAttack"⟩ =>
                            { explanation := "第一个触发情形。" }
                    | CCONJ "或者" =>
                        model alternativeTriggersBinding : ObjectId := ⟨"cn.qualifier.alternativeTriggers"⟩ =>
                          { explanation := "武装侵犯与履约必要性为可替代的两支。" }
                    | VERB .conj  -- AI 层级原文：动词短语｜必须履行国际间共同防止侵略的条约
                      | AUX "必须" =>
                          model requiredTreatyPerformanceBinding : ObjectId := ⟨"cn.qualifier.requiredTreatyPerformance"⟩ =>
                            { explanation := "条约必须履行才构成这一支。" }
                      | VERB "履行" =>
                          model mustPerformTreatyBinding : ObjectId := ⟨"cn.qualifier.mustPerformTreaty"⟩ =>
                            { explanation := "须有履行相应条约的义务。" }
                      | NOUN  -- AI 层级原文：名词短语｜国际间共同防止侵略的条约
                        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国际间共同防止侵略的
                          | NOUN "国际间" =>
                              model internationalTreatyContextBinding : ObjectId := ⟨"cn.qualifier.internationalTreatyContext"⟩ =>
                                { explanation := "限定条约属于国际间共同防止侵略的安排。" }
                          | ADV "共同" =>
                              model collectiveInternationalPreventionBinding : ObjectId := ⟨"cn.qualifier.collectiveInternationalPrevention"⟩ =>
                                { explanation := "限定条约义务的共同防止侵略背景。" }
                          | VERB "防止" =>
                              model preventAggressionBinding : ObjectId := ⟨"cn.qualifier.preventAggression"⟩ =>
                                { explanation := "条约目的为防止侵略。" }
                          | NOUN "侵略" =>
                              model aggressionBinding : ObjectId := ⟨"cn.qualifier.aggression"⟩ =>
                                { explanation := "共同防止的对象是侵略。" }
                          | PART "的"
                            , { explanation := "条约目的限定到条约。" }
                        | NOUN "条约" =>
                            model collectivePreventionTreatyBinding : ObjectId := ⟨"cn.qualifier.collectivePreventionTreaty"⟩ =>
                              { explanation := "只有本项指明的条约履行义务属于第二个触发情形。" }
                  | PART "的"
                    , { explanation := "两种触发条件限定这里的情况。" }
                | NOUN "情况" =>
                    model qualifyingCircumstanceBinding : ObjectId := ⟨"cn.qualifier.qualifyingCircumstance"⟩ =>
                      { explanation := "只接受详列的任一触发情形。" }
            | PUNCT "，"
            | VERB "决定" =>
                model decideStateOfWarBinding : ObjectId := ⟨"cn.action.decideStateOfWar"⟩ =>
                  { explanation := "仅在本项两层条件成立时决定战争状态的宣布。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜战争状态的宣布
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜战争状态的
                | NOUN "战争状态" =>
                    model stateOfWarBinding : ObjectId := ⟨"cn.qualifier.stateOfWar"⟩ =>
                      { explanation := "决定对象是战争状态的宣布。" }
                | PART "的"
                  , { explanation := "战争状态限定宣布的对象。" }
              | NOUN "宣布" =>
                  model declarationOfStateOfWarBinding : ObjectId := ⟨"cn.qualifier.declarationOfStateOfWar"⟩ =>
                    { explanation := "宣布本身和决定权限是不同事实。" }
          | PUNCT "；"
        | VERB source "1[1].19" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十九）决定全国总动员或者局部动员；
            source "1[1].20" retained_from .amended2018
          | PUNCT "（十九）" through .amended2004
          | PUNCT "（二十）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定全国总动员或者局部动员
            | VERB "决定" =>
                model decideMobilizationBinding : ObjectId := ⟨"cn.action.decideMobilization"⟩ =>
                  { explanation := "分别保留全国总动员和局部动员。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜全国总动员或者局部动员
              | NOUN  -- AI 层级原文：名词短语｜全国总动员
                | ADJ "全国" .amod, { explanation := "限定第一分支为全国。" }
                | NOUN "总动员" =>
                    model nationalMobilization2Binding : ObjectId := ⟨"cn.qualifier.nationalMobilization"⟩ =>
                      { explanation := "该分支以全国总动员为对象。" }
              | CCONJ "或者" =>
                  model alternativeExtentBinding : ObjectId := ⟨"cn.qualifier.alternativeExtent"⟩ =>
                    { explanation := "全国总动员和局部动员为两个范围。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜局部动员
                | ADJ "局部" .amod, { explanation := "限定第二分支为局部。" }
                | NOUN "动员" =>
                    model partialMobilization2Binding : ObjectId := ⟨"cn.qualifier.partialMobilization"⟩ =>
                      { explanation := "该分支以局部动员为对象。" }
          | PUNCT "；"
        | VERB source "1[1].20" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（二十）决定全国或者个别省、自治区、直辖市的戒严；
            source "1[1].21" retained_from .amended2018
          | PUNCT "（二十）" through .amended2004
          | PUNCT "（二十一）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定全国或者个别省、自治区、直辖市的戒严
            | VERB "决定" =>
                model decideEmergencyStatusBinding : ObjectId := ⟨"cn.action.decideEmergencyStatus"⟩ =>
                  { explanation := "依本版对象区分戒严与进入紧急状态。" }
            | NOUN .obj through .amended1999
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国或者个别省、自治区、直辖市的
                | NOUN "全国" =>
                    model entireCountryBinding : ObjectId := ⟨"cn.qualifier.entireCountry"⟩ =>
                      { explanation := "全域分支是全国。" }
                | CCONJ "或者" =>
                    model alternativeExtent2Binding : ObjectId := ⟨"cn.qualifier.alternativeExtent"⟩ =>
                      { explanation := "分别保留全国与个别省级地区。" }
                | NOUN .conj  -- AI 层级原文：名词短语｜个别省、自治区、直辖市
                  | ADJ .adjunction .amod
                    , { description := "个别限定每类明列地区。", adjunctDistribution := .distributive }
                    | ADJ "个别" =>
                        model individualProvincialRegionsBinding : ObjectId := ⟨"cn.qualifier.individualProvincialRegions"⟩ =>
                          { explanation := "在省、自治区、直辖市三类中仅限个别。" }
                  | NOUN "省" =>
                      model province3Binding : ObjectId := ⟨"cn.qualifier.province"⟩ =>
                        { explanation := "地区范围之一为省。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      model autonomousRegion3Binding : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩ =>
                        { explanation := "地区范围之一为自治区。" }
                  | PUNCT "、"
                  | NOUN "直辖市" .conj =>
                      model directMunicipality3Binding : ObjectId := ⟨"cn.qualifier.directMunicipality"⟩ =>
                        { explanation := "地区范围之一为直辖市。" }
                | PART "的", { explanation := "地区范围限定旧版的戒严。" }
              | NOUN "戒严" =>
                  model martialLawBinding : ObjectId := ⟨"cn.qualifier.martialLaw"⟩ =>
                    { explanation := "旧版决定对象是戒严。" }
            | S .ccomp retained_from .amended2004
              | NOUN .nsubj  -- AI 层级原文：名词短语·修饰｜全国或者个别省、自治区、直辖市的
                | NOUN "全国" =>
                    model entireCountryBindingModern : ObjectId := ⟨"cn.qualifier.entireCountry"⟩ =>
                      { explanation := "全域分支是全国。" }
                | CCONJ "或者" =>
                    model alternativeExtent2BindingModern : ObjectId := ⟨"cn.qualifier.alternativeExtent"⟩ =>
                      { explanation := "分别保留全国与个别省级地区。" }
                | NOUN .conj  -- AI 层级原文：名词短语｜个别省、自治区、直辖市
                  | ADJ .adjunction .amod
                    , { description := "个别限定每类明列地区。", adjunctDistribution := .distributive }
                    | ADJ "个别" =>
                        model individualProvincialRegionsBindingModern : ObjectId := ⟨"cn.qualifier.individualProvincialRegions"⟩ =>
                          { explanation := "在省、自治区、直辖市三类中仅限个别。" }
                  | NOUN "省" =>
                      model province3BindingModern : ObjectId := ⟨"cn.qualifier.province"⟩ =>
                        { explanation := "地区范围之一为省。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      model autonomousRegion3BindingModern : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩ =>
                        { explanation := "地区范围之一为自治区。" }
                  | PUNCT "、"
                  | NOUN "直辖市" .conj =>
                      model directMunicipality3BindingModern : ObjectId := ⟨"cn.qualifier.directMunicipality"⟩ =>
                        { explanation := "地区范围之一为直辖市。" }
              | VERB
                | VERB "进入" =>
                    model entryIntoEmergencyBinding : ObjectId := ⟨"cn.qualifier.entryIntoEmergency"⟩ =>
                      { explanation := "修订后决定对象是进入紧急状态。" }
                | NOUN "紧急状态" .obj =>
                    model emergencyStatusBinding : ObjectId := ⟨"cn.qualifier.emergencyStatus"⟩ =>
                      { explanation := "2004 年起采用的法定状态。" }
          | PUNCT "；"
        | VERB source "1[1].21" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（二十一）全国人民代表大会授予的其他职权。
            source "1[1].22" retained_from .amended2018
          | PUNCT "（二十一）" through .amended2004
          | PUNCT "（二十二）" retained_from .amended2018
          | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会授予的其他职权
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜全国人民代表大会授予的
              | VERB  -- AI 层级原文：动词短语｜全国人民代表大会授予
                | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as congress8 =>
                    { explanation := "此处对象是全国人大，而非常委会。" }
                | VERB "授予" =>
                    model grantByCongressBinding : ObjectId := ⟨"cn.qualifier.grantByCongress"⟩ =>
                      { explanation := "其他职权须有全国人大的授予。" }
              | PART "的"
                , { explanation := "授予来源限定其他职权。" }
            | DET "其他" .det =>
                model onlyDelegatedOtherPowersBinding : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                  { explanation := "仅附着于全国人大确已授予的其他职权。" }
            | NOUN "职权" =>
                model delegatedPowerBinding : ObjectId := ⟨"cn.delegation.grantedByCongress"⟩ =>
                  { explanation := "常委会其余职权须由全国人大授予。" }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteePowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002

namespace CnLaw.Semantics.Constitution.Tests.PowerContract067
open CnLaw CnLaw.Objects CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteePowers
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def expected (e : Edition) : List (Nat × Lean.Name × ObjectId) :=
  let shift := if e == .amended2018 then 1 else 0
  [
    (1,`powers.interpretConstitutionBinding,⟨"cn.action.interpretConstitution"⟩),
    (1,`powers.superviseImplementationBinding,⟨"cn.action.superviseConstitutionImplementation"⟩),
    (2,`powers.enactStatuteBinding,⟨"cn.action.enactStatute"⟩),
    (2,`powers.amendStatuteBinding,⟨"cn.action.amendStatute"⟩),
    (3,`powers.supplementEnactedLawPartBinding,⟨"cn.action.supplementEnactedLawPart"⟩),
    (3,`powers.amendEnactedLawPartBinding,⟨"cn.action.amendEnactedLawPart"⟩),
    (4,`powers.interpretStatuteBinding,⟨"cn.action.interpretStatute"⟩),
    (5,`powers.reviewAdjustmentBinding,⟨"cn.action.reviewAdjustment"⟩),
    (5,`powers.approveAdjustmentBinding,⟨"cn.action.approveAdjustment"⟩),
    (6,`powers.superviseInstitutionalWorkBinding,⟨"cn.action.superviseInstitutionalWork"⟩),
    (7,`powers.annulStateCouncilInstrumentBinding,⟨"cn.action.annulStateCouncilInstrument"⟩),
    (8,`powers.annulLocalInstrumentBinding,⟨"cn.action.annulLocalInstrument"⟩),
    (9,`powers.chooseCabinetNomineeBinding,⟨"cn.action.chooseCabinetNominee"⟩),
    (10,`powers.chooseMilitaryNomineeBinding,⟨"cn.action.chooseMilitaryNominee"⟩)] ++
  (if e == .amended2018 then [(11,`powers.directSupervisionAppointmentBinding,⟨"cn.action.appointAndRemoveSupervisionOfficials"⟩)] else []) ++
  [
    (11+shift,`powers.directCourtAppointmentBinding,⟨"cn.action.appointAndRemoveCourtOfficials"⟩),
    (12+shift,`powers.directProcuratorAppointmentBinding,⟨"cn.action.appointAndRemoveProcuratorialOfficials"⟩),
    (12+shift,`powers.approveProvincialAppointmentBinding,⟨"cn.action.approveProvincialProcuratorAppointmentOrRemoval"⟩),
    (13+shift,`powers.decideForeignRepresentativeAppointmentBinding,⟨"cn.action.decideForeignRepresentativeAppointment"⟩),
    (14+shift,`powers.decideTreatyActionBinding,⟨"cn.action.decideTreatyAction"⟩),
    (15+shift,`powers.prescribeRankSystemsBinding,⟨"cn.action.prescribeRankSystems"⟩),
    (16+shift,`powers.prescribeAwardsBinding,⟨"cn.action.prescribeAwards"⟩),
    (16+shift,`powers.decideAwardsBinding,⟨"cn.action.decideAwards"⟩),
    (17+shift,`powers.decideSpecialPardonBinding,⟨"cn.action.decideSpecialPardon"⟩),
    (18+shift,`powers.decideStateOfWarBinding,⟨"cn.action.decideStateOfWar"⟩),
    (19+shift,`powers.decideMobilizationBinding,⟨"cn.action.decideMobilization"⟩),
    (20+shift,`powers.decideEmergencyStatusBinding,⟨"cn.action.decideEmergencyStatus"⟩)]

private def database := registryFor [article67]

private def checkActions (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article67.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let .ok actor := query s `powers.committee | return false
  let num := if e == .amended2018 then 22 else 21
  let witnesses := expected e
  if !(List.range num).all (fun i =>
      match list.cursor.powerItem (.sentence "1" 1 [i+1]) with
      | .ok item => item.subject.any (·.id == actor.id) && item.modality.modality == some .power
      | .error _ => false) then return false
  let .ok residual := list.cursor.powerItem (.sentence "1" 1 [num]) | return false
  let .ok basis := query s `powers.delegatedPowerBinding | return false
  let .ok extent := query s `powers.onlyDelegatedOtherPowersBinding | return false
  if !(residual.item.node.start ≤ basis.id && basis.id ≤ residual.item.id &&
    residual.item.node.start ≤ extent.id && extent.id ≤ residual.item.id &&
    basis.cursor.identity == some ⟨"cn.delegation.grantedByCongress"⟩ &&
    extent.cursor.binding.any (·.meaning == some (.enumerationExtent .nonExhaustive)) &&
    (list.cursor.powerItem (.sentence "1" 1 [num+1])).toOption.isNone) then return false
  return witnesses.all fun (number,name,identity) => Id.run do
    let .ok item := list.cursor.powerItem (.sentence "1" 1 [number]) | return false
    let .ok action := item.action name | return false
    let wrong := (witnesses.filter (fun (other,_,_) => other != number)).all fun (_,other,_) =>
      (item.action other).toOption.isNone
    let .ok yes := action.evaluate .established (fun _ => .established) | return false
    let .ok no := action.evaluate .negated (fun _ => .established) | return false
    let .ok unknown := action.evaluate .undetermined (fun _ => .established) | return false
    return action.action.identity == some identity && wrong &&
      no == .negated &&
      (if action.prohibitions.isEmpty then yes == .established && unknown == .undetermined
       else yes == .negated)

#guard supportedEditions.all checkActions

private def checkScopes (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article67.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let shift := if e == .amended2018 then 1 else 0
  let within := fun (roots : List (Cursor s)) (name : Lean.Name) =>
    match query s name with
    | .ok hit => roots.any (fun root => root.node.start ≤ hit.id && hit.id ≤ root.id)
    | .error _ => false
  let allWithin := fun roots names => names.all (within roots)
  let .ok legis := list.cursor.powerItem (.sentence "1" 1 [2]) | return false
  let .ok part := list.cursor.powerItem (.sentence "1" 1 [3]) | return false
  let .ok adjustment := list.cursor.powerItem (.sentence "1" 1 [5]) | return false
  let .ok oversight := list.cursor.powerItem (.sentence "1" 1 [6]) | return false
  let .ok council := list.cursor.powerItem (.sentence "1" 1 [7]) | return false
  let .ok localItem := list.cursor.powerItem (.sentence "1" 1 [8]) | return false
  let .ok cabinet := list.cursor.powerItem (.sentence "1" 1 [9]) | return false
  let .ok military := list.cursor.powerItem (.sentence "1" 1 [10]) | return false
  let .ok procurator := list.cursor.powerItem (.sentence "1" 1 [12+shift]) | return false
  let .ok war := list.cursor.powerItem (.sentence "1" 1 [18+shift]) | return false
  let .ok mobilization := list.cursor.powerItem (.sentence "1" 1 [19+shift]) | return false
  let .ok emergency := list.cursor.powerItem (.sentence "1" 1 [20+shift]) | return false
  let .ok enact := legis.action `powers.enactStatuteBinding | return false
  let .ok amend := legis.action `powers.amendStatuteBinding | return false
  let .ok supplement := part.action `powers.supplementEnactedLawPartBinding | return false
  let .ok partAmend := part.action `powers.amendEnactedLawPartBinding | return false
  let .ok review := adjustment.action `powers.reviewAdjustmentBinding | return false
  let .ok approve := adjustment.action `powers.approveAdjustmentBinding | return false
  let .ok supervises := oversight.action `powers.superviseInstitutionalWorkBinding | return false
  let .ok annulCouncil := council.action `powers.annulStateCouncilInstrumentBinding | return false
  let .ok annulLocal := localItem.action `powers.annulLocalInstrumentBinding | return false
  let .ok chooseCabinet := cabinet.action `powers.chooseCabinetNomineeBinding | return false
  let .ok chooseMilitary := military.action `powers.chooseMilitaryNomineeBinding | return false
  let .ok direct := procurator.action `powers.directProcuratorAppointmentBinding | return false
  let .ok provincial := procurator.action `powers.approveProvincialAppointmentBinding | return false
  let .ok warAct := war.action `powers.decideStateOfWarBinding | return false
  let .ok mobilizes := mobilization.action `powers.decideMobilizationBinding | return false
  let .ok emergencyAct := emergency.action `powers.decideEmergencyStatusBinding | return false
  let legislativeNames := [`powers.outsideReservedLegislationBinding,`powers.mandatedEnactmentBinding]
  let adjusts := [`powers.economicAndSocialDevelopmentPlanBinding,`powers.stateBudgetBinding,
    `powers.requiredAdjustmentBinding,`powers.partialExtent2Binding]
  let institutions := [`powers.premierInstitution,`powers.militaryChairInstitution,
    `powers.courtInstitution,`powers.procuratorInstitution] ++
    (if e == .amended2018 then [`powers.directorInstitution] else [])
  let modern := e == .amended2004 || e == .amended2018
  let [restriction] := supplement.prohibitions | return false
  let [restriction2] := partAmend.prohibitions | return false
  return allWithin enact.arguments legislativeNames && allWithin amend.arguments legislativeNames &&
    restriction.id == restriction2.id &&
    within [restriction] `powers.sameBoundLawBinding &&
    within (supplement.qualifications ++ supplement.conditions) `powers.congressInRecessBinding &&
    within (partAmend.qualifications ++ partAmend.conditions) `powers.congressInRecessBinding &&
    (supplement.evaluate .established (fun c => if c.id == restriction.id then .negated else .established)).toOption == some .established &&
    (supplement.evaluate .established (fun _ => .established)).toOption == some .negated &&
    (partAmend.evaluate .established (fun c => if c.id == restriction.id then .undetermined else .established)).toOption == some .undetermined &&
    allWithin review.arguments adjusts && allWithin approve.arguments adjusts &&
    within (review.conditions ++ review.qualifications) `powers.congressInRecess2Binding &&
    within (approve.conditions ++ approve.qualifications) `powers.congressInRecess2Binding &&
    allWithin supervises.arguments (institutions ++ [`powers.institutionalWorkBinding]) &&
    allWithin annulCouncil.arguments [`powers.premierInstitution2,`powers.conflictingInstrumentBinding,
      `powers.stateCouncilOrderBinding] &&
    allWithin annulLocal.arguments [`powers.localStatePowerOrganBinding,
      `powers.administrativeRegulation2Binding,`powers.localRegulationBinding,`powers.localResolutionBinding] &&
    within (chooseCabinet.qualifications ++ chooseCabinet.conditions) `powers.premierOffice &&
    allWithin chooseCabinet.arguments [`powers.ministerOffice,`powers.commissionDirectorOffice,
      `powers.auditorGeneralOffice,`powers.secretaryGeneralOffice] &&
    within (chooseMilitary.qualifications ++ chooseMilitary.conditions) `powers.militaryChairOffice &&
    within chooseMilitary.arguments `powers.otherMilitaryMembersBinding &&
    within (direct.qualifications ++ direct.conditions) `powers.procuratorSubmitter &&
    !within (provincial.qualifications ++ provincial.conditions) `powers.procuratorSubmitter &&
    provincial.conditions.isEmpty && provincial.qualifications.isEmpty &&
    direct.action.id != provincial.action.id &&
    within direct.arguments `powers.supremeProcuratorateCommitteeBinding &&
    within provincial.arguments `powers.provincialProcuratorateBinding &&
    !within direct.arguments `powers.provincialProcuratorateBinding &&
    allWithin (warAct.conditions ++ warAct.qualifications)
      [`powers.congressInRecess5Binding,`powers.alternativeTriggersBinding,`powers.armedAttackBinding,
       `powers.requiredTreatyPerformanceBinding,`powers.collectivePreventionTreatyBinding] &&
    within mobilizes.arguments `powers.nationalMobilization2Binding &&
    allWithin emergencyAct.arguments
      (if modern then [`powers.entireCountryBindingModern,`powers.individualProvincialRegionsBindingModern,`powers.emergencyStatusBinding]
       else [`powers.entireCountryBinding,`powers.individualProvincialRegionsBinding,`powers.martialLawBinding]) &&
    !within emergencyAct.arguments (if modern then `powers.martialLawBinding else `powers.emergencyStatusBinding)

#guard supportedEditions.all checkScopes

private def numbered (index : Index Label Bindings) : List (Nat × String) :=
  index.nodes.toList.filterMap fun node =>
    match node.row.grammar.address with
    | some (.sentence "1" 1 [n]) =>
      some (n, String.ofList ((index.text.toList.drop node.first).take (node.stop-node.first)))
    | _ => none

private def shapeCheck : Bool :=
  (checkedSites [article67] article67 (fun site index =>
    let modern := site.source.provision.edition == "2004-03-14" || site.source.provision.edition == "2018-03-11"
    let latest := site.source.provision.edition == "2018-03-11"
    let n := if latest then 22 else 21
    let groups := childSpellings index
    let hasPlan := groups.any fun members =>
      members.contains ["国民经济和社会发展","计划"] &&
      members.contains ["国民经济","和","社会发展"]
    let hasOldTerritory := index.nodes.toList.zipIdx.any fun (node,i) =>
      let material := ((index.nodes.toList.drop node.start).take (i-node.start+1)).filterMap fun member =>
        match member.row.shape with
        | .token text => some text
        | _ => none
      material == ["全国","或者","个别","省","、","自治区","、","直辖市","的"]
    let items := numbered index
    hasPlan && (hasOldTerritory == !modern) &&
      items.map Prod.fst == List.range' 1 n &&
      (!latest || (CnLawNational.N.Constitution.S001.i_148.loc.valid &&
        CnLawNational.N.Constitution.S001.i_148.loc.sec.articleId == .ordinary 67 &&
        CnLawNational.N.Constitution.S001.i_148.rules.all (fun rule => rule.kind == .power && rule.who == "全国人民代表大会常务委员会") &&
        items.map Prod.snd == CnLawNational.N.Constitution.S001.i_148.rules.map (·.quote)))
  )).isSome
#guard shapeCheck


private def checkMutation (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article67.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let itemNumber := if e == .amended2018 then 13 else 12
  let .ok item := list.cursor.numberedItem (.sentence "1" 1 [itemNumber]) | return false
  let .ok direct := query s `powers.directProcuratorAppointmentBinding | return false
  let .ok approval := query s `powers.approveProvincialAppointmentBinding | return false
  let rows := s.record.tree.rows
  let index := s.record.tree.index
  let inside := fun (child hit : Nat) =>
    (index.nodes[child]?).any (fun n => n.start ≤ hit && hit ≤ child)
  let [parent] := index.nodes.toList.zipIdx.filter fun (node,_) =>
    node.children.any (fun x => inside x direct.id) &&
    node.children.any (fun x => inside x approval.id) &&
    !node.children.any (fun x => inside x direct.id && inside x approval.id)
    | return false
  let (_, tail) := parent.1.children.span fun child => !inside child direct.id
  let directRoot :: comma :: connective :: approvalRoot :: _ := tail | return false
  if !inside approvalRoot approval.id then return false
  let some directNode := index.nodes[directRoot]? | return false
  let some commaNode := index.nodes[comma]? | return false
  let some connectiveNode := index.nodes[connective]? | return false
  let .token "，" := commaNode.row.shape | return false
  let .token "并且" := connectiveNode.row.shape | return false
  let .branch children := directNode.row.shape | return false
  let .branch parentChildren := parent.1.row.shape | return false
  let changed := rows.zipIdx.flatMap fun (row,i) =>
    if i == directRoot then []
    else if i == approvalRoot then [row,{directNode.row with shape := .branch (children+3)}]
    else if i == parent.2 then [{row with shape := .branch (parentChildren-3)}]
    else [row]
  return item.node.start ≤ parent.2 && parent.2 ≤ item.id &&
    directRoot < comma && comma < connective && connective < approvalRoot &&
    changed != rows && validate s s.record.site rows &&
    (prepare changed).any (fun tree => tree.text == index.text) &&
    !validate s s.record.site changed

#guard supportedEditions.all checkMutation


private def checkRoles (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article67.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let shift := if e == .amended2018 then 1 else 0
  let modern := e == .amended2004 || e == .amended2018
  let .ok third := list.cursor.powerItem (.sentence "1" 1 [3]) | return false
  let .ok supplement := third.action `powers.supplementEnactedLawPartBinding | return false
  let .ok amend := third.action `powers.amendEnactedLawPartBinding | return false
  let .ok theme := query s `powers.preposedLegislativeObjectBinding | return false
  let .ok extent := query s `powers.partialExtentBinding | return false
  let .ok emergency := list.cursor.powerItem (.sentence "1" 1 [20+shift]) | return false
  let .ok emergencyAct := emergency.action `powers.decideEmergencyStatusBinding | return false
  let .ok mobilization := list.cursor.powerItem (.sentence "1" 1 [19+shift]) | return false
  let .ok mobilizationAct := mobilization.action `powers.decideMobilizationBinding | return false
  let inside := fun (roots : List (Cursor s)) id =>
    roots.any fun root => root.node.start ≤ id && id ≤ root.id
  let role := fun (act : Exercise s) dependency =>
    act.arguments.any (·.node.row.grammar.dependency == some dependency)
  let noLocalSubject := fun (act : Exercise s) =>
    !s.record.tree.index.nodes.toList.zipIdx.any (fun (node,i) =>
      node.start ≤ act.action.id && act.action.id < i && i ≤ act.power.item.id &&
      node.children.any (fun child =>
        (s.record.tree.index.nodes[child]?).any (fun n =>
          [some UD.DepRel.nsubj,some .csubj].contains n.row.grammar.dependency)))
  return theme.cursor.binding.any (·.meaning == some (.participantRole .theme)) &&
    role supplement .obl && role amend .obl &&
    inside supplement.arguments theme.id && inside amend.arguments theme.id &&
    inside (supplement.conditions ++ supplement.qualifications) extent.id &&
    inside (amend.conditions ++ amend.qualifications) extent.id &&
    role emergencyAct (if modern then .ccomp else .obj) &&
    role mobilizationAct .obj && noLocalSubject emergencyAct &&
    noLocalSubject mobilizationAct && emergencyAct.conditions.isEmpty &&
    emergencyAct.prohibitions.isEmpty && mobilizationAct.conditions.isEmpty &&
    mobilizationAct.prohibitions.isEmpty

#guard supportedEditions.all checkRoles

end CnLaw.Semantics.Constitution.Tests.PowerContract067
CNLAW-END-TESTS -/
