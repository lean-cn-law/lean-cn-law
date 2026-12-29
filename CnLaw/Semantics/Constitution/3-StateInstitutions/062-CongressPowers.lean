import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

/-!
# 全国人民代表大会的明列职权及其他职权

统领句确立各项职权的共同主体。保留印刷项号、项内条件及动作的支配范围。
2018 年修正案第四十一条新增第七项，后续项号顺移。实际提名、行权、表决和任免须另行取证。
-/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax

formalized_article article62
  retained_from .enacted1982
  source 62
  where
  | S powers source "1"
    -- AI 层级原文：句子｜全国人民代表大会行使下列职权：（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举最高人民法院院长；（八）选举最高人民检察院检察长；（九）审查和批准国民经济和社会发展计划和计划执行情况的报告；（十）审查和批准国家的预算和预算执行情况的报告；（十一）改变或者撤销全国人民代表大会常务委员会不适当的决定；（十二）批准省、自治区和直辖市的建置；（十三）决定特别行政区的设立及其制度；（十四）决定战争和和平的问题；（十五）应当由最高国家权力机关行使的其他职权。
    | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as congress =>
        { explanation := "统领所列各项的共同主体。" }
    | VERB
      -- AI 层级原文：动词短语｜行使下列职权：（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举最高人民法院院长；（八）选举最高人民检察院检察长；（九）审查和批准国民经济和社会发展计划和计划执行情况的报告；（十）审查和批准国家的预算和预算执行情况的报告；（十一）改变或者撤销全国人民代表大会常务委员会不适当的决定；（十二）批准省、自治区和直辖市的建置；（十三）决定特别行政区的设立及其制度；（十四）决定战争和和平的问题；（十五）应当由最高国家权力机关行使的其他职权。
      | VERB "行使" export_term exerciseAuthorityTerm =>
          model exerciseListed : ObjectId := ⟨"cn.constitution.art62.exerciseAuthority"⟩ =>
            { explanation := "统领各项职权的行使，与某次职权是否实际行使分开。" }
      | NOUN  -- AI 层级原文：名词短语｜下列职权
        | DET .adjunction .det  -- AI 层级原文：DET·修饰｜下列
          | DET "下列"
        | NOUN "职权" => model modality : NKind := .power => { explanation := "统领各项职权。" }
      | PUNCT "："
      | VERB as items
        -- AI 层级原文：动词短语｜（一）修改宪法；（二）监督宪法的实施；（三）制定和修改刑事、民事、国家机构的和其他的基本法律；（四）选举中华人民共和国主席、副主席；（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；（七）选举最高人民法院院长；（八）选举最高人民检察院检察长；（九）审查和批准国民经济和社会发展计划和计划执行情况的报告；（十）审查和批准国家的预算和预算执行情况的报告；（十一）改变或者撤销全国人民代表大会常务委员会不适当的决定；（十二）批准省、自治区和直辖市的建置；（十三）决定特别行政区的设立及其制度；（十四）决定战争和和平的问题；（十五）应当由最高国家权力机关行使的其他职权。
        | VERB source "1[1].1"  -- AI 层级原文：动词短语｜（一）修改宪法；
          | PUNCT "（一）"
          | VERB  -- AI 层级原文：动词短语｜修改宪法
            | VERB "修改" =>
                model amendment : ObjectId := ⟨"cn.action.amendConstitution"⟩ =>
                  { explanation := "修改宪法，程序按第六十四条另核。" }
            | NOUN "宪法" .obj =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "修改的对象为宪法。" }
          | PUNCT "；"
        | VERB source "1[1].2"  -- AI 层级原文：动词短语｜（二）监督宪法的实施；
          | PUNCT "（二）"
          | VERB  -- AI 层级原文：动词短语｜监督宪法的实施
            | VERB "监督" =>
                model oversight : ObjectId := ⟨"cn.action.superviseImplementation"⟩ =>
                  { explanation := "监督宪法实施。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜宪法的实施
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜宪法的
                | NOUN "宪法" =>
                    use_term constitutionalSupremacy.constitutionTerm as oversightConstitution =>
                      { explanation := "实施所指的法源。" }
                | PART "的"
              | NOUN "实施" =>
                  model implementation : ObjectId := ⟨"cn.constitution.art62.constitutionalImplementation"⟩ =>
                    { explanation := "监督所指为宪法的实施，不是修改宪法。" }
          | PUNCT "；"
        | VERB source "1[1].3"  -- AI 层级原文：动词短语｜（三）制定和修改刑事、民事、国家机构的和其他的基本法律；
          | PUNCT "（三）"
          | VERB  -- AI 层级原文：动词短语｜制定和修改刑事、民事、国家机构的和其他的基本法律
            | VERB  -- AI 层级原文：动词短语｜制定和修改
              | VERB "制定" =>
                  model enact : ObjectId := ⟨"cn.action.enactBasicLaw"⟩ =>
                    { explanation := "制定各类基本法律。" }
              | CCONJ "和"
              | VERB "修改" .conj =>
                  model amendBasic : ObjectId := ⟨"cn.action.amendBasicLaw"⟩ =>
                    { explanation := "修改各类基本法律。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜刑事、民事、国家机构的和其他的基本法律
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜刑事、民事、国家机构的和其他的
                | NOUN "刑事" =>
                    model criminalBinding : ObjectId := ⟨"cn.lawClass.criminal"⟩ =>
                      { explanation := "受共同中心语基本法律限定。" }
                | PUNCT "、"
                | NOUN "民事" .conj =>
                    model civilBinding : ObjectId := ⟨"cn.lawClass.civil"⟩ =>
                      { explanation := "受共同中心语基本法律限定。" }
                | PUNCT "、"
                | NOUN .conj  -- AI 层级原文：名词短语｜国家机构的
                  | NOUN "国家机构" =>
                      model governmentLaw : ObjectId := ⟨"cn.lawClass.stateInstitutions"⟩ =>
                        { explanation := "受共同中心语基本法律限定。" }
                  | PART "的" .case, { explanation := "标明本并列领域对共同中心语基本法律的限定关系。" }
                | CCONJ "和"
                | NOUN .conj  -- AI 层级原文：名词短语｜其他的
                  | NOUN "其他" =>
                      model otherBasic : ObjectId := ⟨"cn.lawClass.otherBasicLaw"⟩ =>
                        { explanation := "受共同中心语基本法律限定。" }
                  | PART "的" .case, { explanation := "标明本并列领域对共同中心语基本法律的限定关系。" }
              | NOUN  -- AI 层级原文：名词短语｜基本法律
                | ADJ "基本" .amod =>
                    model basicLawRestriction : ObjectId := ⟨"cn.constitution.art62.basicLawRestriction"⟩ =>
                      { explanation := "限定本项制定和修改的法律类别，适用于所有列出的领域。" }
                | NOUN "法律" =>
                    use_term constitutionalSupremacy.nationalLawTerm as basicLawCategory =>
                      { explanation := "共同中心语中的法律，区别于行政法规与地方性法规。" }
          | PUNCT "；"
        | VERB source "1[1].4"  -- AI 层级原文：动词短语｜（四）选举中华人民共和国主席、副主席；
          | PUNCT "（四）"
          | VERB  -- AI 层级原文：动词短语｜选举中华人民共和国主席、副主席
            | VERB "选举" =>
                model electPresident : ObjectId := ⟨"cn.action.elect"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国
                , { description := "国家分别限定主席和副主席。", adjunctDistribution := .distributive }
                | PROPN "中华人民共和国" => use_term stateNature.prcTerm as countryOfPresidency =>
                    { explanation := "限定主席与副主席职务所在的国家。" }
              | NOUN  -- AI 层级原文：名词短语｜主席、副主席
                | NOUN "主席" =>
                    model presidentBinding : ObjectId := ⟨"cn.office.president"⟩ =>
                      { explanation := "该项指明的职位。" }
                | PUNCT "、"
                | NOUN "副主席" .conj =>
                    model vicePresidentBinding : ObjectId := ⟨"cn.office.vicePresident"⟩ =>
                      { explanation := "该项指明的职位。" }
          | PUNCT "；"
        | VERB source "1[1].5"
          -- AI 层级原文：动词短语｜（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；
          | PUNCT "（五）"
          | VERB  -- AI 层级原文：动词短语｜根据中华人民共和国主席的提名，决定国务院总理的人选
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据中华人民共和国主席的提名
              | ADP "根据"
              | NOUN .obl  -- AI 层级原文：名词短语｜中华人民共和国主席的提名
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国主席的
                  | NOUN "中华人民共和国主席" =>
                      model nomPresident : ObjectId := ⟨"cn.office.president"⟩ =>
                        { explanation := "明文要求的提名机关或职位。" }
                  | PART "的"
                | NOUN "提名" export_term nominationTerm =>
                    model presidentNomination : ObjectId := ⟨"cn.constitution.art62.nomination"⟩ =>
                      { explanation := "本次总理人选须有国家主席提名。" }
            | PUNCT "，"
            | VERB "决定" =>
                model choosePremier : ObjectId := ⟨"cn.action.decideNominee"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国务院总理的人选
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院总理的
                | PROPN "国务院" .nmod =>
                    model premierInstitution : ObjectId := ⟨"cn-state-council"⟩ =>
                      { explanation := "国务院限定总理职务的所属。" }
                | NOUN  -- AI 层级原文：名词短语｜总理
                  | NOUN "总理" =>
                      model premierBinding : ObjectId := ⟨"cn.office.premier"⟩ =>
                        { explanation := "该项指明的职位。" }
                | PART "的"
              | NOUN "人选" export_term candidateTerm =>
                  model premierCandidate : ObjectId := ⟨"cn.constitution.art62.candidateForOffice"⟩ =>
                    { explanation := "决定的对象是人选，实际任命另行查证。" }
          | PUNCT "；"
          | VERB .conj
            -- AI 层级原文：动词短语｜根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据国务院总理的提名
              | ADP "根据"
              | NOUN .obl  -- AI 层级原文：名词短语｜国务院总理的提名
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院总理的
                  | NOUN "国务院总理" =>
                      model nomPremier : ObjectId := ⟨"cn.office.premier"⟩ =>
                        { explanation := "明文要求的提名机关或职位。" }
                  | PART "的"
                | NOUN "提名" =>
                    use_term powers.nominationTerm as premierNomination =>
                      { explanation := "本次所列其他国务院职务人选须有总理提名。" }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseCabinet : ObjectId := ⟨"cn.action.decideNominee"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选
              | NOUN .adjunction .nmod
                -- AI 层级原文：名词短语·修饰｜国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的
                | NOUN .adjunction .nmod
                  , { description := "国务院分别限定本分句各并列职务的所属。", adjunctDistribution := .distributive }
                  | PROPN "国务院" =>
                      model cabinetInstitution := powers.premierInstitution =>
                        { explanation := "国务院限定本分句各并列职务的所属。" }
                | NOUN  -- AI 层级原文：名词短语｜副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
                  | NOUN "副总理" =>
                      model vicePremierBinding : ObjectId := ⟨"cn.office.vicePremier"⟩ =>
                        { explanation := "该项指明的职位。" }
                  | PUNCT "、"
                  | NOUN "国务委员" .conj =>
                      model stateCouncillorBinding : ObjectId := ⟨"cn.office.stateCouncillor"⟩ =>
                        { explanation := "该项指明的职位。" }
                  | PUNCT "、"
                  | NOUN "各部部长" .conj =>
                      model ministerBinding : ObjectId := ⟨"cn.office.minister"⟩ =>
                        { explanation := "该项指明的职位。" }
                  | PUNCT "、"
                  | NOUN "各委员会主任" .conj =>
                      model commissionDirectorBinding : ObjectId := ⟨"cn.office.commissionDirector"⟩ =>
                        { explanation := "该项指明的职位。" }
                  | PUNCT "、"
                  | NOUN "审计长" .conj =>
                      model auditorGeneralBinding : ObjectId := ⟨"cn.office.auditorGeneral"⟩ =>
                        { explanation := "该项指明的职位。" }
                  | PUNCT "、"
                  | NOUN "秘书长" .conj =>
                      model secretaryGeneralBinding : ObjectId := ⟨"cn.office.secretaryGeneral"⟩ =>
                        { explanation := "该项指明的职位。" }
                | PART "的"
              | NOUN "人选" =>
                  use_term powers.candidateTerm as cabinetCandidate =>
                    { explanation := "指本分句列出的国务院职务人选。" }
          | PUNCT "；"
        | VERB source "1[1].6"
          -- AI 层级原文：动词短语｜（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；
          | PUNCT "（六）"
          | VERB  -- AI 层级原文：动词短语｜选举中央军事委员会主席
            | VERB "选举" =>
                model electMilitary : ObjectId := ⟨"cn.action.elect"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜中央军事委员会主席
              | PROPN "中央军事委员会" .nmod =>
                  model militaryChairInstitution : ObjectId := ⟨"cn-cmc"⟩ =>
                    { explanation := "限定本项选举的主席职务。" }
              | NOUN "主席" =>
                  model militaryChairBinding : ObjectId := ⟨"cn.office.militaryChair"⟩ =>
                    { explanation := "该项指明的职位。" }
          | PUNCT "；"
          | VERB .conj  -- AI 层级原文：动词短语｜根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据中央军事委员会主席的提名
              | ADP "根据"
              | NOUN .obl  -- AI 层级原文：名词短语｜中央军事委员会主席的提名
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中央军事委员会主席的
                  | NOUN "中央军事委员会主席" =>
                      model nomMilitary : ObjectId := ⟨"cn.office.militaryChair"⟩ =>
                        { explanation := "明文要求的提名机关或职位。" }
                  | PART "的"
                | NOUN "提名" =>
                    use_term powers.nominationTerm as militaryNomination =>
                      { explanation := "本次军委其他组成人员的人选须有军委主席提名。" }
            | PUNCT "，"
            | VERB "决定" =>
                model chooseMilitary : ObjectId := ⟨"cn.action.decideNominee"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜中央军事委员会其他组成人员的人选
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中央军事委员会其他组成人员的
                | PROPN "中央军事委员会" .nmod =>
                    model militaryMemberInstitution := powers.militaryChairInstitution =>
                      { explanation := "限定依提名决定的其他组成人员。" }
                | NOUN  -- AI 层级原文：名词短语｜其他组成人员
                  | NOUN "其他组成人员" =>
                      model militaryMemberBinding : ObjectId := ⟨"cn.office.militaryMember"⟩ =>
                        { explanation := "该项指明的职位。" }
                | PART "的"
              | NOUN "人选" =>
                  use_term powers.candidateTerm as militaryCandidate =>
                    { explanation := "指本分句明列的军委其他组成人员人选。" }
          | PUNCT "；"
        | VERB retained_from .amended2018 source "1[1].7"  -- AI 层级原文：动词短语｜（七）选举国家监察委员会主任；
          | PUNCT "（七）"
          | VERB  -- AI 层级原文：动词短语｜选举国家监察委员会主任
            | VERB "选举" =>
                model electDirector : ObjectId := ⟨"cn.action.elect"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国家监察委员会主任
              | PROPN "国家监察委员会" .nmod =>
                  model directorInstitution : ObjectId := ⟨"cn-nsc"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。" }
              | NOUN "主任" =>
                  model supervisionDirectorOffice : ObjectId := ⟨"cn.office.supervisionDirector"⟩ =>
                    { explanation := "该项指明的职位。" }
          | PUNCT "；"
        | VERB source "1[1].7" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（七）选举最高人民法院院长；
            source "1[1].8" retained_from .amended2018
          | PUNCT "（七）" through .amended2004
          | PUNCT "（八）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜选举最高人民法院院长
            | VERB "选举" =>
                model electCourt : ObjectId := ⟨"cn.action.elect"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜最高人民法院院长
              | PROPN "最高人民法院" .nmod =>
                  model courtInstitution : ObjectId := ⟨"cn-spc"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。" }
              | NOUN "院长" =>
                  model courtPresidentOffice : ObjectId := ⟨"cn.office.courtPresident"⟩ =>
                    { explanation := "该项指明的职位。" }
          | PUNCT "；"
        | VERB source "1[1].8" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（八）选举最高人民检察院检察长；
            source "1[1].9" retained_from .amended2018
          | PUNCT "（八）" through .amended2004
          | PUNCT "（九）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜选举最高人民检察院检察长
            | VERB "选举" =>
                model electProcuratorate : ObjectId := ⟨"cn.action.elect"⟩ =>
                  { explanation := "指明该职位所适用的行为。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜最高人民检察院检察长
              | PROPN "最高人民检察院" .nmod =>
                  model procuratorInstitution : ObjectId := ⟨"cn-spp"⟩ =>
                    { explanation := "识别本项明列职务的机关所属。" }
              | NOUN "检察长" =>
                  model procuratorGeneralOffice : ObjectId := ⟨"cn.office.procuratorGeneral"⟩ =>
                    { explanation := "该项指明的职位。" }
          | PUNCT "；"
        | VERB source "1[1].9" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（九）审查和批准国民经济和社会发展计划和计划执行情况的报告；
            source "1[1].10" retained_from .amended2018
          | PUNCT "（九）" through .amended2004
          | PUNCT "（十）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜审查和批准国民经济和社会发展计划和计划执行情况的报告
            | VERB  -- AI 层级原文：动词短语｜审查和批准
              | VERB "审查" =>
                  model examinePlan : ObjectId := ⟨"cn.action.examine"⟩ =>
                    { explanation := "本项明列的动作。" }
              | CCONJ "和"
              | VERB "批准" .conj =>
                  model approvePlan : ObjectId := ⟨"cn.action.approve"⟩ =>
                    { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国民经济和社会发展计划和计划执行情况的报告
              | NOUN  -- AI 层级原文：名词短语｜国民经济和社会发展计划
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国民经济和社会发展
                  | NOUN "国民经济" =>
                      model nationalEconomy : ObjectId := ⟨"cn.constitution.art62.nationalEconomy"⟩ =>
                        { explanation := "与社会发展共同限定同一个发展计划。" }
                  | CCONJ "和"
                  | NOUN "社会发展" .conj =>
                      model socialDevelopment : ObjectId := ⟨"cn.constitution.art62.socialDevelopment"⟩ =>
                        { explanation := "与国民经济共同限定同一个发展计划。" }
                | NOUN "计划" =>
                    model plan : ObjectId := ⟨"cn.subject.developmentPlan"⟩ =>
                      { explanation := "该并列组的具体事项。" }
              | CCONJ "和"
              | NOUN .conj  -- AI 层级原文：名词短语｜计划执行情况的报告
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜计划执行情况的
                  | NOUN  -- AI 层级原文：名词短语｜计划执行情况
                    | NOUN "计划" .compound =>
                        model reportUnderlyingPlan : ObjectId := ⟨"cn.subject.developmentPlan"⟩ =>
                          { explanation := "执行情况报告的基础事项是前列的发展计划。" }
                    | NOUN "执行情况" export_term implementationStatusTerm =>
                        model planImplementationStatus : ObjectId := ⟨"cn.constitution.art62.implementationStatus"⟩ =>
                          { explanation := "报告所载的是计划执行情况，报告与计划分别列举。" }
                  | PART "的"
                | NOUN "报告" =>
                    model planReport : ObjectId := ⟨"cn.subject.planExecutionReport"⟩ =>
                      { explanation := "该并列组的具体事项。" }
          | PUNCT "；"
        | VERB source "1[1].10" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十）审查和批准国家的预算和预算执行情况的报告；
            source "1[1].11" retained_from .amended2018
          | PUNCT "（十）" through .amended2004
          | PUNCT "（十一）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜审查和批准国家的预算和预算执行情况的报告
            | VERB  -- AI 层级原文：动词短语｜审查和批准
              | VERB "审查" =>
                  model examineBudget : ObjectId := ⟨"cn.action.examine"⟩ =>
                    { explanation := "本项明列的动作。" }
              | CCONJ "和"
              | VERB "批准" .conj =>
                  model approveBudget : ObjectId := ⟨"cn.action.approve"⟩ =>
                    { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国家的预算和预算执行情况的报告
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的
                , { description := "国家限定预算及其执行情况报告。", adjunctDistribution := .distributive }
                | NOUN "国家" =>
                    use_term stateNature.prcTerm =>
                      model stateOfBudget := stateNature.subject =>
                        { explanation := "限定本项预算的归属。" }
                | PART "的"
              | NOUN  -- AI 层级原文：名词短语｜预算和预算执行情况的报告
                | NOUN "预算" =>
                    model stateBudgetBinding : ObjectId := ⟨"cn.subject.stateBudget"⟩ =>
                      { explanation := "该并列组的具体事项。" }
                | CCONJ "和"
                | NOUN .conj  -- AI 层级原文：名词短语｜预算执行情况的报告
                  | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜预算执行情况的
                    | NOUN  -- AI 层级原文：名词短语｜预算执行情况
                      | NOUN "预算" .compound =>
                          model reportUnderlyingBudget : ObjectId := ⟨"cn.subject.stateBudget"⟩ =>
                            { explanation := "执行情况报告的基础事项是前列的国家预算。" }
                      | NOUN "执行情况" =>
                          use_term powers.implementationStatusTerm as budgetImplementationStatus =>
                            { explanation := "报告所载的是预算执行情况，报告与预算分别列举。" }
                    | PART "的"
                  | NOUN "报告" =>
                      model budgetReport : ObjectId := ⟨"cn.subject.budgetExecutionReport"⟩ =>
                        { explanation := "该并列组的具体事项。" }
          | PUNCT "；"
        | VERB source "1[1].11" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十一）改变或者撤销全国人民代表大会常务委员会不适当的决定；
            source "1[1].12" retained_from .amended2018
          | PUNCT "（十一）" through .amended2004
          | PUNCT "（十二）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜改变或者撤销全国人民代表大会常务委员会不适当的决定
            | VERB  -- AI 层级原文：动词短语｜改变或者撤销
              | VERB "改变" =>
                  model changeBinding : ObjectId := ⟨"cn.action.change"⟩ =>
                    { explanation := "本项明列的动作。" }
              | CCONJ "或者"
              | VERB "撤销" .conj =>
                  model revokeBinding : ObjectId := ⟨"cn.action.revoke"⟩ =>
                    { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会不适当的决定
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民代表大会常务委员会
                | PROPN "全国人民代表大会常务委员会" => use_term CongressStatus.standing.npcscTerm as committee =>
                    { explanation := "决定的作出者。" }
              | NOUN  -- AI 层级原文：名词短语｜不适当的决定
                | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜不适当的
                  | ADJ "不适当" =>
                      model impropriety : ObjectId := ⟨"cn.qualifier.inappropriate"⟩ =>
                        { explanation := "只按本次受核决定的不适当证据判断，缺证仍为待定。" }
                  | PART "的"
                | NOUN "决定" =>
                    model decision : ObjectId := ⟨"cn.subject.standingCommitteeDecision"⟩ =>
                      { explanation := "该并列组的具体事项。" }
          | PUNCT "；"
        | VERB source "1[1].12" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十二）批准省、自治区和直辖市的建置；
            source "1[1].13" retained_from .amended2018
          | PUNCT "（十二）" through .amended2004
          | PUNCT "（十三）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜批准省、自治区和直辖市的建置
            | VERB "批准" =>
                model approveDivision : ObjectId := ⟨"cn.action.approve"⟩ =>
                  { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜省、自治区和直辖市的建置
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、自治区和直辖市的
                | NOUN  -- AI 层级原文：名词短语｜省、自治区和直辖市
                  | NOUN "省" =>
                      model province : ObjectId := ⟨"cn.subject.provinceEstablishment"⟩ =>
                        { explanation := "该并列组的具体事项。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      model autonomousRegion : ObjectId := ⟨"cn.subject.autonomousRegionEstablishment"⟩ =>
                        { explanation := "该并列组的具体事项。" }
                  | CCONJ "和"
                  | NOUN "直辖市" .conj =>
                      model municipality : ObjectId := ⟨"cn.subject.municipalityEstablishment"⟩ =>
                        { explanation := "该并列组的具体事项。" }
                | PART "的"
              | NOUN "建置" =>
                  model divisionEstablishment : ObjectId := ⟨"cn.constitution.art62.divisionEstablishment"⟩ =>
                    { explanation := "共同限定三个省级类别的建置事项。" }
          | PUNCT "；"
        | VERB source "1[1].13" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十三）决定特别行政区的设立及其制度；
            source "1[1].14" retained_from .amended2018
          | PUNCT "（十三）" through .amended2004
          | PUNCT "（十四）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定特别行政区的设立及其制度
            | VERB "决定" =>
                model decideRegion : ObjectId := ⟨"cn.action.decide"⟩ =>
                  { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜特别行政区的设立及其制度
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜特别行政区的
                , { description := "特别行政区分别限定设立与制度。", adjunctDistribution := .distributive }
                | NOUN "特别行政区" =>
                    use_term establishSpecialRegion.specialRegionTerm =>
                      model specialRegionKind : ObjectRef :=
                        (.category divisionOutline.system establishSpecialRegion.region) =>
                        { explanation := "沿用第三十一条的特别行政区类别，共同限定设立与制度。" }
                | PART "的"
              | NOUN  -- AI 层级原文：名词短语｜设立及其制度
                | NOUN "设立" =>
                    model establishRegion : ObjectId := ⟨"cn.subject.sarEstablishment"⟩ =>
                      { explanation := "该并列组的具体事项。" }
                | CCONJ "及"
                | NOUN .conj  -- AI 层级原文：名词短语｜其制度
                  | PRON "其" .nmod => model systemOwner := powers.specialRegionKind =>
                      { explanation := "回指本项的特别行政区，与设立共用所指。" }
                  | NOUN "制度" =>
                      model regionSystem : ObjectId := ⟨"cn.subject.sarSystem"⟩ =>
                        { explanation := "该并列组的具体事项。" }
          | PUNCT "；"
        | VERB source "1[1].14" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十四）决定战争和和平的问题；
            source "1[1].15" retained_from .amended2018
          | PUNCT "（十四）" through .amended2004
          | PUNCT "（十五）" retained_from .amended2018
          | VERB  -- AI 层级原文：动词短语｜决定战争和和平的问题
            | VERB "决定" =>
                model decideWar : ObjectId := ⟨"cn.action.decide"⟩ =>
                  { explanation := "本项明列的动作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜战争和和平的问题
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜战争和和平的
                | NOUN  -- AI 层级原文：名词短语｜战争和和平
                  | NOUN "战争" =>
                      model warMatter : ObjectId := ⟨"cn.constitution.art62.war"⟩ =>
                        { explanation := "与和平并列，共同限定本项的决定事项。" }
                  | CCONJ "和"
                  | NOUN "和平" .conj =>
                      model peaceMatter : ObjectId := ⟨"cn.constitution.art62.peace"⟩ =>
                        { explanation := "与战争并列，共同限定本项的决定事项。" }
                | PART "的"
              | NOUN "问题" =>
                  model warAndPeaceBinding : ObjectId := ⟨"cn.subject.warAndPeace"⟩ =>
                    { explanation := "该并列组的具体事项。" }
          | PUNCT "；"
        | VERB source "1[1].15" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：动词短语｜（十五）应当由最高国家权力机关行使的其他职权。
            source "1[1].16" retained_from .amended2018
          | PUNCT "（十五）" through .amended2004
          | PUNCT "（十六）" retained_from .amended2018
          | NOUN  -- AI 层级原文：名词短语｜应当由最高国家权力机关行使的其他职权
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜应当由最高国家权力机关行使的
              | AUX "应当"
              | VERB  -- AI 层级原文：动词短语｜由最高国家权力机关行使
                | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由最高国家权力机关
                  | ADP "由"
                  | NOUN .obl  -- AI 层级原文：名词短语｜最高国家权力机关
                    | ADJ "最高" .amod =>
                        model residualRank : ObjectId := highest.rank =>
                          { explanation := "承接第五十七条确定的最高层级。" }
                    | NOUN  -- AI 层级原文：名词短语｜国家权力机关
                      | NOUN "国家权力" .nmod =>
                          use_term powerOrgans.statePowerTerm =>
                            model residualPowerDomain : ObjectId := highest.power =>
                              { explanation := "延续第二条的国家权力范畴。" }
                      | NOUN "机关" =>
                          model residualAuthorityKind : ObjectId := highest.category =>
                            { explanation := "沿用第五十七条中的国家权力机关类别。" }
                | VERB "行使" =>
                    use_term powers.exerciseAuthorityTerm as exerciseResidual =>
                      { explanation := "限定其他职权也须属于最高国家权力机关应当行使的范围。" }
              | PART "的"
            | DET "其他" .det =>
                model residualExtent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                  { explanation := "开放列举，不自动认定任意事项。" }
            | NOUN "职权" =>
                model residual : ObjectId := ⟨"cn.delegation.highestStatePowerOrganMatter"⟩ =>
                  { explanation := "仅限有依据应由最高国家权力机关行使的其他职权。" }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CongressPowerSelection
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressPowers
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.OrganizationAuthority

private def editions62 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def returns62 := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article62] article62
#guard (returns62.map List.length) == some 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article62] article62 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
  site.source.provision.paragraph == "1" &&
  groups.contains ["（五）","根据中华人民共和国主席的提名，决定国务院总理的人选","；",
    "根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选","；"] &&
  groups.contains ["（六）","选举中央军事委员会主席","；",
    "根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选","；"] &&
  groups.contains ["根据中华人民共和国主席的提名","，","决定","国务院总理的人选"] &&
  groups.contains ["根据国务院总理的提名","，","决定",
    "国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选"] &&
  groups.contains ["省", "、", "自治区", "和", "直辖市"] &&
  groups.contains ["省、自治区和直辖市", "的"] &&
  groups.contains ["省、自治区和直辖市的", "建置"] &&
  groups.contains ["选举","中央军事委员会主席"] &&
  groups.contains ["改变或者撤销","全国人民代表大会常务委员会不适当的决定"] &&
  groups.contains ["全国人民代表大会常务委员会","不适当的决定"] &&
  groups.contains ["设立","及","其制度"] &&
  (groups.contains ["选举","国家监察委员会主任"] == (site.source.provision.edition == "2018-03-11"))
)).isSome && editions62.all fun edition =>
  (articlePreparedWindows.referenceFor? edition).any fun ref =>
    (returns62.map (fun rows => (rows.filter (·.source.provision.edition == ref.key)).length)) == some 1

namespace CnLaw.Semantics.Constitution.Tests.PowerContract062
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateInstitution CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.CongressStatus
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private structure ActionWitness where
  item : Nat
  action : Lean.Name
  effect : ObjectId
  targets : List (Lean.Name × ObjectId)
  nominators : List (Lean.Name × ObjectId) := []

private def expected (e : Edition) : List ActionWitness :=
  let shift := if e == .amended2018 then 1 else 0
  [⟨1,`powers.amendment,⟨"cn.action.amendConstitution"⟩,[],[]⟩,
   ⟨2,`powers.oversight,⟨"cn.action.superviseImplementation"⟩,
     [(`powers.implementation,⟨"cn.constitution.art62.constitutionalImplementation"⟩)],[]⟩,
   ⟨3,`powers.enact,⟨"cn.action.enactBasicLaw"⟩,[ (`powers.criminalBinding,⟨"cn.lawClass.criminal"⟩),(`powers.civilBinding,⟨"cn.lawClass.civil"⟩),(`powers.governmentLaw,⟨"cn.lawClass.stateInstitutions"⟩),(`powers.otherBasic,⟨"cn.lawClass.otherBasicLaw"⟩)],[]⟩,
   ⟨3,`powers.amendBasic,⟨"cn.action.amendBasicLaw"⟩,[ (`powers.criminalBinding,⟨"cn.lawClass.criminal"⟩),(`powers.civilBinding,⟨"cn.lawClass.civil"⟩),(`powers.governmentLaw,⟨"cn.lawClass.stateInstitutions"⟩),(`powers.otherBasic,⟨"cn.lawClass.otherBasicLaw"⟩)],[]⟩,
   ⟨4,`powers.electPresident,⟨"cn.action.elect"⟩,[(`powers.presidentBinding,⟨"cn.office.president"⟩),(`powers.vicePresidentBinding,⟨"cn.office.vicePresident"⟩)],[]⟩,
   ⟨5,`powers.choosePremier,⟨"cn.action.decideNominee"⟩,[(`powers.premierBinding,⟨"cn.office.premier"⟩)],[(`powers.nomPresident,⟨"cn.office.president"⟩)]⟩,
   ⟨5,`powers.chooseCabinet,⟨"cn.action.decideNominee"⟩,[(`powers.vicePremierBinding,⟨"cn.office.vicePremier"⟩),(`powers.stateCouncillorBinding,⟨"cn.office.stateCouncillor"⟩),(`powers.ministerBinding,⟨"cn.office.minister"⟩),(`powers.commissionDirectorBinding,⟨"cn.office.commissionDirector"⟩),(`powers.auditorGeneralBinding,⟨"cn.office.auditorGeneral"⟩),(`powers.secretaryGeneralBinding,⟨"cn.office.secretaryGeneral"⟩)],[(`powers.nomPremier,⟨"cn.office.premier"⟩)]⟩,
   ⟨6,`powers.electMilitary,⟨"cn.action.elect"⟩,[(`powers.militaryChairBinding,⟨"cn.office.militaryChair"⟩)],[]⟩,
   ⟨6,`powers.chooseMilitary,⟨"cn.action.decideNominee"⟩,[(`powers.militaryMemberBinding,⟨"cn.office.militaryMember"⟩)],[(`powers.nomMilitary,⟨"cn.office.militaryChair"⟩)]⟩] ++
  (if e == .amended2018 then [⟨7,`powers.electDirector,⟨"cn.action.elect"⟩,[(`powers.supervisionDirectorOffice,⟨"cn.office.supervisionDirector"⟩)],[]⟩] else []) ++
  [⟨7+shift,`powers.electCourt,⟨"cn.action.elect"⟩,[(`powers.courtPresidentOffice,⟨"cn.office.courtPresident"⟩)],[]⟩,
   ⟨8+shift,`powers.electProcuratorate,⟨"cn.action.elect"⟩,[(`powers.procuratorGeneralOffice,⟨"cn.office.procuratorGeneral"⟩)],[]⟩,
   ⟨9+shift,`powers.examinePlan,⟨"cn.action.examine"⟩,[(`powers.plan,⟨"cn.subject.developmentPlan"⟩),(`powers.planReport,⟨"cn.subject.planExecutionReport"⟩)],[]⟩,
   ⟨9+shift,`powers.approvePlan,⟨"cn.action.approve"⟩,[(`powers.plan,⟨"cn.subject.developmentPlan"⟩),(`powers.planReport,⟨"cn.subject.planExecutionReport"⟩)],[]⟩,
   ⟨10+shift,`powers.examineBudget,⟨"cn.action.examine"⟩,[(`powers.stateBudgetBinding,⟨"cn.subject.stateBudget"⟩),(`powers.budgetReport,⟨"cn.subject.budgetExecutionReport"⟩)],[]⟩,
   ⟨10+shift,`powers.approveBudget,⟨"cn.action.approve"⟩,[(`powers.stateBudgetBinding,⟨"cn.subject.stateBudget"⟩),(`powers.budgetReport,⟨"cn.subject.budgetExecutionReport"⟩)],[]⟩,
   ⟨11+shift,`powers.changeBinding,⟨"cn.action.change"⟩,[(`powers.decision,⟨"cn.subject.standingCommitteeDecision"⟩),(`powers.impropriety,⟨"cn.qualifier.inappropriate"⟩)],[]⟩,
   ⟨11+shift,`powers.revokeBinding,⟨"cn.action.revoke"⟩,[(`powers.decision,⟨"cn.subject.standingCommitteeDecision"⟩),(`powers.impropriety,⟨"cn.qualifier.inappropriate"⟩)],[]⟩,
   ⟨12+shift,`powers.approveDivision,⟨"cn.action.approve"⟩,[(`powers.province,⟨"cn.subject.provinceEstablishment"⟩),(`powers.autonomousRegion,⟨"cn.subject.autonomousRegionEstablishment"⟩),(`powers.municipality,⟨"cn.subject.municipalityEstablishment"⟩)],[]⟩,
   ⟨13+shift,`powers.decideRegion,⟨"cn.action.decide"⟩,[(`powers.establishRegion,⟨"cn.subject.sarEstablishment"⟩),(`powers.regionSystem,⟨"cn.subject.sarSystem"⟩)],[]⟩,
   ⟨14+shift,`powers.decideWar,⟨"cn.action.decide"⟩,[(`powers.warAndPeaceBinding,⟨"cn.subject.warAndPeace"⟩)],[]⟩]

private def database := registryFor [article1,article2,article30,article31,article57,article62]

private def check (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok selected := select db (article62.key `powers) (.unique e ref) | return false
  let .ok list := query selected `powers.items | return false
  let .ok actor := query selected `powers.congress | return false
  let inside := fun (roots : List (Cursor selected)) (name : Lean.Name) (id : ObjectId) =>
    match query selected name with
    | .ok hit => hit.cursor.identity == some id &&
      roots.any (fun root => root.node.start ≤ hit.id && hit.id ≤ root.id)
    | .error _ => false
  let total := if e == .amended2018 then 16 else 15
  if !(List.range total).all (fun i =>
      match list.cursor.powerItem (.sentence "1" 1 [i+1]) with
      | .ok item => item.subject.any (·.id == actor.id) && item.modality.modality == some .power
      | .error _ => false) then return false
  let witnesses := expected e
  return witnesses.all fun witness => Id.run do
    let .ok item := list.cursor.powerItem (.sentence "1" 1 [witness.item]) | return false
    let .ok exercise := item.action witness.action | return false
    let targets := witness.targets.all (fun (name,id) => inside exercise.arguments name id)
    let nominated := witness.nominators.all (fun (name,id) =>
      inside (exercise.qualifications ++ exercise.conditions) name id)
    let wrong := (witnesses.filter (fun other => other.item != witness.item)).all fun other =>
      (item.action other.action).toOption.isNone
    let .ok yes := exercise.evaluate .established (fun _ => .established) | return false
    let .ok no := exercise.evaluate .negated (fun _ => .established) | return false
    let .ok unknown := exercise.evaluate .undetermined (fun _ => .established) | return false
    return exercise.action.identity == some witness.effect && targets && nominated && wrong &&
      yes == .established && no == .negated && unknown == .undetermined

#guard supportedEditions.all check

private def checkLinks (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok selected := select db (article62.key `powers) (.unique e ref) | return false
  let .ok list := query selected `powers.items | return false
  let .ok actor := query selected `powers.congress | return false
  let .ok congress := actor.cursor.resolve `powerOrgans.npcTerm | return false
  let some congressBinding := congress.origin.binding | return false
  let otherEdition := if e == .amended2018 then Edition.enacted1982 else .amended2018
  let some otherRef := articlePreparedWindows.referenceFor? otherEdition | return false
  let wrongVersion := actor.cursor.resolveIn `powerOrgans.npcTerm db (.unique otherEdition otherRef)
  let n := if e == .amended2018 then 14 else 13
  let .ok sarItem := list.cursor.powerItem (.sentence "1" 1 [n]) | return false
  let .ok sarAct := sarItem.action `powers.decideRegion | return false
  let .ok sar := query selected `powers.specialRegionKind | return false
  let .ok owner := query selected `powers.systemOwner | return false
  let .ok sarLink := sar.cursor.resolve `establishSpecialRegion.specialRegionTerm | return false
  let category : ObjectRef := .category ⟨"cn.classification.administrative-division"⟩
      ⟨"cn.category.administrative-division.special-administrative-region"⟩
  let wrongCategory := ObjectRef.category ⟨"cn.classification.state-organ"⟩
      ⟨"cn.category.administrative-division.special-administrative-region"⟩
  let total := if e == .amended2018 then 16 else 15
  let .ok remaining := list.cursor.powerItem (.sentence "1" 1 [total]) | return false
  let .ok residual := query selected `powers.residual | return false
  let .ok extent := query selected `powers.residualExtent | return false
  let .ok rank := query selected `powers.residualRank | return false
  let .ok domain := query selected `powers.residualPowerDomain | return false
  let .ok kind := query selected `powers.residualAuthorityKind | return false
  let inArgs := fun hit => sarAct.arguments.any (fun (root : Cursor selected) =>
    root.node.start ≤ hit && hit ≤ root.id)
  return congress.targetKey == article2.key `powerOrgans && congress.target.ref == ref &&
    congressBinding.referent == some (.object ⟨"cn-npc"⟩) &&
    wrongVersion.toOption.isNone &&
    (actor.cursor.resolve `establishSpecialRegion.specialRegionTerm).toOption.isNone &&
    sarLink.targetKey == article31.key `establishSpecialRegion && sarLink.target.ref == ref &&
    sar.id != owner.id && inArgs sar.id && inArgs owner.id &&
    sar.cursor.binding.any (fun b => b.referent == some category && b.referent != some wrongCategory) &&
    owner.cursor.binding.any (·.referent == some category) &&
    (sar.cursor.resolve `powerOrgans.npcTerm).toOption.isNone &&
    remaining.item.node.start ≤ residual.id && residual.id ≤ remaining.item.id &&
    remaining.item.node.start ≤ extent.id && extent.id ≤ remaining.item.id &&
    residual.cursor.identity == some ⟨"cn.delegation.highestStatePowerOrganMatter"⟩ &&
    extent.cursor.binding.any (·.meaning == some (.enumerationExtent .nonExhaustive)) &&
    rank.cursor.identity == some ⟨"cn.constitution.art57.highest"⟩ &&
    domain.cursor.identity == some ⟨"cn.constitution.statePower"⟩ &&
    kind.cursor.identity == some ⟨"cn.constitution.statePowerOrgan"⟩ &&
    (remaining.action `powers.exerciseResidual).toOption.isNone &&
    (remaining.action `powers.decideRegion).toOption.isNone

#guard supportedEditions.all checkLinks


private def checkIsolation (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok selected := select db (article62.key `powers) (.unique e ref) | return false
  let .ok list := query selected `powers.items | return false
  let .ok government := list.cursor.powerItem (.sentence "1" 1 [5]) | return false
  let .ok military := list.cursor.powerItem (.sentence "1" 1 [6]) | return false
  let .ok choosePremier := government.action `powers.choosePremier | return false
  let .ok chooseCabinet := government.action `powers.chooseCabinet | return false
  let .ok electMilitary := military.action `powers.electMilitary | return false
  let .ok chooseMilitary := military.action `powers.chooseMilitary | return false
  let [premierNomination] := chooseCabinet.qualifications | return false
  let [presidentNomination] := choosePremier.qualifications | return false
  let [militaryNomination] := chooseMilitary.qualifications | return false
  let premierOnly := fun c : Cursor selected =>
    if c.id == militaryNomination.id || c.id == presidentNomination.id then .undetermined
    else .established
  let shift := if e == .amended2018 then 1 else 0
  let .ok budget := list.cursor.powerItem (.sentence "1" 1 [10+shift]) | return false
  let .ok standing := list.cursor.powerItem (.sentence "1" 1 [11+shift]) | return false
  let .ok approveBudget := budget.action `powers.approveBudget | return false
  let .ok changeStanding := standing.action `powers.changeBinding | return false
  let .ok improper := query selected `powers.impropriety | return false
  let within := fun (args : List (Cursor selected)) =>
    args.any (fun root => root.node.start ≤ improper.id && improper.id ≤ root.id)
  let scope := fun args status => if within args then status else FactStatus.established
  let eq := fun (ex : Exercise selected) status expected =>
    (ex.evaluate status (fun _ => .established)).toOption == some expected
  return premierNomination.id != presidentNomination.id &&
    premierNomination.id != militaryNomination.id &&
    electMilitary.qualifications.isEmpty &&
    (chooseCabinet.evaluate .established premierOnly).toOption == some .established &&
    (choosePremier.evaluate .established premierOnly).toOption == some .undetermined &&
    (electMilitary.evaluate .established premierOnly).toOption == some .established &&
    (chooseMilitary.evaluate .established premierOnly).toOption == some .undetermined &&
    within changeStanding.arguments && !within approveBudget.arguments &&
    [FactStatus.established,.negated,.undetermined].all fun status =>
      eq changeStanding (scope changeStanding.arguments status) status &&
      eq approveBudget (scope approveBudget.arguments status) .established

#guard supportedEditions.all checkIsolation
#guard (article62.domain.ordinal? Edition.amended1980).all (fun i => !article62.scope.contains i)

private def checkVersion (requested supplied : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some rr := articlePreparedWindows.referenceFor? requested | return false
  let some sr := articlePreparedWindows.referenceFor? supplied | return false
  let id := article62.key `powers
  let .ok current := select db id (.unique requested rr) | return false
  let .ok other := select db id (.unique supplied sr) | return false
  return (current.record.tree.rows == other.record.tree.rows) ==
      ((requested == .amended2018) == (supplied == .amended2018)) &&
    (select db id (.unique requested sr)).toOption.isSome == (requested == supplied)

#guard supportedEditions.all fun requested => supportedEditions.all (checkVersion requested)

end CnLaw.Semantics.Constitution.Tests.PowerContract062

private def clauseTokens62 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) : List String :=
  tree.grammar.filterMap fun row =>
    match row.1 with
    | .inl text => some text
    | .inr _ => none

-- 原文字节保持不变，把第六项的选举与提名分句拆成两个同级项。
#guard ((powers.retainedSyntax .amended2018).join).any fun tree =>
  let split := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    let reassigned := members.flatMap fun child =>
      if (String.join (clauseTokens62 child)).startsWith "（六）选举中央军事委员会主席；" then
        match child.children with
        | number :: first :: separator :: rest =>
          [RoseTree.node child.value [number,first,separator], RoseTree.node child.value rest]
        | _ => [child]
      else [child]
    RoseTree.node label reassigned
  (clauseTokens62 tree) == (clauseTokens62 split) && ClauseTree.grammar tree != ClauseTree.grammar split &&
    (powers.retainedSource.evaluate .amended2018 split).isNone

-- 保留「选举」的原文叶子，把它移到监察委职位名词内部以改变支配关系。
#guard ((powers.retainedSyntax .amended2018).join).any fun tree =>
  let misbound := tree.fold fun label (members : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
    match members with
    | [verb, office] =>
      if String.join (clauseTokens62 verb) == "选举" && String.join (clauseTokens62 office) == "国家监察委员会主任" then
        RoseTree.node label [RoseTree.node office.value (verb :: office.children)]
      else RoseTree.node label members
    | _ => RoseTree.node label members
  (clauseTokens62 tree) == (clauseTokens62 misbound) && ClauseTree.grammar tree != ClauseTree.grammar misbound &&
    (powers.retainedSource.evaluate .amended2018 misbound).isNone

-- One address resolves one actual item, including its internal semicolon.
#guard (editionFamily.reference? .amended2018).any fun ref =>
  (article62.reviewProjection.get.findSource? ref (.ordinary 62) "1[1].5").any fun item =>
    item.quotation.startsWith "（五）根据中华人民共和国主席的提名" &&
      item.quotation.contains '；' && item.quotation.endsWith "秘书长的人选；"

private def moveFirstItemAddress (destination : LawSource.ArticlePosition) : ArticleProjection :=
  ⟨article62.reviewProjection.get.sentences.map fun row =>
    let changed := row.tree.fold fun label children =>
      let next := match label with
        | .phrase category kind =>
          let review := category.review.map fun note =>
            if note.sourceAddress == some (none, .sentence "1" 1 [1]) then
              { note with sourceAddress := some (none, destination) }
            else note
          .phrase { category with review } kind
        | other => other
      RoseTree.node next children
    { row with tree := changed }⟩

#guard (moveFirstItemAddress (.sentence "1" 1 [2])).locatedSources?.isNone
#guard (moveFirstItemAddress (.sentence "2" 1 [1])).locatedSources?.isNone

-- 换用同一身份的另一处提名会使当前选择失效。
#guard (powers.items.queryAt .amended2018).any fun selected =>
  let actual := ClauseTree.numberedGovernedItems? selected.tree selected.value
  let first := ``powers.presidentNomination
  let second := ``powers.premierNomination
  let count := fun name => selected.value.items.foldl (fun total item =>
    total + (item.2.values.filter fun node =>
      node.binding.any (fun payload => payload.declaration == some name)).length) 0
  let replace := fun (source target : Lean.Name) =>
    { selected.value with items := selected.value.items.map fun (label, item) =>
      (label, RoseTree.map (fun node =>
        if node.binding.any (fun payload => payload.declaration == some source) then
          { node with binding := node.binding.map fun payload => { payload with declaration := some target } }
        else node) item) }
  let wrongLeft := replace first second
  let wrongRight := replace second first
  actual.isSome && count first == 1 && count second == 1 &&
    (wrongLeft.items.map Prod.fst == selected.value.items.map Prod.fst) &&
    (wrongRight.items.map Prod.fst == selected.value.items.map Prod.fst) &&
    (ClauseTree.numberedGovernedItems? selected.tree wrongLeft).isNone &&
    (ClauseTree.numberedGovernedItems? selected.tree wrongRight).isNone
CNLAW-END-TESTS -/
