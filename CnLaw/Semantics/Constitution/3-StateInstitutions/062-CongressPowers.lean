import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Kernel.Syntax.Model.ScopedMembers

/-!
# 全国人民代表大会的明列职权及其他职权

统领句确立各项职权的共同主体。保留印刷项号、项内条件及动作的支配范围。
2018 年修正案第四十一条新增第七项，后续项号顺移。实际提名、行权、表决和任免须另行取证。
-/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline establishSpecialRegion)
open CnLaw.Semantics.Constitution.CongressStatus (highest)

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
private def returns62 := article62.reviewProjection.get.sentences
#guard returns62.length == 6
#guard editions62.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let rows := returns62.filter (·.source.provision.edition == ref.key)
    rows.length == 1 && rows.all fun row =>
      let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
      row.source.provision.paragraph == "1" &&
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
      (groups.contains ["选举","国家监察委员会主任"] == (edition == .amended2018))

private def powers62In (edition : Edition) :=
  (powers.modelAt edition).map (·.expected)

private def legacySelections62 :=
  [Personnel.selectionItem4.expected, Personnel.selectionItem5.expected, Personnel.selectionItem6.expected,
   Personnel.selectionItem7.expected, Personnel.selectionItem8.expected, Personnel.selectionItem9.expected]

private def legacyListed62 :=
  [ListedPowers.listedPairsItem10.expected, ListedPowers.listedPairsItem11.expected,
   ListedPowers.listedPairsItem12.expected, ListedPowers.listedPairsItem13.expected,
   ListedPowers.listedPairsItem14.expected, ListedPowers.listedPairsItem15.expected]

#guard editions62.all fun edition => (powers62In edition).any fun authority =>
  let actor := authority.actor
  let mode := authority.mode
  let actions := LegislativePowers.legislativeActionsFor authority
  let basicLegislation := LegislativePowers.basicLegislationFor authority
  let selection := Personnel.selectionItemRoutesFor authority
  let listed := ListedPowers.listedItemRoutesFor authority
  let residual := ListedPowers.residualBasesFor authority
  let listedAt := ListedPowers.listedPowerFor authority
  let personnel := if edition == .amended2018 then legacySelections62
    else legacySelections62.take 3 ++ legacySelections62.drop 4
  actor == npcOrgId && mode == .power &&
    actions.filter (· == .amendConstitution) == LegislativePowers.constitutionalAmendmentPower.expected &&
    actions.filter (· == .superviseImplementation) == LegislativePowers.superviseConstitutionImplementation.expected &&
    basicLegislation == LegislativePowers.basicLegislationPowers.expected &&
    selection == personnel && listed == legacyListed62 &&
    residual == ListedPowers.residualPowerScope.expected &&
    [npcOrgId,npcscOrgId].all fun who =>
      (legacyListed62.flatten ++ [(ListedPowers.Action.change,ListedPowers.Subject.stateBudget),(ListedPowers.Action.approve,ListedPowers.Subject.standingCommitteeDecision)]).all
        fun (action, target) => [FactStatus.established,.negated,.undetermined].all fun status =>
          listedAt who action target status == ListedPowers.listed who action target status

-- 独立核对正式树输出的每个分句，不经旧职权接口拼回条件。
private def nominators62 (clause : GovernedClause CongressActions CongressDetails) :
    List ObjectId :=
  clause.conditions.flatMap fun branch => branch.values.filterMap fun node => do
    let id ← node.binding.bind (·.identity)
    guard (Personnel.Nominator.ofObjectId id).isSome
    return id

private def offices62 (clause : GovernedClause CongressActions CongressDetails) :
    List ObjectId :=
  clause.target.values.filterMap fun node => do
    let id ← node.binding.bind (·.identity)
    guard (Personnel.Office.ofObjectId id).isSome
    return id

private def personnelActions62 (clauses : List (GovernedClause CongressActions CongressDetails)) :
    List (List ObjectId) :=
  clauses.map fun clause => clause.actions.filter (fun action =>
    (Personnel.Action.ofObjectId action).isSome)

private def actualClauses62 :
    GovernedItem CongressActions CongressDetails ObjectId →
      List (GovernedClause CongressActions CongressDetails)
  | .governed clauses => clauses
  | .openClause _ _ => []

-- “其”须与前面的特别行政区同指，不能借同类型的其他机关。
#guard editions62.all fun edition => (powers.modelAt edition).any fun model =>
  let index := if edition == .amended2018 then 13 else 12
  let clauses := match model.expected.items[index]? with
    | some (_, .governed clauses) => clauses
    | _ => []
  let targets := clauses.flatMap fun clause => clause.target.values.filterMap fun node =>
    node.binding.bind fun payload =>
      match payload.referent with
      | some (.category system category) => some (node.spelling, ObjectRef.category system category)
      | _ => none
  let sar := ObjectRef.category GeneralPrinciple.divisionOutline.system GeneralPrinciple.establishSpecialRegion.region
  let frames := clauses.flatMap fun clause => clause.sourceFrames.flatMap fun frame =>
    (frame.argumentAt? .obj).toList.flatMap (·.nominalFrames)
  targets == [("特别行政区", sar), ("其", sar)] &&
    frames.map (·.head) == [⟨"cn.subject.sarEstablishment"⟩, ⟨"cn.subject.sarSystem"⟩] &&
    frames.all fun frame => frame.attachments.any fun edge =>
      edge.governed == frame.headBinding && edge.role == .nmod &&
        match edge.facet with
        | .bound binding => binding.referent == some sar && binding.value.isNone
        | .predication _ => false

#guard editions62.all fun edition => (powers.modelAt edition).any fun model =>
  let authority := model.expected
  let appointments := (authority.items[4]?.map (actualClauses62 ∘ Prod.snd)).getD []
  let military := (authority.items[5]?.map (actualClauses62 ∘ Prod.snd)).getD []
  (authority.items[4]?.map Prod.fst) == some "（五）" &&
    (authority.items[5]?.map Prod.fst) == some "（六）" &&
    authority.actor == npcOrgId && authority.mode == .power &&
    personnelActions62 appointments == [[⟨"cn.action.decideNominee"⟩], [⟨"cn.action.decideNominee"⟩]] &&
    appointments.map nominators62 == [[⟨"cn.office.president"⟩], [⟨"cn.office.premier"⟩]] &&
    appointments.map offices62 == [[⟨"cn.office.premier"⟩],
      [⟨"cn.office.vicePremier"⟩, ⟨"cn.office.stateCouncillor"⟩, ⟨"cn.office.minister"⟩, ⟨"cn.office.commissionDirector"⟩, ⟨"cn.office.auditorGeneral"⟩, ⟨"cn.office.secretaryGeneral"⟩]] &&
    personnelActions62 military == [[⟨"cn.action.elect"⟩], [⟨"cn.action.decideNominee"⟩]] &&
    military.map nominators62 == [[], [⟨"cn.office.militaryChair"⟩]] &&
    military.map offices62 == [[⟨"cn.office.militaryChair"⟩], [⟨"cn.office.militaryMember"⟩]]

-- 同项的两个分句有不同提名条件。第五项的主席／总理提名也不属于第六项。
#guard editions62.all fun edition => (powers62In edition).any fun authority =>
  let selection := Personnel.selectionItemRoutesFor authority
  match selection[1]?, selection[2]? with
  | some government, some [chair, member] =>
    let premierOnly := fun nominator : Personnel.Nominator =>
      if nominator == .premier then FactStatus.established else .undetermined
    chair == ⟨npcOrgId, .elect, .militaryChair, none⟩ &&
    member == ⟨npcOrgId, .decideNominee, .militaryMember, some .militaryChair⟩ &&
    chair.nominationEvidence premierOnly == .established &&
    member.nominationEvidence premierOnly == .undetermined &&
      government.any (fun power => power.office == .premier && power.nomination == some .president) &&
      government.any (fun power => power.office == .vicePremier && power.nomination == some .premier) &&
      government.all (·.nomination != some .militaryChair)
  | _, _ => false

-- 同一不适当判断只影响常委会决定，不扩张到预算。
#guard editions62.all fun edition => (powers62In edition).any fun authority =>
  let listedAt := ListedPowers.listedPowerFor authority
  [FactStatus.established,.negated,.undetermined].all fun status =>
    listedAt npcOrgId .change .standingCommitteeDecision status == status &&
      listedAt npcOrgId .approve .stateBudget status == .established

#guard (powers.modelAt .amended1980).isNone
#guard editions62.all fun requested => editions62.all fun supplied =>
  ((powers.retainedSyntax supplied).join).any fun tree =>
    (powers.retainedSource.evaluate requested tree).isSome ==
      ((requested == .amended2018) == (supplied == .amended2018))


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
