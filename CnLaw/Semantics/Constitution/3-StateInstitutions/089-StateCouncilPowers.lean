import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

/-!
# 国务院列举职权

逐项读取各版职权。项内并列分句及其限定分别保留，不从职权推出个案行使。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax

formalized_article article89
  retained_from .enacted1982
  source 89
  where
  | S powers source "1"
    | PROPN "国务院" .nsubj =>
        use_term identity.cabinetTerm as cabinet =>
          { explanation := "各项职权属于国务院。" }
    | VERB
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm as exercise =>
            { explanation := "统领各子项的职权。" }
      | NOUN
        | DET .adjunction .det
          | DET "下列", { explanation := "下位项依此列举。" }
        | NOUN "职权" => model modality : NKind := .power => { explanation := "限于职权登记。" }
      | PUNCT "："
      | VERB as items
        | VERB source "1[1].1"
          | PUNCT "（一）"
          | ADP .adjunction .obl
            , { description := "宪法和法律共同约束本项三类行为。", adjunctDistribution := .distributive }
            | ADP "根据", { explanation := "引出并列制定依据。" }
            | NOUN .obl
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm as constitution2
              | CCONJ "和", { explanation := "宪法和法律都是依据。" }
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm as statute4
          | PUNCT "，" .punct
          | VERB
            | VERB "规定" =>
                model prescribeBinding5 : ObjectId := ⟨"cn.action.prescribe"⟩
            | NOUN .obj
              | NOUN "行政措施" =>
                  model administrativeMeasureBinding6 : ObjectId := ⟨"cn.qualifier.administrativeMeasure"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "制定" =>
                model enactBinding7 : ObjectId := ⟨"cn.action.enact"⟩
            | NOUN .obj
              | NOUN "行政法规" =>
                  model administrativeRegulationBinding8 : ObjectId := ⟨"cn.qualifier.administrativeRegulation"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "发布" =>
                model issueBinding9 : ObjectId := ⟨"cn.action.issue"⟩
            | NOUN .obj
              | NOUN "决定" =>
                  model decisionBinding10 : ObjectId := ⟨"cn.qualifier.decision"⟩
              | CCONJ "和", { explanation := "两种同级文书。" }
              | NOUN "命令" .conj =>
                  model orderBinding12 : ObjectId := ⟨"cn.qualifier.order"⟩
          | PUNCT "；"
        | VERB source "1[1].2"
          | PUNCT "（二）"
          | VERB
            | ADP .adjunction .obl
              | ADP "向", { explanation := "引出可接收议案的两个机关。" }
              | NOUN .obl
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as npc14
                | CCONJ "或者", { explanation := "两机关分别可以为议案相对方。" }
                | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as npcsc16
            | VERB "提出" =>
                model submitBinding17 : ObjectId := ⟨"cn.action.submit"⟩
            | NOUN .obj
              | NOUN "议案" =>
                  model billBinding18 : ObjectId := ⟨"cn.qualifier.bill"⟩
          | PUNCT "；"
        | VERB source "1[1].3"
          | PUNCT "（三）"
          | VERB
            | VERB "规定" =>
                model prescribeBinding19 : ObjectId := ⟨"cn.action.prescribe"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                , { description := "任务和职责各自受所属机关限定。", adjunctDistribution := .distributive }
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm as ministry20
                  | CCONJ "和", { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm as commission22
                | PART "的"
              | NOUN
                | NOUN "任务" =>
                    model taskBinding24 : ObjectId := ⟨"cn.qualifier.task"⟩
                | CCONJ "和", { explanation := "任务和职责都由前置部委限定。" }
                | NOUN "职责" .conj =>
                    model dutyBinding26 : ObjectId := ⟨"cn.qualifier.duty"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB
              | ADV "统一" .advmod =>
                  model unifiedBinding27 : ObjectId := ⟨"cn.qualifier.unified"⟩
              | VERB "领导" =>
                  model leadBinding28 : ObjectId := ⟨"cn.action.lead"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm as ministry29
                  | CCONJ "和", { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm as commission31
                | PART "的"
              | NOUN "工作" =>
                  model workBinding33 : ObjectId := ⟨"cn.qualifier.work"⟩
          | PUNCT "，"
          | CCONJ "并且", { explanation := "后句另指部委范围以外的全国性行政工作。" }
          | VERB .conj
            | VERB "领导" =>
                model leadBinding35 : ObjectId := ⟨"cn.action.lead"⟩
            | NOUN .obj
              | VERB .adjunction .acl
                | VERB "不属于" =>
                    model notWithinBinding36 : ObjectId := ⟨"cn.qualifier.notWithin"⟩
                | NOUN .obj
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm as ministry37
                  | CCONJ "和", { explanation := "两类部委共同受本分句限定。" }
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm as commission39
                | PART "的", { explanation := "排除已属于各部委的工作。" }
              | ADJ .adjunction .amod
                | ADJ "全国性" =>
                    model nationalScopeBinding41 : ObjectId := ⟨"cn.qualifier.nationalScope"⟩
                | PART "的", { explanation := "限于全国性的工作。" }
              | NOUN "行政工作" =>
                  model administrativeWorkBinding43 : ObjectId := ⟨"cn.qualifier.administrativeWork"⟩
          | PUNCT "；"
        | VERB source "1[1].4"
          | PUNCT "（四）"
          | VERB
            | VERB
              | ADV "统一" .advmod =>
                  model unifiedBinding44 : ObjectId := ⟨"cn.qualifier.unified"⟩
              | VERB "领导" =>
                  model leadBinding45 : ObjectId := ⟨"cn.action.lead"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN
                  | DET "全国地方各级" .det =>
                      model allLocalLevelsBinding46 : ObjectId := ⟨"cn.qualifier.allLocalLevels"⟩
                  | NOUN "国家行政机关" =>
                      model localAdministrativeOrganBinding47 : ObjectId := ⟨"cn.qualifier.localAdministrativeOrgan"⟩
                | PART "的"
              | NOUN "工作" =>
                  model workBinding49 : ObjectId := ⟨"cn.qualifier.work"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "规定" =>
                model prescribeBinding50 : ObjectId := ⟨"cn.action.prescribe"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN
                  | NOUN .adjunction .nmod
                    | NOUN .adjunction .nmod
                      | NOUN
                        | NOUN "中央" =>
                            model centralBinding51 : ObjectId := ⟨"cn.qualifier.central"⟩
                        | CCONJ "和", { explanation := "中央与后列地方层级构成划分两侧。" }
                        | NOUN .conj
                          | NOUN "省" =>
                              model provinceBinding53 : ObjectId := ⟨"cn.qualifier.province"⟩
                          | PUNCT "、"
                          | NOUN "自治区" .conj =>
                              model autonomousRegionBinding54 : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩
                          | PUNCT "、"
                          | NOUN "直辖市" .conj =>
                              model municipalityBinding55 : ObjectId := ⟨"cn.qualifier.municipality"⟩
                      | PART "的"
                    | NOUN "国家行政机关" =>
                        model stateAdministrativeOrganBinding57 : ObjectId := ⟨"cn.qualifier.stateAdministrativeOrgan"⟩
                    | PART "的", { explanation := "职权归属这些国家行政机关。" }
                  | NOUN "职权" =>
                      model competenceBinding59 : ObjectId := ⟨"cn.qualifier.competence"⟩
                | PART "的"
              | ADJ "具体" .amod =>
                  model specificBinding61 : ObjectId := ⟨"cn.qualifier.specific"⟩
              | NOUN "划分" =>
                  model allocationBinding62 : ObjectId := ⟨"cn.qualifier.allocation"⟩
          | PUNCT "；"
        | VERB source "1[1].5"
          | PUNCT "（五）"
          | VERB
            | VERB
              | VERB "编制" =>
                  model prepareBinding63 : ObjectId := ⟨"cn.action.prepare"⟩
              | CCONJ "和"
              | VERB "执行" .conj =>
                  model implementBinding65 : ObjectId := ⟨"cn.action.implement"⟩
            | NOUN .obj
              | NOUN
                | NOUN .adjunction .nmod
                  | NOUN "国民经济" =>
                      model nationalEconomyBinding66 : ObjectId := ⟨"cn.qualifier.nationalEconomy"⟩
                  | CCONJ "和", { explanation := "共同修饰发展计划。" }
                  | NOUN "社会" .conj =>
                      model societyBinding68 : ObjectId := ⟨"cn.qualifier.society"⟩
                | NOUN "发展计划" =>
                    model developmentPlanBinding69 : ObjectId := ⟨"cn.qualifier.developmentPlan"⟩
              | CCONJ "和", { explanation := "计划与国家预算同为编制和执行的对象。" }
              | NOUN "国家预算" .conj =>
                  model stateBudgetBinding71 : ObjectId := ⟨"cn.qualifier.stateBudget"⟩
          | PUNCT "；"
        | VERB source "1[1].6"
          | PUNCT "（六）"
          | VERB
            | VERB
              | VERB "领导" =>
                  model leadBinding72 : ObjectId := ⟨"cn.action.lead"⟩
              | CCONJ "和"
              | VERB "管理" .conj =>
                  model manageBinding74 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN "经济工作" =>
                  model economicWorkBinding75 : ObjectId := ⟨"cn.qualifier.economicWork"⟩
              | CCONJ "和", { explanation := "连接经济工作和建设领域。" }
              | NOUN .conj
                | NOUN "城乡建设" =>
                    model urbanRuralDevelopmentBinding77 : ObjectId := ⟨"cn.qualifier.urbanRuralDevelopment"⟩
                | PUNCT "、" retained_from .amended2018
                | NOUN "生态文明建设" .conj retained_from .amended2018 =>
                    model ecologicalCivilizationBinding78 : ObjectId := ⟨"cn.qualifier.ecologicalCivilization"⟩
          | PUNCT "；"
        | VERB source "1[1].7"
          | PUNCT "（七）"
          | VERB
            | VERB
              | VERB "领导" =>
                  model leadBinding79 : ObjectId := ⟨"cn.action.lead"⟩
              | CCONJ "和"
              | VERB "管理" .conj =>
                  model manageBinding81 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN "教育" =>
                    model educationBinding82 : ObjectId := ⟨"cn.qualifier.education"⟩
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model scienceBinding83 : ObjectId := ⟨"cn.qualifier.science"⟩
                | PUNCT "、"
                | NOUN "文化" .conj =>
                    model cultureBinding84 : ObjectId := ⟨"cn.qualifier.culture"⟩
                | PUNCT "、"
                | NOUN "卫生" .conj =>
                    model healthBinding85 : ObjectId := ⟨"cn.qualifier.health"⟩
                | PUNCT "、"
                | NOUN "体育" .conj =>
                    model sportsBinding86 : ObjectId := ⟨"cn.qualifier.sports"⟩
                | CCONJ "和", { explanation := "六个领域共同限定工作。" }
                | NOUN "计划生育" .conj =>
                    model familyPlanningBinding88 : ObjectId := ⟨"cn.qualifier.familyPlanning"⟩
              | NOUN "工作" =>
                  model workBinding89 : ObjectId := ⟨"cn.qualifier.work"⟩
          | PUNCT "；"
        | VERB source "1[1].8"
          | PUNCT "（八）"
          | VERB
            | VERB
              | VERB "领导" =>
                  model leadBinding90 : ObjectId := ⟨"cn.action.lead"⟩
              | CCONJ "和"
              | VERB "管理" .conj =>
                  model manageBinding92 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN
                  | NOUN "民政" =>
                      model civilAffairsBinding93 : ObjectId := ⟨"cn.qualifier.civilAffairs"⟩
                  | PUNCT "、"
                  | NOUN "公安" .conj =>
                      model publicSecurityBinding94 : ObjectId := ⟨"cn.qualifier.publicSecurity"⟩
                  | PUNCT "、"
                  | NOUN "司法行政" .conj =>
                      model judicialAdministrationBinding95 : ObjectId := ⟨"cn.qualifier.judicialAdministration"⟩
                  | CCONJ "和" through .amended2004 => { explanation := "连接旧版工作范围的并列末项「监察」。" }
                  | NOUN "监察" .conj through .amended2004 =>
                      model historicalAdministrativeSupervisionBinding97 : ObjectId := ⟨"cn.qualifier.historicalAdministrativeSupervision"⟩
                | PART "等" .det =>
                    model nonExhaustiveBinding98 : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
              | NOUN "工作" =>
                  model workBinding99 : ObjectId := ⟨"cn.qualifier.work"⟩
          | PUNCT "；"
        | VERB source "1[1].9"
          | PUNCT "（九）"
          | VERB
            | VERB "管理" =>
                model manageBinding100 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN "对外事务" =>
                  model foreignAffairsBinding101 : ObjectId := ⟨"cn.qualifier.foreignAffairs"⟩
          | PUNCT "，"
          | VERB .conj
            | ADP .adjunction .obl
              | ADP "同", { explanation := "条约和协定的相对方。" }
              | NOUN "外国" .obl =>
                  model foreignStateBinding103 : ObjectId := ⟨"cn.qualifier.foreignState"⟩
            | VERB "缔结" =>
                model concludeBinding104 : ObjectId := ⟨"cn.action.conclude"⟩
            | NOUN .obj
              | NOUN "条约" =>
                  model treatyBinding105 : ObjectId := ⟨"cn.qualifier.treaty"⟩
              | CCONJ "和", { explanation := "两种可缔结的文书。" }
              | NOUN "协定" .conj =>
                  model agreementBinding107 : ObjectId := ⟨"cn.qualifier.agreement"⟩
          | PUNCT "；"
        | VERB source "1[1].10"
          | PUNCT "（十）"
          | VERB
            | VERB
              | VERB "领导" =>
                  model leadBinding108 : ObjectId := ⟨"cn.action.lead"⟩
              | CCONJ "和"
              | VERB "管理" .conj =>
                  model manageBinding110 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN "国防建设事业" =>
                  model defenseDevelopmentBinding111 : ObjectId := ⟨"cn.qualifier.defenseDevelopment"⟩
          | PUNCT "；"
        | VERB source "1[1].11"
          | PUNCT "（十一）"
          | VERB
            | VERB
              | VERB "领导" =>
                  model leadBinding112 : ObjectId := ⟨"cn.action.lead"⟩
              | CCONJ "和"
              | VERB "管理" .conj =>
                  model manageBinding114 : ObjectId := ⟨"cn.action.manage"⟩
            | NOUN .obj
              | NOUN "民族事务" =>
                  model ethnicAffairsBinding115 : ObjectId := ⟨"cn.qualifier.ethnicAffairs"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "保障" =>
                model safeguardBinding116 : ObjectId := ⟨"cn.action.safeguard"⟩
            | NOUN .obj
              | NOUN
                | NOUN .adjunction .nmod
                  | NOUN "少数民族" =>
                      model ethnicMinoritiesBinding117 : ObjectId := ⟨"cn.qualifier.ethnicMinorities"⟩
                  | PART "的"
                | NOUN "平等权利" =>
                    model equalRightsBinding119 : ObjectId := ⟨"cn.qualifier.equalRights"⟩
              | CCONJ "和", { explanation := "连接具有不同权利主体的两类权利。" }
              | NOUN .conj
                | NOUN .adjunction .nmod
                  | NOUN "民族自治地方" =>
                      model ethnicAutonomousAreasBinding121 : ObjectId := ⟨"cn.qualifier.ethnicAutonomousAreas"⟩
                  | PART "的"
                | NOUN "自治权利" =>
                    model autonomyRightsBinding123 : ObjectId := ⟨"cn.qualifier.autonomyRights"⟩
          | PUNCT "；"
        | VERB source "1[1].12"
          | PUNCT "（十二）"
          | VERB
            | VERB "保护" =>
                model protectBinding124 : ObjectId := ⟨"cn.action.protect"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                , { description := "权利和利益均属于华侨。", adjunctDistribution := .distributive }
                | NOUN "华侨" =>
                    model overseasChineseBinding125 : ObjectId := ⟨"cn.qualifier.overseasChinese"⟩
                | PART "的"
              | ADJ .adjunction .amod
                , { description := "正当同时限定权利和利益。", adjunctDistribution := .distributive }
                | ADJ "正当" =>
                    model properBinding127 : ObjectId := ⟨"cn.qualifier.proper"⟩
                | PART "的", { explanation := "共同限定华侨的权利和利益。" }
              | NOUN
                | NOUN "权利" =>
                    model rightBinding129 : ObjectId := ⟨"cn.qualifier.right"⟩
                | CCONJ "和", { explanation := "保护同时及于权利和利益。" }
                | NOUN "利益" .conj =>
                    model interestBinding131 : ObjectId := ⟨"cn.qualifier.interest"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "保护" =>
                model protectBinding132 : ObjectId := ⟨"cn.action.protect"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                , { description := "权利和利益均受实际主体限定。", adjunctDistribution := .distributive }
                | NOUN
                  | NOUN "归侨" =>
                      model returnedOverseasChineseBinding133 : ObjectId := ⟨"cn.qualifier.returnedOverseasChinese"⟩
                  | CCONJ "和", { explanation := "归侨和侨眷的权利利益同受保护。" }
                  | NOUN "侨眷" .conj =>
                      model relativesOfOverseasChineseBinding135 : ObjectId := ⟨"cn.qualifier.relativesOfOverseasChinese"⟩
                | PART "的"
              | ADJ .adjunction .amod
                , { description := "合法同时限定权利和利益。", adjunctDistribution := .distributive }
                | ADJ "合法" =>
                    model lawfulBinding137 : ObjectId := ⟨"cn.qualifier.lawful"⟩
                | PART "的", { explanation := "合法限定后面的权利和利益。" }
              | NOUN
                | NOUN "权利" =>
                    model rightBinding139 : ObjectId := ⟨"cn.qualifier.right"⟩
                | CCONJ "和", { explanation := "连接两个保护对象。" }
                | NOUN "利益" .conj =>
                    model interestBinding141 : ObjectId := ⟨"cn.qualifier.interest"⟩
          | PUNCT "；"
        | VERB source "1[1].13"
          | PUNCT "（十三）"
          | VERB
            | VERB
              | VERB "改变" =>
                  model alterBinding142 : ObjectId := ⟨"cn.action.alter"⟩
              | CCONJ "或者", { explanation := "改变与撤销是不同处置方式。" }
              | VERB "撤销" .conj =>
                  model revokeBinding144 : ObjectId := ⟨"cn.action.revoke"⟩
            | NOUN .obj
              | VERB .adjunction .acl
                , { description := "发布机关限定并列的每一种文书。", adjunctDistribution := .distributive }
                | NOUN .nsubj
                  | NOUN "各部" =>
                      use_term departmentResponsibility.ministryTerm as ministry145
                  | PUNCT "、"
                  | NOUN "各委员会" .conj =>
                      use_term departmentResponsibility.commissionTerm as commission146
                | VERB "发布" =>
                    model publicationBinding147 : ObjectId := ⟨"cn.qualifier.publication"⟩
                | PART "的", { explanation := "文书须由该组部委发布。" }
              | ADJ .adjunction .amod
                , { description := "各文种分别受不适当限定。", adjunctDistribution := .distributive }
                | ADJ "不适当" =>
                    model inappropriateBinding149 : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
                | PART "的", { explanation := "不适当限定文书。" }
              | NOUN
                | NOUN "命令" =>
                    model orderBinding151 : ObjectId := ⟨"cn.qualifier.order"⟩
                | PUNCT "、"
                | NOUN "指示" .conj =>
                    model instructionBinding152 : ObjectId := ⟨"cn.qualifier.instruction"⟩
                | CCONJ "和", { explanation := "列举同源三类文书。" }
                | NOUN "规章" .conj =>
                    model ruleBinding154 : ObjectId := ⟨"cn.qualifier.rule"⟩
          | PUNCT "；"
        | VERB source "1[1].14"
          | PUNCT "（十四）"
          | VERB
            | VERB
              | VERB "改变" =>
                  model alterBinding155 : ObjectId := ⟨"cn.action.alter"⟩
              | CCONJ "或者", { explanation := "改变与撤销是不同处置方式。" }
              | VERB "撤销" .conj =>
                  model revokeBinding157 : ObjectId := ⟨"cn.action.revoke"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                , { description := "地方各级国家行政机关限定决定和命令。", adjunctDistribution := .distributive }
                | NOUN
                  | DET "地方各级" .det =>
                      model localLevelsBinding158 : ObjectId := ⟨"cn.qualifier.localLevels"⟩
                  | NOUN "国家行政机关" =>
                      model localAdministrativeOrganBinding159 : ObjectId := ⟨"cn.qualifier.localAdministrativeOrgan"⟩
                | PART "的"
              | ADJ .adjunction .amod
                , { description := "各文种分别受不适当限定。", adjunctDistribution := .distributive }
                | ADJ "不适当" =>
                    model inappropriateBinding161 : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
                | PART "的", { explanation := "不适当限定文书。" }
              | NOUN
                | NOUN "决定" =>
                    model decisionBinding163 : ObjectId := ⟨"cn.qualifier.decision"⟩
                | CCONJ "和", { explanation := "地方行政机关分支只列决定和命令。" }
                | NOUN "命令" .conj =>
                    model orderBinding165 : ObjectId := ⟨"cn.qualifier.order"⟩
          | PUNCT "；"
        | VERB source "1[1].15"
          | PUNCT "（十五）"
          | VERB
            | VERB "批准" =>
                model approveBinding166 : ObjectId := ⟨"cn.action.approve"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN
                  | NOUN "省" =>
                      model provinceBinding167 : ObjectId := ⟨"cn.qualifier.province"⟩
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      model autonomousRegionBinding168 : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩
                  | PUNCT "、"
                  | NOUN "直辖市" .conj =>
                      model municipalityBinding169 : ObjectId := ⟨"cn.qualifier.municipality"⟩
                | PART "的"
              | NOUN "区域划分" =>
                  model territorialDivisionBinding171 : ObjectId := ⟨"cn.qualifier.territorialDivision"⟩
          | PUNCT "，"
          | VERB .conj
            | VERB "批准" =>
                model approveBinding172 : ObjectId := ⟨"cn.action.approve"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                , { description := "建置和区域划分均受行政区范围限定。", adjunctDistribution := .distributive }
                | NOUN
                  | NOUN "自治州" =>
                      model autonomousPrefectureBinding173 : ObjectId := ⟨"cn.qualifier.autonomousPrefecture"⟩
                  | PUNCT "、"
                  | NOUN "县" .conj =>
                      model countyBinding174 : ObjectId := ⟨"cn.qualifier.county"⟩
                  | PUNCT "、"
                  | NOUN "自治县" .conj =>
                      model autonomousCountyBinding175 : ObjectId := ⟨"cn.qualifier.autonomousCounty"⟩
                  | PUNCT "、"
                  | NOUN "市" .conj =>
                      model cityBinding176 : ObjectId := ⟨"cn.qualifier.city"⟩
                | PART "的"
              | NOUN
                | NOUN "建置" =>
                    model establishmentBinding178 : ObjectId := ⟨"cn.qualifier.establishment"⟩
                | CCONJ "和", { explanation := "批准事项为建置和区域划分。" }
                | NOUN "区域划分" .conj =>
                    model territorialDivisionBinding180 : ObjectId := ⟨"cn.qualifier.territorialDivision"⟩
          | PUNCT "；"
        | VERB source "1[1].16"
          | PUNCT "（十六）"
          | VERB
            | ADP .adjunction .advmod retained_from .amended2004
              | ADP "依照", { explanation := "引出本分句的法定依据。" }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm as statute182
              | VERB "规定" =>
                  model statutoryRuleBinding183 : ObjectId := ⟨"cn.qualifier.statutoryRule"⟩
            | VERB "决定" =>
                model decideBinding184 : ObjectId := ⟨"cn.action.decide"⟩
            | NOUN .obj through .amended1999
              | NOUN .adjunction .nmod
                | NOUN .adjunction .nmod
                  | NOUN
                    | NOUN "省" =>
                        model provinceBinding185 : ObjectId := ⟨"cn.qualifier.province"⟩
                    | PUNCT "、"
                    | NOUN "自治区" .conj =>
                        model autonomousRegionBinding186 : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩
                    | PUNCT "、"
                    | NOUN "直辖市" .conj =>
                        model municipalityBinding187 : ObjectId := ⟨"cn.qualifier.municipality"⟩
                  | PART "的"
                | ADP "范围内" =>
                    model withinBinding189 : ObjectId := ⟨"cn.qualifier.within"⟩
                | NOUN "部分地区" =>
                    model partialTerritoryBinding190 : ObjectId := ⟨"cn.qualifier.partialTerritory"⟩
                | PART "的" through .amended1999 => { explanation := "旧版由此把部分地区连到所决定的戒严。" }
              | NOUN "戒严" through .amended1999 =>
                  model martialLawBinding192 : ObjectId := ⟨"cn.qualifier.martialLaw"⟩
            | S .ccomp retained_from .amended2004
              | NOUN .nsubj
                | NOUN .adjunction .nmod
                  | NOUN
                    | NOUN "省" =>
                        model provinceBinding185After2004 : ObjectId := ⟨"cn.qualifier.province"⟩
                    | PUNCT "、"
                    | NOUN "自治区" .conj =>
                        model autonomousRegionBinding186After2004 : ObjectId := ⟨"cn.qualifier.autonomousRegion"⟩
                    | PUNCT "、"
                    | NOUN "直辖市" .conj =>
                        model municipalityBinding187After2004 : ObjectId := ⟨"cn.qualifier.municipality"⟩
                  | PART "的"
                | ADP "范围内" =>
                    model withinBinding189After2004 : ObjectId := ⟨"cn.qualifier.within"⟩
                | NOUN "部分地区" =>
                    model partialTerritoryBinding190After2004 : ObjectId := ⟨"cn.qualifier.partialTerritory"⟩
              | VERB
                | VERB "进入" =>
                  model entryBinding193 : ObjectId := ⟨"cn.qualifier.entry"⟩
                | NOUN "紧急状态" .obj =>
                  model emergencyStatusBinding194 : ObjectId := ⟨"cn.qualifier.emergencyStatus"⟩
          | PUNCT "；"
        | VERB source "1[1].17"
          | PUNCT "（十七）"
          | VERB
            | VERB "审定" =>
                model examineAndDetermineBinding195 : ObjectId := ⟨"cn.action.examineAndDetermine"⟩
            | NOUN .obj
              | NOUN .adjunction .nmod
                | NOUN "行政机构" =>
                    model administrativeBodyBinding196 : ObjectId := ⟨"cn.qualifier.administrativeBody"⟩
                | PART "的"
              | NOUN "编制" =>
                  model staffingBinding198 : ObjectId := ⟨"cn.qualifier.staffing"⟩
          | PUNCT "，"
          | VERB .conj
            | ADP .adjunction .advmod
              | ADP "依照", { explanation := "引出本分句的法定依据。" }
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm as statute200
              | VERB "规定" =>
                  model statutoryRuleBinding201 : ObjectId := ⟨"cn.qualifier.statutoryRule"⟩
            | VERB
              | VERB "任免" =>
                  model appointRemoveBinding202 : ObjectId := ⟨"cn.action.appointRemove"⟩
              | PUNCT "、"
              | VERB "培训" .conj =>
                  model trainBinding203 : ObjectId := ⟨"cn.action.train"⟩
              | PUNCT "、"
              | VERB "考核" .conj =>
                  model assessBinding204 : ObjectId := ⟨"cn.action.assess"⟩
              | CCONJ "和", { explanation := "所列行为同受法律限定。" }
              | VERB "奖惩" .conj =>
                  model rewardDisciplineBinding206 : ObjectId := ⟨"cn.action.rewardDiscipline"⟩
            | NOUN .obj
              | NOUN "行政人员" =>
                  model administrativePersonnelBinding207 : ObjectId := ⟨"cn.qualifier.administrativePersonnel"⟩
          | PUNCT "；"
        | VERB source "1[1].18"
          | PUNCT "（十八）"
          | NOUN
            | VERB .adjunction .acl
              | NOUN .nsubj
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as npc208
                | CCONJ "和", { explanation := "两个机关并列为授权来源。" }
                | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as npcsc210
              | VERB "授予" =>
                  model delegateBinding211 : ObjectId := ⟨"cn.qualifier.delegate"⟩
              | PART "的", { explanation := "确有授权是其他职权的依据。" }
            | DET "其他" .det =>
                model otherBinding213 : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
            | NOUN "职权" =>
                model delegatedBasis214 : ObjectId := ⟨"cn.delegation.legislativeGrant"⟩ =>
                  { explanation := "引用同一法律概念。" }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Kernel.Syntax.Tree.Enumeration
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»

namespace CnLaw.Semantics.Constitution.Tests.PowerContract089
open CnLaw CnLaw.Objects CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilPowers
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def expected : List (Nat × Lean.Name × ObjectId) := [
  (1,`powers.prescribeBinding5,⟨"cn.action.prescribe"⟩),
  (1,`powers.enactBinding7,⟨"cn.action.enact"⟩),
  (1,`powers.issueBinding9,⟨"cn.action.issue"⟩),
  (2,`powers.submitBinding17,⟨"cn.action.submit"⟩),
  (3,`powers.prescribeBinding19,⟨"cn.action.prescribe"⟩),
  (3,`powers.leadBinding28,⟨"cn.action.lead"⟩),
  (3,`powers.leadBinding35,⟨"cn.action.lead"⟩),
  (4,`powers.leadBinding45,⟨"cn.action.lead"⟩),
  (4,`powers.prescribeBinding50,⟨"cn.action.prescribe"⟩),
  (5,`powers.prepareBinding63,⟨"cn.action.prepare"⟩),
  (5,`powers.implementBinding65,⟨"cn.action.implement"⟩),
  (6,`powers.leadBinding72,⟨"cn.action.lead"⟩),
  (6,`powers.manageBinding74,⟨"cn.action.manage"⟩),
  (7,`powers.leadBinding79,⟨"cn.action.lead"⟩),
  (7,`powers.manageBinding81,⟨"cn.action.manage"⟩),
  (8,`powers.leadBinding90,⟨"cn.action.lead"⟩),
  (8,`powers.manageBinding92,⟨"cn.action.manage"⟩),
  (9,`powers.manageBinding100,⟨"cn.action.manage"⟩),
  (9,`powers.concludeBinding104,⟨"cn.action.conclude"⟩),
  (10,`powers.leadBinding108,⟨"cn.action.lead"⟩),
  (10,`powers.manageBinding110,⟨"cn.action.manage"⟩),
  (11,`powers.leadBinding112,⟨"cn.action.lead"⟩),
  (11,`powers.manageBinding114,⟨"cn.action.manage"⟩),
  (11,`powers.safeguardBinding116,⟨"cn.action.safeguard"⟩),
  (12,`powers.protectBinding124,⟨"cn.action.protect"⟩),
  (12,`powers.protectBinding132,⟨"cn.action.protect"⟩),
  (13,`powers.alterBinding142,⟨"cn.action.alter"⟩),
  (13,`powers.revokeBinding144,⟨"cn.action.revoke"⟩),
  (14,`powers.alterBinding155,⟨"cn.action.alter"⟩),
  (14,`powers.revokeBinding157,⟨"cn.action.revoke"⟩),
  (15,`powers.approveBinding166,⟨"cn.action.approve"⟩),
  (15,`powers.approveBinding172,⟨"cn.action.approve"⟩),
  (16,`powers.decideBinding184,⟨"cn.action.decide"⟩),
  (17,`powers.examineAndDetermineBinding195,⟨"cn.action.examineAndDetermine"⟩),
  (17,`powers.appointRemoveBinding202,⟨"cn.action.appointRemove"⟩),
  (17,`powers.trainBinding203,⟨"cn.action.train"⟩),
  (17,`powers.assessBinding204,⟨"cn.action.assess"⟩),
  (17,`powers.rewardDisciplineBinding206,⟨"cn.action.rewardDiscipline"⟩)]
private def database := registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph13.preamble,CnLaw.Semantics.Constitution.RuleOfLaw.article5,CnLaw.Semantics.Constitution.StateInstitution.article62,CnLaw.Semantics.Constitution.StateCouncilIdentity.article85,CnLaw.Semantics.Constitution.StateCouncilPowers.article89,CnLaw.Semantics.Constitution.StateCouncilOrganization.article86]
private def checkActions (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article89.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let .ok actor := query s `powers.cabinet | return false
  let .ok resolved := actor.cursor.resolve `identity.cabinetTerm | return false
  let some bound := resolved.origin.binding | return false
  if bound.referent != some (.object ⟨"cn-state-council"⟩) && bound.identity != some ⟨"cn-state-council"⟩ then return false
  if !(List.range 18).all (fun i =>
      match list.cursor.powerItem (.sentence "1" 1 [i+1]) with
      | .ok item => item.subject.any (·.id == actor.id) && item.modality.modality == some .power
      | .error _ => false) then return false
  let .ok residual := list.cursor.powerItem (.sentence "1" 1 [18]) | return false
  let .ok basis := query s `powers.delegatedBasis214 | return false
  let .ok extent := query s `powers.otherBinding213 | return false
  if !(residual.item.node.start ≤ basis.id && basis.id ≤ residual.item.id &&
      residual.item.node.start ≤ extent.id && extent.id ≤ residual.item.id &&
      basis.cursor.identity == some ⟨"cn.delegation.legislativeGrant"⟩ &&
      extent.cursor.binding.any (·.meaning == some (.enumerationExtent .nonExhaustive)) &&
      (list.cursor.powerItem (.sentence "1" 1 [19])).toOption.isNone) then return false
  return expected.all fun (number,name,identity) => Id.run do
    let .ok item := list.cursor.powerItem (.sentence "1" 1 [number]) | return false
    let .ok action := item.action name | return false
    let wrong := (expected.filter (fun (other,_,_) => other != number)).all fun (_,other,_) =>
      (item.action other).toOption.isNone
    let .ok yes := action.evaluate .established (fun _ => .established) | return false
    let .ok no := action.evaluate .negated (fun _ => .established) | return false
    let .ok unknown := action.evaluate .undetermined (fun _ => .established) | return false
    return action.action.identity == some identity && wrong &&
      action.prohibitions.isEmpty && yes == .established && no == .negated && unknown == .undetermined

#guard supportedEditions.all checkActions

private def checkScopes (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article89.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let .ok constitution := query s `powers.constitution2 | return false
  let .ok statute := query s `powers.statute4 | return false
  let .ok cRef := constitution.cursor.resolve `constitutionalSupremacy.constitutionTerm | return false
  let .ok lRef := statute.cursor.resolve `constitutionalSupremacy.nationalLawTerm | return false
  let chars := s.record.tree.index.text.toList
  let spell := fun (c : Cursor s) => String.ofList ((chars.drop c.node.first).take (c.node.stop-c.node.first))
  let inside := fun (roots : List (Cursor s)) name =>
    match query s name with
    | .ok hit => roots.any (fun root => root.node.start ≤ hit.id && hit.id ≤ root.id)
    | .error _ => false
  let .ok first := list.cursor.powerItem (.sentence "1" 1 [1]) | return false
  let .ok a := first.action `powers.prescribeBinding5 | return false
  let .ok b := first.action `powers.enactBinding7 | return false
  let .ok c := first.action `powers.issueBinding9 | return false
  let [basisA] := a.arguments.filter (fun root => spell root == "根据宪法和法律") | return false
  let [basisB] := b.arguments.filter (fun root => spell root == "根据宪法和法律") | return false
  let [basisC] := c.arguments.filter (fun root => spell root == "根据宪法和法律") | return false
  let .ok six := list.cursor.powerItem (.sentence "1" 1 [6]) | return false
  let .ok eight := list.cursor.powerItem (.sentence "1" 1 [8]) | return false
  let .ok sixteen := list.cursor.powerItem (.sentence "1" 1 [16]) | return false
  let .ok economic := six.action `powers.leadBinding72 | return false
  let .ok administrative := eight.action `powers.manageBinding92 | return false
  let .ok emergencyAct := sixteen.action `powers.decideBinding184 | return false
  let latest := e == .amended2018
  let modern := e == .amended2004 || latest
  let [work] := administrative.arguments.filter (·.node.row.grammar.dependency == some .obj) | return false
  let .ok extent := work.enumeration | return false
  let .ok marker := query s `powers.nonExhaustiveBinding98 | return false
  let previous := (⟨"cn.qualifier.historicalAdministrativeSupervision"⟩ : ObjectId)
  unless extent.extentSource.id == marker.id && extent.extent == .nonExhaustive &&
      extent.scope.identity == ⟨"cn.qualifier.work"⟩ &&
      (extent.members.any (·.identity == previous)) == !latest &&
      [CnLaw.Organization.FactStatus.established,.negated,.undetermined].all (fun observation =>
        extent.membership previous (fun _ _ => observation) ==
          (if latest then observation else .established)) do return false
  return cRef.origin.identity == some ⟨"cn.constitution"⟩ &&
    lRef.origin.identity == some ⟨"cn.legal.nationalLaw"⟩ &&
    cRef.target.ref == ref && lRef.target.ref == ref && cRef.targetKey == lRef.targetKey &&
    basisA.id == basisB.id && basisB.id == basisC.id &&
    basisA.node.start ≤ constitution.id && constitution.id ≤ basisA.id &&
    basisA.node.start ≤ statute.id && statute.id ≤ basisA.id &&
    inside a.arguments `powers.administrativeMeasureBinding6 &&
    inside b.arguments `powers.administrativeRegulationBinding8 &&
    inside c.arguments `powers.decisionBinding10 && inside c.arguments `powers.orderBinding12 &&
    !inside a.arguments `powers.administrativeRegulationBinding8 &&
    !inside b.arguments `powers.decisionBinding10 &&
    inside economic.arguments `powers.ecologicalCivilizationBinding78 == latest &&
    inside administrative.arguments `powers.historicalAdministrativeSupervisionBinding97 == !latest &&
    inside emergencyAct.arguments `powers.emergencyStatusBinding194 == modern &&
    inside emergencyAct.arguments `powers.martialLawBinding192 == !modern &&
    inside (emergencyAct.conditions ++ emergencyAct.qualifications ++ emergencyAct.arguments)
      `powers.statutoryRuleBinding183 == modern

#guard supportedEditions.all checkScopes

private def checkDistribution (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article89.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let .ok ministry := query s `powers.ministry145 | return false
  let .ok commission := query s `powers.commission146 | return false
  let .ok mRef := ministry.cursor.resolve `departmentResponsibility.ministryTerm | return false
  let .ok cRef := commission.cursor.resolve `departmentResponsibility.commissionTerm | return false
  let some mBinding := mRef.origin.binding | return false
  let some cBinding := cRef.origin.binding | return false
  if mBinding.referent != some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩) ||
    cBinding.referent != some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_commission"⟩) then return false
  for ordinal in [13,14] do
    let .ok item := list.cursor.powerItem (.sentence "1" 1 [ordinal]) | return false
    let .ok alter := item.action (if ordinal == 13 then `powers.alterBinding142 else `powers.alterBinding155) | return false
    let .ok revoke := item.action (if ordinal == 13 then `powers.revokeBinding144 else `powers.revokeBinding157) | return false
    let [arg] := alter.arguments | return false
    let [second] := revoke.arguments | return false
    if arg.id != second.id then return false
    let some group := arg.projectedGroup | return false
    let [issuer, restriction] := group.modifiers | return false
    let keys := group.members.map Cursor.identity
    let expectedKeys : List (Option ObjectId) := if ordinal == 13 then
      [some ⟨"cn.qualifier.order"⟩,some ⟨"cn.qualifier.instruction"⟩,some ⟨"cn.qualifier.rule"⟩]
      else [some ⟨"cn.qualifier.decision"⟩,some ⟨"cn.qualifier.order"⟩]
    if keys != expectedKeys then return false
    let some modifier := restriction.head | return false
    if modifier.identity != some ⟨"cn.qualifier.inappropriate"⟩ then return false
    let expectedIssuer := if ordinal == 13 then [`powers.ministry145,`powers.commission146,`powers.publicationBinding147]
      else [`powers.localLevelsBinding158,`powers.localAdministrativeOrganBinding159]
    for name in expectedIssuer do
      let .ok x := query s name | return false
      if !(issuer.node.start ≤ x.id && x.id ≤ issuer.id) then return false
    if !group.members.all (fun member =>
      (group.modifiersFor member).any (fun modifiers => modifiers.map (·.id) == [issuer.id,restriction.id])) then return false
    if ordinal == 14 && (issuer.node.start ≤ ministry.id && ministry.id ≤ issuer.id ||
        issuer.node.start ≤ commission.id && commission.id ≤ issuer.id) then return false
  return true

#guard supportedEditions.all checkDistribution

open CnLaw.Objects.RelationClaims in
private def checkClassification : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? .amended2018 | return false
  let .ok s := select db (article89.key `powers) (.unique .amended2018 ref) | return false
  let .ok items := query s `powers.items | return false
  let .ok item := items.cursor.powerItem (.sentence "1" 1 [13]) | return false
  let .ok a := item.action `powers.alterBinding142 | return false
  let .ok b := item.action `powers.revokeBinding144 | return false
  let some alter := a.action.identity | return false
  let some revoke := b.action.identity | return false
  let system : ObjectId := ⟨"fixture.system"⟩
  let category : ObjectId := ⟨"fixture.action"⟩
  let lifetime : LegalModel.PropertyPeriod Nat := ⟨fun t => 2 ≤ t && t < 6⟩
  let window : LegalModel.PropertyPeriod Nat := ⟨fun t => t < 5⟩
  let existsFor := fun id => existenceRecord ⟨"fixture.life"⟩ id lifetime (.recorded ()) true
  let classified := classificationRecord ⟨"fixture.class"⟩ system alter category window (.recorded ()) true
  let query := fun records domain subject t =>
    classificationAt records (fun _ _ => true) domain subject category t
  let claims := [existsFor alter, existsFor revoke, classified]
  return query claims system alter 1 == none &&
    query claims system alter 2 == some true &&
    query claims system alter 5 == none &&
    query claims system revoke 2 == none &&
    query claims ⟨"fixture.other"⟩ alter 2 == none &&
    query [classified] system alter 2 == none &&
    query [existenceRecord ⟨"fixture.ended"⟩ alter lifetime (.recorded ()) false,
      classified] system alter 2 == some false

#guard checkClassification


private def checkMutations (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article89.key `powers) (.unique e ref) | return false
  let .ok list := query s `powers.items | return false
  let rows := s.record.tree.rows
  let original := s.record.site
  let index := s.record.tree.index
  if !validate s original rows then return false
  let invalid := fun candidate => candidate != rows &&
    (prepare candidate).any (fun tree => tree.text == index.text) &&
    !validate s original candidate
  for ordinal in [13,14] do
    let .ok item := list.cursor.powerItem (.sentence "1" 1 [ordinal]) | return false
    let .ok action := item.action (if ordinal == 13 then `powers.alterBinding142 else `powers.alterBinding155) | return false
    let [argument] := action.arguments | return false
    let some group := argument.projectedGroup | return false
    let [issuer, restriction] := group.modifiers | return false
    let [i, j, membersRoot] := argument.node.children | return false
    if i != issuer.id || j != restriction.id then return false
    let some members := index.nodes[membersRoot]? | return false
    let .branch arity := members.row.shape | return false
    let .branch top := argument.node.row.shape | return false
    let .ok order := query s (if ordinal == 13 then `powers.orderBinding151 else `powers.orderBinding165) | return false
    if !group.members.any (·.id == order.id) then return false
    let collective := rows.zipIdx.map fun (row,k) =>
      if k == issuer.id then {row with grammar := {row.grammar with distribution := .collective}}
      else row
    let flat := rows.zipIdx.flatMap fun (row,k) =>
      if k == membersRoot then []
      else if k == argument.id then [{row with shape := .branch (top-1+arity)}]
      else [row]
    let missing := rows.zipIdx.map fun (row,k) =>
      if k == order.id then {row with value := none} else row
    if !(invalid collective && invalid flat && invalid missing) then return false
  return true
#guard supportedEditions.all checkMutations

-- 连词和助词只有挂在实际并列或修饰层级才继承该层关系。
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article89] article89 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun phrases =>
    phrases.contains ["各部和各委员会的", "任务和职责"] &&
      phrases.contains ["华侨的", "正当的", "权利和利益"] &&
      phrases.contains ["归侨和侨眷的", "合法的", "权利和利益"] &&
      phrases.contains ["建置", "和", "区域划分"] &&
      phrases.contains ["宪法", "和", "法律"] &&
      phrases.contains ["根据", "宪法和法律"] &&
      phrases.contains ["教育、科学、文化、卫生、体育和计划生育", "工作"] &&
      phrases.contains ["教育", "、", "科学", "、", "文化", "、", "卫生", "、", "体育", "和", "计划生育"] &&
      phrases.contains ["中央和省、自治区、直辖市的", "国家行政机关", "的"] &&
      let oldWork := site.source.provision.edition != "2018-03-11"
      let oldMartialLaw := site.source.provision.edition != "2004-03-14" && oldWork
      let fields := ["民政", "、", "公安", "、", "司法行政"] ++ (if oldWork then ["和", "监察"] else [])
      phrases.contains fields && phrases.contains [String.join fields, "等"] &&
      phrases.contains [String.join fields ++ "等", "工作"] &&
      phrases.contains ["省、自治区、直辖市的", "范围内", "部分地区", "的"] == oldMartialLaw
)).isSome
private def reference := CnLawNational.N.Constitution.S001.i_191.rules
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article89] article89).any fun rows =>
  (rows.filter (·.source.provision.edition == "2018-03-11")).map
    (·.source.quotation) == ["国务院行使下列职权：" ++ String.join (reference.map (·.quote))]

end CnLaw.Semantics.Constitution.Tests.PowerContract089
CNLAW-END-TESTS -/
