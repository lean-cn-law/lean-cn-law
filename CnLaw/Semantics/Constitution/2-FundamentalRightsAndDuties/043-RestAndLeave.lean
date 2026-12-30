import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：休息、休养设施、工作时间和休假制度

劳动者的休息权与国家制定制度的职责分开记录。国家发展劳动者休息
和休养两类设施，也规定职工的工作时间和休假制度。后一句用「职工」
限定制度对象，不把这个限定倒加到第一款的「劳动者」。
-/
namespace CnLaw.Semantics.Constitution.RestAndLeave
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article43
  retained_from .enacted1982
  where
  | S rightToRest source 43 "1"
    | NOUN .nsubj condition worker
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "劳动者所属范围，不附加国籍或职工身份条件。" }
      | NOUN "劳动者" =>
          model worker := developProductivity.workers =>
            { explanation := "沿用劳动者概念；本款不要求先证明属于第二款所说职工。" }
    | VERB
      | VERB "有" => model ascription : NormativeAscription := .ascribes =>
          { explanation := "将休息权系于本款所属劳动者。" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "休息" export_term restTerm =>
              model rest : ObjectId := ⟨"cn.constitution.art43.rest"⟩ =>
                { explanation := "休息是权利内容；本款不直接确定工时和休假天数。" }
          | PART "的", { explanation := "休息是权利的内容。", value := .term rightToRest.rest }
        | NOUN "权利" => model kind : NKind := .right => { explanation := "确认劳动者休息的权利，不意味着已行使权利。" }
    | PUNCT "。"
  | S supportRest source 43 "2"
    | NOUN .nsubj
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "两项制度措施的主体，未指定某一执行机关。" }
    | VERB
      | VERB as developFacilities
        | VERB "发展" => model development : NKind := .duty => { explanation := "对两种用途的设施承担发展职责。" }
        | NOUN .obj
          | S .adjunction .acl
            | NOUN "劳动者" .nsubj =>
                model beneficiary := rightToRest.worker =>
                  { explanation := "设施服务于劳动者；不以职工身份作额外条件。" }
            | VERB as purposes
              | VERB "休息" =>
                  use_term rightToRest.restTerm as resting =>
                    { explanation := "设施供休息使用，复用第一款概念。" }
              | CCONJ "和", { explanation := "两项活动共享劳动者与设施。" }
              | VERB "休养" .conj =>
                  model recuperation : ObjectId := ⟨"cn.constitution.art43.recuperation"⟩ =>
                    { explanation := "与休息并列的设施用途，不据此确定医疗待遇。" }
            | PART "的" .case, { explanation := "设施供劳动者休息和休养。" }
          | NOUN "设施" =>
              model facilities : ObjectId := ⟨"cn.constitution.art43.facilities"⟩ =>
                { explanation := "同一中心语承载休息和休养两项用途，不必是两座不同设施。" }
      | PUNCT "，"
      | VERB .conj as regulateTimeAndLeave
        | VERB "规定" =>
            model regulation : NKind := .duty =>
              { explanation := "国家需规定工时和休假制度，不能用发展设施替代。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN "职工" =>
                model employee := democraticManagement.workers =>
                  { explanation := "本句制度所指职工，复用第十六条的职工概念，不缩限第一款休息权。" }
            | PART "的" .case, { explanation := "职工限定后列两项。" }
            , { description := "共享所属限定分别作用两项制度。", adjunctDistribution := .distributive }
          | NOUN
            | NOUN export_term workingTimeTerm
              | VERB "工作" .compound =>
                  model work : ObjectId := ⟨"cn.constitution.art43.work"⟩ =>
                    { explanation := "限定制度中的时间为工作时间，不是休假时段。" }
              | NOUN "时间" =>
                  model workingTime : ObjectId := ⟨"cn.constitution.art43.workingTime"⟩ =>
                    { explanation := "应规定工作时间，不由本条填入数值。" }
            | CCONJ "和", { explanation := "并列工作时间、休假制度。" }
            | NOUN .conj export_term leaveSystemTerm
              | VERB "休假" .compound =>
                  model leave : ObjectId := ⟨"cn.constitution.art43.leave"⟩ =>
                    { explanation := "独立制度事项，不等于所有休息方式。" }
              | NOUN "制度" =>
                  model leaveSystem : ObjectId := ⟨"cn.constitution.art43.leaveSystem"⟩ =>
                    { explanation := "应规定休假制度，不由本条判断具体假种和天数。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RestAndLeave

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.Tests.Semantics.RestAssistanceEvidence
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.RestAssistanceEvidence
open RestAndLeave
private def national := CnLawNational.N.Constitution.S001.i_102.rules ++ CnLawNational.N.Constitution.S001.i_103.rules
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article43).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article43 (fun site index =>
  if site.source.provision.paragraph == "2" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun develop =>
      geo.text develop == "发展劳动者休息和休养的设施" &&
      geo.positions.any (fun regulate =>
        geo.text regulate == "规定职工的工作时间和休假制度" && regulate.parent == develop.parent)
  else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article43 (fun site index =>
  if site.source.provision.paragraph == "1" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.scopedMarker "休息的" "的" ["权利"] false
  else true)).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article43 (fun site index =>
  if site.source.provision.paragraph == "2" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.scopedMarker "发展劳动者休息和休养的设施，规定职工的工作时间和休假制度" "，"
      ["发展劳动者休息和休养的设施", "规定职工的工作时间和休假制度"] true &&
    geo.scopedMarker "劳动者休息和休养的" "的" ["设施"] false &&
    geo.scopedMarker "休息和休养" "和" ["休息", "休养"] true &&
    geo.scopedMarker "职工的" "的" ["工作时间和休假制度"] false &&
    geo.scopedMarker "工作时间和休假制度" "和" ["工作时间", "休假制度"] true
  else true)).isSome

#guard HistoricalCorpus.supportedEditions.all fun e => restNational e == some (national.map (·.kind))
#print axioms article43

CNLAW-END-TESTS -/
