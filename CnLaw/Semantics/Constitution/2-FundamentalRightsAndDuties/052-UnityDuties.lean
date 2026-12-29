import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 公民维护国家统一和全国各民族团结的义务

同一义务主体、同一维护行为，下接两种不同类型的对象。分别核对履行证据，
不从维护其中一项推出另一项成立，也不从义务本身推断国家或民族关系的现状。
-/

namespace CnLaw.Semantics.Constitution.UnityDuties
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article52
  retained_from .enacted1982
  where
  | S maintainUnity source 52 "1"  -- AI 层级原文：句子｜中华人民共和国公民有维护国家统一和全国各民族团结的义务。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定义务主体的国籍。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "两项维护义务共用公民主体。" }
    | VERB  -- AI 层级原文：动词短语｜有维护国家统一和全国各民族团结的义务
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "将义务归于公民。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜维护国家统一和全国各民族团结的义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜维护国家统一和全国各民族团结的
          | VERB  -- AI 层级原文：动词短语｜维护国家统一和全国各民族团结
            | VERB "维护" =>
                model maintain : ObjectId := ⟨"cn.constitution.art52.maintain"⟩ =>
                  { explanation := "同时支配国家统一和全国各民族团结。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国家统一和全国各民族团结
              | NOUN export_term nationalUnityTerm as nationalUnity  -- AI 层级原文：名词短语｜国家统一
                | NOUN "国家" .nmod =>
                    model state := stateNature.subject =>
                      { explanation := "统一所指的国家，沿用第一条的国家主体。" }
                | NOUN "统一" =>
                    model unity : ObjectId := ⟨"cn.constitution.art52.unity"⟩ =>
                      { explanation := "指国家统一，不等同于法制统一或统一领导。" }
              | CCONJ "和", { explanation := "两个并列对象各有履行要求。", value := .term maintainUnity.maintain }
              | NOUN .conj  -- AI 层级原文：名词短语｜全国各民族团结
                | NOUN .nmod  -- AI 层级原文：名词短语｜全国各民族
                  | NOUN "全国" .nmod =>
                      model nationwide := maintainUnity.country =>
                        { explanation := "各民族的地域范围为全国。" }
                  | NOUN  -- AI 层级原文：名词短语｜各民族
                    | DET "各" .det =>
                        model everyCommunity := ethnicEquality.quantifier =>
                          { explanation := "沿用第四条各民族的全称范围，不限少数民族。" }
                    | NOUN "民族" =>
                        use_term ethnicEquality.communityTerm as community =>
                          { explanation := "第四条各民族的同一群体概念。" }
                | NOUN "团结" =>
                    model solidarity := ethnicConductBans.unityHead =>
                      { explanation := "沿用第四条民族团结的关系，不把禁止破坏当作本条义务的全部内容。" }
          | PART "的", { explanation := "维护及其全部并列对象限定义务内容。", value := .term maintainUnity.maintain }
        | NOUN "义务" => model obligation : NKind := .duty => { explanation := "规定公民的义务，不在本条增设处罚。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.UnityDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.AscribedConductEvidence
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.AscribedConductEvidence
open UnityDuties
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article52).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def national52 := CnLawNational.N.Constitution.S001.i_119.rules
#guard national52.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard History.supportedEditions.all fun e => unityNational e == some (national52.map (·.kind))
CNLAW-END-TESTS -/
