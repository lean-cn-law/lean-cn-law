import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph01
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph1sentence1_1982 source "1[1]"
    | PROPN "中国" .nsubj
    | AUX "是" .cop
    | NOUN
      | S .adjunction .acl
        | NOUN "世界上" .obl
        | NOUN "历史" .nsubj
        | ADV "最" .advmod
        | ADJ "悠久"
        | PART "的" .case
      | NOUN "国家" export_term stateTerm => model stateType : ObjectRef := (.organizationType ⟨"state"⟩)
      | PART "之一"
    | PUNCT "。"

  | S paragraph1sentence2_1982 source "1[2]"
    | NOUN "中国各族人民" .nsubj => model ethnicPeoples : ObjectId := ⟨"cn.preamble.chineseEthnicPeoples"⟩
    | VERB
      | VERB
        | ADV "共同" .advmod
        | VERB "创造" => model createCulture : ObjectId := ⟨"cn.preamble.createChineseCulture"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "光辉灿烂的文化" .obj => model culture : ObjectId := ⟨"cn.preamble.chineseCulture"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "具有" => model possessTradition : ObjectId := ⟨"cn.preamble.possessRevolutionaryTradition"⟩
        | NOUN "光荣的革命传统" .obj => model tradition : ObjectId := ⟨"cn.preamble.revolutionaryTradition"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph01
