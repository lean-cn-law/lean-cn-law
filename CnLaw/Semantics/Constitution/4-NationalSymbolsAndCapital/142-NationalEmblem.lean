import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

namespace CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw CnLaw.Syntax CnLaw.Objects

/-! The emblem's overt topic and its two explicitly located components. -/
formalized_article article142
  retained_from .enacted1982
  source 137 retained_from .enacted1982 through .amended2004
  source 142 retained_from .amended2018
  where
  | S nationalEmblem source "1"
    | NOUN .dislocated as emblemTopic
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国徽" export_term emblemTerm =>
          model emblem : ObjectId := ⟨"cn.national-symbol.emblem"⟩
    | PUNCT "，"
    | S as center
      | NOUN "中间" .nsubj => model centralPart : ObjectId := ⟨"cn.national-symbol.emblem.center"⟩
      | AUX "是" .cop
      | NOUN
        | NOUN .adjunction .nmod as illuminated
          | S
            | NOUN "五星" .nsubj => model stars : ObjectId := ⟨"cn.national-symbol.emblem.five-stars"⟩
            | VERB "照耀" => model illuminate : ObjectId := ⟨"cn.action.illuminate"⟩
          | ADP "下" .case
          | PART "的" .case
        | PROPN "天安门" => model gate : ObjectId := ⟨"cn.landmark.tiananmen"⟩
    | PUNCT "，"
    | S .conj as perimeter
      | NOUN "周围" .nsubj => model outerPart : ObjectId := ⟨"cn.national-symbol.emblem.perimeter"⟩
      | AUX "是" .cop
      | NOUN as peripheralItems
        | NOUN "谷穗" => model grain : ObjectId := ⟨"cn.national-symbol.emblem.grain-ears"⟩
        | CCONJ "和"
        | NOUN "齿轮" .conj => model gear : ObjectId := ⟨"cn.national-symbol.emblem.cogwheel"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
