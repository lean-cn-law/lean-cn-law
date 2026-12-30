import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

namespace CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw CnLaw.Syntax CnLaw.Objects

/-! The legal designations only; the separate national-symbol statutes govern use. -/
formalized_article article141
  retained_from .enacted1982
  source 136 retained_from .enacted1982 through .amended2004
  source 141 retained_from .amended2018
  where
  | S nationalFlag source "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国旗" export_term flagTerm =>
          model flag : ObjectId := ⟨"cn.national-symbol.flag"⟩
    | AUX "是" .cop
    | PROPN "五星红旗" export_term flagDesignationTerm =>
        model designation : ObjectId := ⟨"cn.symbol.five-star-red-flag"⟩
    | PUNCT "。"

  | S nationalAnthem source "2" retained_from .amended2004
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国歌" export_term anthemTerm =>
          model anthem : ObjectId := ⟨"cn.national-symbol.anthem"⟩
    | AUX "是" .cop
    | PROPN
      | PUNCT "《"
      | PROPN "义勇军进行曲" export_term anthemDesignationTerm =>
          model designation : ObjectId := ⟨"cn.symbol.march-of-the-volunteers"⟩
      | PUNCT "》"
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
