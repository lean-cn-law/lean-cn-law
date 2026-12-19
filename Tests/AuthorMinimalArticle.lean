import CnLaw.Syntax.Article
import CnLaw.Syntax.EditionRegistry
import CnLaw.Kernel.Objects

/-! AI: A synthetic source and a complete author tree, not a statement of law. -/
namespace CnLaw.AuthorMinimalArticle
open CnLaw.Syntax CnLaw.Objects

edition_family for registered "fixture-author-minimal" titled "最小作者示例" where
  enacted ("2020-01-01", 20200101)

formalized_article exampleArticle retained_from .enacted2020 where
  -- AI 层级原文：句子｜机关登记事项。
  | S registration source 1 "1"
    | NOUN "机关"
    | VERB "登记"
    | NOUN "事项" =>
        model_word root_field subject : ObjectId := ⟨"example.item"⟩ =>
          { explanation := "登记所指事项，不断言该行为已经发生。", value := .term subject }
    | PUNCT "。"

#guard registration.model.quotation == "机关登记事项。"
#guard exampleArticle.reviewProjection.sentences.length == 1

end CnLaw.AuthorMinimalArticle
