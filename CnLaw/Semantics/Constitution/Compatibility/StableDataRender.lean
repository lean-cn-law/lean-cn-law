import CnLaw.Kernel.Source.LawSource

namespace CnLaw.Semantics.Constitution.Compatibility.StableDataRender

private def renderLaw (value : CnLaw.LawSource.LawIdentity) : String :=
  match value with
  | .registered id => "(CnLaw.LawSource.LawIdentity.registered " ++ reprStr id ++ ")"
  | .pending key title => "(CnLaw.LawSource.LawIdentity.pending " ++
      reprStr key ++ " " ++ reprStr title ++ ")"

private def renderArticle (value : CnLaw.ArticleId) : String :=
  match value.extension with
  | .plain => "(CnLaw.ArticleId.ordinary " ++ toString value.base ++ ")"
  | .inserted suffix _ => "(CnLaw.ArticleId.inserted " ++ toString value.base ++
      " " ++ toString suffix ++ ")"
  | .dotted digits _ => "(CnLaw.ArticleId.dotted " ++ toString value.base ++
      " " ++ reprStr digits ++ ")"

def renderSource (value : CnLaw.LawSource.SourceText) : String :=
  "{ provision := { law := " ++ renderLaw value.provision.law ++
    ", edition := " ++ reprStr value.provision.edition ++
    ", article := " ++ renderArticle value.provision.article ++
    ", paragraph := " ++ reprStr value.provision.paragraph ++
    " }, quotation := " ++ reprStr value.quotation ++ " }"


end CnLaw.Semantics.Constitution.Compatibility.StableDataRender
