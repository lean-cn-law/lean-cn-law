import CnLaw.Kernel.Source.LawSource

namespace CnLaw.LawSource

/-- 按一基款、项号查找已登记的印刷项。返回该版真实引文；缺项或同位多条时返回空。 -/
def PrintedSentenceIndex.findItem? (index : PrintedSentenceIndex) (edition : Edition.Reference)
    (article : ArticleId) (paragraph item : Nat) : Option SourceText := do
  if edition.instrument != index.instrument || edition.key.isEmpty || paragraph == 0 || item == 0 then
    none
  else
    let address := s!"{paragraph}.{item}"
    let [(_, sentences)] := index.rows.filter (·.1 == article) | none
    let candidates := sentences.flatMap fun (text, places) =>
      places.flatMap fun (editions, position) =>
        if position == address then
          editions.filterMap fun key => if key == edition.key then some text else none
        else []
    let [quotation] := candidates | none
    if quotation.isEmpty then none else some (SourceText.inEdition edition article address quotation)

end CnLaw.LawSource
