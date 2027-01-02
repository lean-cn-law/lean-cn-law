import CnLaw.Kernel.Syntax.Tree.Static

namespace StaticSourceAuthorityChecks
open CnLaw CnLaw.Syntax.Static CnLaw.TemporalValidity

/-- A thousand independent number cuts and a thousand interleaved address
cuts over 2001 ordinals. The index receives only interval metadata, no
source tree or per-edition quotation. -/
private def numberRuns : List (Interval × ArticleId) :=
  (List.range 1001).map fun i => (⟨2*i,min 2000 (2*i+1)⟩,.ordinary (i+1))

private def paragraphRuns : List (Interval × LawSource.ArticlePosition) :=
  (List.range 1001).map fun i =>
    (⟨2*i-1,2*i⟩,.paragraph (toString (i+1)))

private def scaledArticle : Article Nat Unit Unit :=
  { instrument := "fixture"
    name := `scale
    domain := Edition.EditionOrdinals.from (List.range 2001)
    scope := ⟨0,2000⟩
    sentences :=
      [{ owner := `sentence
         numbers := numberRuns
         addresses := paragraphRuns
         scope := ⟨0,2000⟩
         inserted := false
         rows := [] }] }

private def checkScale : Bool := Id.run do
  let .ok owners := addressOwners [scaledArticle] | return false
  let expected := scaledArticle.key `sentence
  for i in [0,1,2,999,1000,1999,2000] do
    let provision : LawSource.Provision :=
      ⟨.registered "fixture","edition",.ordinary (i/2+1),toString ((i+1)/2+1)⟩
    unless owners i provision == [expected] && (owners i {provision with paragraph := "99999"}).isEmpty do
      return false
  let [sentence] := scaledArticle.sentences | return false
  let duplicateNumber := { sentence with numbers := (⟨0,0⟩,.ordinary 1) :: sentence.numbers }
  let .error .conflict := addressOwners [{scaledArticle with sentences := [duplicateNumber]}] | return false
  let duplicateAddress := { sentence with addresses := (⟨0,0⟩,.paragraph "1") :: sentence.addresses }
  let .error .conflict := addressOwners [{scaledArticle with sentences := [duplicateAddress]}] | return false
  return true

#guard checkScale

end StaticSourceAuthorityChecks
