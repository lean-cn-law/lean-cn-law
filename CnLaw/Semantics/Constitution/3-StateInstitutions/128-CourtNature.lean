import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CourtNature
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article128
  retained_from .enacted1982
  source 123 retained_from .enacted1982 through .amended2004
  source 128 retained_from .amended2018
  where
  | S courtNature source "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "人民法院" export_term courtTerm => model institution := stateOrganAccountability.court
    | VERB
      | AUX "是" => model definition : NKind := .definition
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "国家" => model state := courtNature.country
          | PART "的" .case
        | NOUN "审判机关" => model stateFunction := stateOrganAccountability.court
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CourtNature

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«128-CourtNature»

namespace CheckArticle128
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CourtNature
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article128] article128 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 128 else 123))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article128]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article128.key `courtNature) e).toOption
    let h0 ← (query s0 `courtNature.institution).toOption
    let binding0 ← h0.cursor.binding
    guard (binding0.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩))
    guard ((query s0 `courtNature.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle128
CNLAW-END-TESTS -/
