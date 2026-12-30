import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorateNature
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article134
  retained_from .enacted1982
  source 129 retained_from .enacted1982 through .amended2004
  source 134 retained_from .amended2018
  where
  | S procuratorateNature source "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "人民检察院" export_term procuratorateTerm => model institution := stateOrganAccountability.procuratorate
    | VERB
      | AUX "是" => model definition : NKind := .definition
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "国家" => model state := procuratorateNature.country
          | PART "的" .case
        | NOUN "法律监督机关" => model stateFunction := stateOrganAccountability.procuratorate
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorateNature

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«134-ProcuratorateNature»

namespace CheckArticle134
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorateNature
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article134] article134 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 134 else 129))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article134]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article134.key `procuratorateNature) e).toOption
    let h0 ← (query s0 `procuratorateNature.institution).toOption
    let binding0 ← h0.cursor.binding
    guard (binding0.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩))
    guard ((query s0 `procuratorateNature.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle134
CNLAW-END-TESTS -/
