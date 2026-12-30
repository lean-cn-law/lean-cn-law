import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CourtAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article133
  retained_from .enacted1982
  source 128 retained_from .enacted1982 through .amended2004
  source 133 retained_from .amended2018
  where
  | S courtNationalAccountability source "1"
    | PROPN "最高人民法院" .nsubj => use_term courtEstablishment.supremeTerm as supreme
    | VERB as accountability model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as committee
      | VERB "负责" => model answer := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility
    | PUNCT "。"
  | S courtLocalAccountability source "1"
    | NOUN .nsubj as accountableInstitution
      | NOUN "地方各级人民法院" => use_term courtEstablishment.localTerm as localOrgan
    | VERB as accountability model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | NOUN
            | S .adjunction .acl
              | VERB "产生" => model formation : ObjectId := ⟨"cn.constitution.art3.formedByCongress"⟩
              | PRON "它" .obj => model created : ReferentConstraint := (.sameFromSource `accountableInstitution) =>
                  { relationSlot := .participant ⟨"role.created"⟩ }
            | PART "的" .case
            | NOUN "国家权力机关" => model creator : ObjectRef :=
                (.category ⟨"cn.classification.state-organ"⟩ ⟨"cn.constitution.statePowerOrgan"⟩) =>
                  { relationSlot := .participant ⟨"role.creator"⟩ }
      | VERB "负责" => model answer := courtNationalAccountability.answer
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CourtAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«133-CourtAccountability»

namespace CheckArticle133
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CourtAccountability
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article133] article133 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 133 else 128))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article133]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article133.key `courtLocalAccountability) e).toOption
    let h0 ← (query s0 `courtLocalAccountability.formation).toOption
    guard (h0.cursor.identity == some ⟨"cn.constitution.art3.formedByCongress"⟩)
    guard ((query s0 `courtLocalAccountability.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle133
CNLAW-END-TESTS -/
