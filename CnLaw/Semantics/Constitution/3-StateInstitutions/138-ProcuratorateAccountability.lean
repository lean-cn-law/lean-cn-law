import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorateAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article138
  retained_from .enacted1982
  source 133 retained_from .enacted1982 through .amended2004
  source 138 retained_from .amended2018
  where
  | S procuratorateNationalAccountability source "1"
    | PROPN "最高人民检察院" .nsubj => use_term procuratorateEstablishment.supremeTerm as supreme
    | VERB as accountability model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as committee
      | VERB "负责" => model answer := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility
    | PUNCT "。"
  | S procuratorateLocalAccountability source "1"
    | NOUN .nsubj as accountableInstitution
      , { relationSlot := .participant ⟨"role.subordinate"⟩ }
      | NOUN "地方各级人民检察院" => use_term procuratorateEstablishment.localTerm as localOrgan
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
          | CCONJ "和"
          | NOUN .conj
            | ADJ "上级" .amod => model upper : ObjectId := ⟨"cn.relation.superiorLevel"⟩ => { relationSlot := .participant ⟨"role.superior"⟩ }
            | NOUN "人民检察院" => model upperInstitution := stateOrganAccountability.procuratorate
      | VERB "负责" => model answer := procuratorateNationalAccountability.answer
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorateAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«138-ProcuratorateAccountability»

namespace CheckArticle138
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorateAccountability
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article138] article138 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 138 else 133))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article138]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article138.key `procuratorateLocalAccountability) e).toOption
    let h0 ← (query s0 `procuratorateLocalAccountability.formation).toOption
    guard (h0.cursor.identity == some ⟨"cn.constitution.art3.formedByCongress"⟩)
    guard ((query s0 `procuratorateLocalAccountability.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article138.key `procuratorateLocalAccountability) e).toOption
    let h1 ← (query s1 `procuratorateLocalAccountability.upper).toOption
    guard (h1.cursor.identity == some ⟨"cn.qualifier.upperLevel"⟩)
    guard ((query s1 `procuratorateLocalAccountability.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle138
CNLAW-END-TESTS -/
