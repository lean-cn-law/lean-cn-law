import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CourtSupervision
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article132
  retained_from .enacted1982
  source 127 retained_from .enacted1982 through .amended2004
  source 132 retained_from .amended2018
  where
  | S courtHighest source "1"
    | PROPN "最高人民法院" .nsubj => use_term courtEstablishment.supremeTerm as supreme
    | AUX "是" .cop => model definition : NKind := .definition
    | NOUN
      | ADJ "最高" .amod => model highest := CnLaw.Semantics.Constitution.CongressStatus.highest.rank
      | NOUN "审判机关" => model institution := stateOrganAccountability.court
    | PUNCT "。"
  | S courtWorkRelation source "2"
    | S as relations
      | S
        | PROPN "最高人民法院" .nsubj => use_term courtEstablishment.supremeTerm as national
        | VERB
          | VERB "监督" => model nationalAction : ObjectId := ⟨"cn.action.supervise"⟩
          | NOUN .obj as nationalObjects
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "地方各级人民法院" => use_term courtEstablishment.localTerm as localOrgan
                | CCONJ "和"
                | NOUN "专门人民法院" .conj => use_term courtEstablishment.specialTerm as special
              | PART "的" .case
            | NOUN "审判工作" => model nationalWork : ObjectId := ⟨"cn.constitution.trialWork"⟩
      | PUNCT "，"
      | S .conj
        | NOUN .nsubj
          | ADJ "上级" .amod => model upper : ObjectId := ⟨"cn.relation.superiorLevel"⟩ => { relationSlot := .participant ⟨"role.superior"⟩ }
          | NOUN "人民法院" => model upperInstitution := stateOrganAccountability.court
        | VERB
          | VERB "监督" => model hierarchicalAction := courtWorkRelation.nationalAction
          | NOUN .obj
            | NOUN .adjunction .nmod
              | NOUN
                | ADJ "下级" .amod => model lower := courtWorkRelation.upper => { relationSlot := .participant ⟨"role.subordinate"⟩ }
                | NOUN "人民法院" => model lowerInstitution := stateOrganAccountability.court
              | PART "的" .case
            | NOUN "审判工作" => model hierarchicalWork := courtWorkRelation.nationalWork
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CourtSupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«132-CourtSupervision»

namespace CheckArticle132
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CourtSupervision
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article132] article132 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 132 else 127))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article132]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article132.key `courtWorkRelation) e).toOption
    let h0 ← (query s0 `courtWorkRelation.nationalAction).toOption
    guard (h0.cursor.identity == some ⟨"cn.action.supervise"⟩)
    guard ((query s0 `courtWorkRelation.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article132.key `courtWorkRelation) e).toOption
    let h1 ← (query s1 `courtWorkRelation.nationalWork).toOption
    guard (h1.cursor.identity == some ⟨"cn.constitution.trialWork"⟩)
    guard ((query s1 `courtWorkRelation.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle132
CNLAW-END-TESTS -/
