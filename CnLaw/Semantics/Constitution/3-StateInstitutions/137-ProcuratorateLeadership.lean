import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorateLeadership
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article137
  retained_from .enacted1982
  source 132 retained_from .enacted1982 through .amended2004
  source 137 retained_from .amended2018
  where
  | S procuratorateHighest source "1"
    | PROPN "最高人民检察院" .nsubj => use_term procuratorateEstablishment.supremeTerm as supreme
    | AUX "是" .cop => model definition : NKind := .definition
    | NOUN
      | ADJ "最高" .amod => model highest := CnLaw.Semantics.Constitution.CongressStatus.highest.rank
      | NOUN "检察机关" => model institution := stateOrganAccountability.procuratorate
    | PUNCT "。"
  | S procuratorateWorkRelation source "2"
    | S as relations
      | S
        | PROPN "最高人民检察院" .nsubj => use_term procuratorateEstablishment.supremeTerm as national
        | VERB
          | VERB "领导" => model nationalAction : ObjectId := ⟨"cn.action.lead"⟩
          | NOUN .obj as nationalObjects
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "地方各级人民检察院" => use_term procuratorateEstablishment.localTerm as localOrgan
                | CCONJ "和"
                | NOUN "专门人民检察院" .conj => use_term procuratorateEstablishment.specialTerm as special
              | PART "的" .case
            | NOUN "工作" => model nationalWork : ObjectId := ⟨"cn.constitution.procuratorialWork"⟩
      | PUNCT "，"
      | S .conj
        | NOUN .nsubj
          | ADJ "上级" .amod => model upper : ObjectId := ⟨"cn.relation.superiorLevel"⟩ => { relationSlot := .participant ⟨"role.superior"⟩ }
          | NOUN "人民检察院" => model upperInstitution := stateOrganAccountability.procuratorate
        | VERB
          | VERB "领导" => model hierarchicalAction := procuratorateWorkRelation.nationalAction
          | NOUN .obj
            | NOUN .adjunction .nmod
              | NOUN
                | ADJ "下级" .amod => model lower := procuratorateWorkRelation.upper => { relationSlot := .participant ⟨"role.subordinate"⟩ }
                | NOUN "人民检察院" => model lowerInstitution := stateOrganAccountability.procuratorate
              | PART "的" .case
            | NOUN "工作" => model hierarchicalWork := procuratorateWorkRelation.nationalWork
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorateLeadership

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«137-ProcuratorateLeadership»

namespace CheckArticle137
open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorateLeadership
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article137] article137 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 137 else 132))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article137]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article137.key `procuratorateWorkRelation) e).toOption
    let h0 ← (query s0 `procuratorateWorkRelation.nationalAction).toOption
    guard (h0.cursor.identity == some ⟨"cn.action.lead"⟩)
    guard ((query s0 `procuratorateWorkRelation.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article137.key `procuratorateWorkRelation) e).toOption
    let h1 ← (query s1 `procuratorateWorkRelation.nationalWork).toOption
    guard (h1.cursor.identity == some ⟨"cn.constitution.procuratorialWork"⟩)
    guard ((query s1 `procuratorateWorkRelation.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
end CheckArticle137
CNLAW-END-TESTS -/
