import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CourtEstablishmentTenure
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article129
  retained_from .enacted1982
  source 124 retained_from .enacted1982 through .amended2004
  source 129 retained_from .amended2018
  where
  | S courtEstablishment source "1"
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as country
    | VERB
      | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establish"⟩
      | NOUN .obj as institutions
        | PROPN "最高人民法院" export_term supremeTerm => model supreme : ObjectId := ⟨"cn-spc"⟩
        | PUNCT "、"
        | NOUN .conj export_term localTerm model localOrgan : ObjectRef :=
            (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_court"⟩)
          | ADJ "地方各级" .amod => use_term powerOrgans.localLevelsTerm as localLevels
          | NOUN "人民法院" => model institution := stateOrganAccountability.court
        | CCONJ "和"
        | NOUN .conj as specialClass
          | NOUN "军事法院" .nmod export_term militaryTerm =>
              model military : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.military_court"⟩)
          | PART "等" => model openExtent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
            { explanation := "军事机关是专门机关的明示例，不将其误作穷尽名单。" }
          | NOUN "专门人民法院" export_term specialTerm => model special : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.special_people_court"⟩)
    | PUNCT "。"
  | S courtTenure source "2"
    | S as tenureFrames
      | S
        | NOUN .nsubj
          | NOUN .nmod
            , { syntaxRef := some `tenureOffice }
            | PROPN "最高人民法院" .nmod => use_term courtEstablishment.supremeTerm as institution
            | NOUN "院长" => model office := powers.courtPresidentOffice
          | DET "每届" .det => model everyOfficeTerm := termLength.eachTerm
          | NOUN "任期" => use_term termLength.tenureTerm as officeTerm
        | VERB as duration
          | ADP .adjunction .obl
            | ADP "同"
            | NOUN .obl
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress
              | DET "每届" .det => model everyCongressTerm := termLength.eachTerm
              | NOUN "任期" => use_term termLength.tenureTerm as congressTerm
          | ADJ "相同" => model equality : NumericComparison true true := .eq
      | PUNCT "，"
      | S .conj
        , { controlledSubjectFrom := some `tenureOffice }
        | VERB as consecutiveLimit
          | VERB .adjunction .advcl
            | ADV "连续" .advmod => model consecutive := CnLaw.Semantics.Constitution.StateCouncilTerm.limit.consecutive
            | VERB "任职" => model holding := CnLaw.Semantics.Constitution.StateCouncilTerm.limit.holding
          | AUX "不得" .aux => model prohibition : NKind := .prohibition
          | VERB "超过" => model exceed : NumericComparison true true := .gt
          | NOUN .obj
            | NUM "两" .nummod => model maximum : Nat := 2
            | NOUN "届" => model termCount : CnLaw.Quantitative.Unit := .count
      , { description := "前一分句比较职务每届任期，后一分句沿用同一首长而非各级法院或检察院首长；两项条件分别核验。" }
    | PUNCT "。"
  | S courtReserved source "3"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "人民法院" => model organization := stateOrganAccountability.court
        | PART "的" .case
      | NOUN "组织" => model arrangement : ObjectId := ⟨"cn.constitution.organization"⟩
    | VERB
      | ADP .adjunction .obl
        | ADP "由"
        | NOUN "法律" .obl => use_term constitutionalSupremacy.nationalLawTerm as statute
      | VERB "规定" => model reservation : NormativeBasis := .sourceRequired
      , { description := "组织法保留，不据此授予未有法律依据的个案职权。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CourtEstablishmentTenure

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Temporal.Edition.Prepared.Application
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«124-SupervisoryOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«129-CourtEstablishmentTenure»

namespace CheckArticle129
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CourtEstablishmentTenure
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article129] article129 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 129 else 124))

#guard sourceChecks

-- The physical article 129 changed meaning upon the 2018 renumbering.
-- Its earlier archived wording cannot be reused for the present court article.
#guard Id.run do
  let .ok db := registryFor [article129] | return false
  unless supportedEditions.all (fun e =>
    Corpus.coversDocument archive [article129] e (.ordinary (if e == .amended2018 then 129 else 124))) do
    return false
  let some groups := archive.rows (.ordinary 129) | return false
  let some old := ((groups.filter (fun group => group.1.contains .enacted1982)).flatMap (·.2)).head? | return false
  let key := article129.key `courtEstablishment
  let .ok selected := db.atEdition key .amended2018 | return false
  unless old.quotation != selected.record.site.source.quotation do return false
  let forged := {db with record := fun id e => do
    let record ← db.record id e
    if id != key || e != Edition.amended2018 then return record
    let source := {record.site.source with quotation := old.quotation}
    return {record with site := {record.site with source := source}}}
  return !(forged.atEdition key .amended2018).isOk

#guard Tests.TenureEvidence.establishmentBindings [article1,article2,article3,article129]
  article129 `courtEstablishment ⟨"cn-spc"⟩ ⟨"prc.local_people_court"⟩
  ⟨"prc.military_court"⟩ ⟨"prc.special_people_court"⟩ == some true
#guard Tests.TenureEvidence.supremeTenureControl [article1,article2,article3,CongressStatus.article57,
  CongressTerm.article60,StateInstitution.article62,StateCouncilTerm.article87,LocalPersonnel.article101,
  SupervisoryIdentity.article123,SupervisoryOrganization.article124,article129] article129 `courtEstablishment `courtTenure
  ⟨"cn.office.courtPresident"⟩ ⟨"cn-spc"⟩ ⟨"cn.office.procuratorGeneral"⟩
  (LocalPersonnel.article101.key `localOfficers) `localOfficers.courtPresidentOffice `localOfficers.court
  (SupervisoryOrganization.article124.key `nationalLimit) 124 129 == some true
end CheckArticle129
CNLAW-END-TESTS -/
