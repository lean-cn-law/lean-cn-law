import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorialIndependence
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article136
  retained_from .enacted1982
  source 131 retained_from .enacted1982 through .amended2004
  source 136 retained_from .amended2018
  where
  | S procuratorateIndependence source "1"
    | NOUN .nsubj model protectedTheme : ArgumentStructure.ThetaRole := .theme
      | NOUN "人民检察院" => model institution := stateOrganAccountability.procuratorate
    | VERB as independentFrames
      | VERB model exercisePower : NKind := .power
        | ADP .adjunction .advmod
          | ADP "依照" => model legalBasis : NormativeBasis := .sourceRequired
          | NOUN .obl
            | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as statute
            | NOUN "规定" .compound => model prescriptionKind : ObjectId := ⟨"cn.qualifier.statutoryRule"⟩
        | ADV "独立" .advmod => model independent : ObjectId := ⟨"cn.constitution.independentExercise"⟩
        | VERB "行使" => model exercise : ObjectId := ⟨"cn.action.exercise"⟩
        | NOUN .obj export_term authorityTerm model power : ObjectId := ⟨"cn.constitution.procuratorialPower"⟩
          | NOUN "检察" .compound export_term workTerm => model work : ObjectId := ⟨"cn.constitution.procuratorialWork"⟩
          | NOUN "权" => model authority : NKind := .power
      | PUNCT "，"
      | VERB .conj
        | AUX "不" .aux => model prohibition : NKind := .prohibition
        | VERB "受" => model affected : ObjectId := ⟨"cn.action.receive"⟩
        | NOUN .obj
          | NOUN .adjunction .nmod model interferingAgent : ArgumentStructure.ThetaRole := .agent
            | NOUN
              | NOUN "行政机关" => model administration := stateOrganAccountability.administration
              | PUNCT "、"
              | NOUN "社会团体" .conj => model socialGroup : ObjectRef := (.category ⟨"cn.classification.organization"⟩ ⟨"prc.constitution.social_group"⟩)
              | CCONJ "和"
              | NOUN "个人" .conj => model individual : ObjectRef := (.category ⟨"classification.identity"⟩ ⟨"cn.constitution.individual"⟩)
            | PART "的" .case
          | NOUN "干涉" => model interference : ObjectId := ⟨"cn.action.interfere"⟩
      , { description := "独立行权以法律为依据；禁止外部干涉是另一项规范，不排除依法监督，也不把欠缺依法行权证据当作干涉合法。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorialIndependence

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«136-ProcuratorialIndependence»

namespace CheckArticle136
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorialIndependence
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article136] article136 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 136 else 131))

#guard sourceChecks

#guard Tests.InstitutionEvidence.independenceBindings [article1,article2,article3,article136]
  article136 `procuratorateIndependence ⟨"cn.constitution.procuratorialWork"⟩ == some true
#guard Tests.InstitutionEvidence.lawfulPassiveControl [article1,article2,article3,RuleOfLaw.article5,article136]
  article136 `procuratorateIndependence ⟨"cn.constitution.procuratorialPower"⟩ == some true
end CheckArticle136
CNLAW-END-TESTS -/
