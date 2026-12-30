import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article109
  retained_from .enacted1982
  source 109
  where
  | S localAuditEstablishment source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "县级" => use_term localStanding.countyRankTerm as countyRank => { explanation := "实际层级须核证。" }
        | ADP "以上" .nmod => model threshold : ObjectId := ⟨"relation.rank.atLeast"⟩ => { explanation := "包括县级。" }
        | PART "的" .case
      | NOUN "地方各级人民政府" => use_term localOrganization.localGovernmentTerm as government => { explanation := "设立主体是符合层级要求的地方政府。" }
    | VERB model establishmentKind : NKind := .duty
      | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩ => { explanation := "设立义务，不证明已设立。" }
      | NOUN "审计机关" .obj export_term auditTerm => model audit : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_audit_organ"⟩) => { explanation := "地方审计机关类别。" }
    | PUNCT "。"
  | S auditIndependence source "1"
    | NOUN .nsubj
      | NOUN "地方各级" .nmod
      | NOUN "审计机关" => use_term localAuditEstablishment.auditTerm as audit => { explanation := "本地方审计机关。" }
    | VERB model exerciseKind : NKind := .power
      | ADP "依照法律规定" .obl => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "依法行权，法律内容另须核实。" }
      | ADV "独立" .advmod => model independent : ObjectId := ⟨"cn.constitution.art109.independence"⟩ => { explanation := "行权独立。" }
      | VERB "行使" => model exercise : ObjectId := ⟨"cn.constitution.art109.exerciseAuditPower"⟩ => { explanation := "行使审计监督权。" }
      | NOUN "审计监督权" .obj => model auditPower : ObjectId := ⟨"cn.constitution.art109.auditPower"⟩ => { explanation := "审计监督权。" }
    | PUNCT "，"
    | VERB .conj model reportingKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model accountabilityTarget : ArgumentStructure.ThetaRole := .goal
        | NOUN .obl
          | NOUN
            | NOUN "本级" .nmod => model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ => { explanation := "本级政府。" }
            | NOUN "人民政府" => use_term localOrganization.localGovernmentTerm as government => { explanation := "第一责任对象。" }
          | CCONJ "和"
          | NOUN .conj
            | NOUN "上一级" .nmod => model upper : ObjectId := ⟨"cn.relation.immediatelySuperiorLevel"⟩ => { explanation := "上一级审计机关。" }
            | NOUN "审计机关" => use_term localAuditEstablishment.auditTerm as superior => { explanation := "第二责任对象。" }
      | VERB "负责" => model accountability : ObjectId := ⟨"cn.constitution.art3.accountableToCongress"⟩ => { explanation := "对两方负责，与独立行权并存。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«109-LocalAudit»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article109] article109).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
CNLAW-END-TESTS -/
