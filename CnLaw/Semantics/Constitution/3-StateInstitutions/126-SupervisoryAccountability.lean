import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryAccountability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article126
  retained_from .amended2018
  where
  | S nationalAccountability source 126 "1"
    | PROPN "国家监察委员会" .nsubj => use_term establishment.nationalSupervisionTerm as national
    | VERB model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as standing
      | VERB "负责" => model responsibility := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility
    | PUNCT "。"
  | S localAccountability source 126 "1"
    | NOUN .nsubj as localAccountableCommission
      , { description := "它的实际先行词。", relationSlot := .participant ⟨"role.subordinate"⟩ }
      | NOUN "地方各级监察委员会" => use_term establishment.localSupervisionTerm as localCommission
    | VERB model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "对" => model recipient : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | NOUN
            | S .adjunction .acl
              | VERB "产生" => model create := stateOrganAccountability.formation
              | PRON "它" .obj =>
                  model antecedent : ReferentConstraint := (.sameFromSource `localAccountableCommission) =>
                    { explanation := "指本句承担负责义务的地方各级监察委员会。"
                      relationSlot := .participant ⟨"role.created"⟩ }
            | PART "的" .case
            | NOUN "国家权力机关" => model authority : ObjectRef :=
                (.category ⟨"cn.classification.state-organ"⟩ ⟨"cn.constitution.statePowerOrgan"⟩) =>
                  { relationSlot := .participant ⟨"role.creator"⟩ }
          | CCONJ "和"
          | NOUN .conj
            | NOUN "上一级" .nmod => model upper : ObjectId := ⟨"cn.relation.immediateSuperiorLevel"⟩ =>
              { relationSlot := .participant ⟨"role.superior"⟩ }
            | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as superior
      | VERB "负责" => model responsibility := nationalAccountability.responsibility
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«126-SupervisoryAccountability»

namespace CheckArticle126Source
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.SupervisoryAccountability
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Independently pinned text and sites in every edition, with one registry.
#guard (checkedSites [article126] article126).any (fun rows =>
  rows.length == 2 && rows.all (fun row =>
    row.source.provision.article == .ordinary 126 &&
    row.source.provision.edition == "2018-03-11")) &&
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all
    (fun e => (indexed article126 e).any List.isEmpty)
end CheckArticle126Source
CNLAW-END-TESTS -/
