import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryLeadership
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article125
  retained_from .amended2018
  where
  | S highest source 125 "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | PROPN "国家监察委员会" => use_term establishment.nationalSupervisionTerm as national
    | AUX "是" .cop => model classification : NKind := .definition
    | NOUN
      | ADJ "最高" .amod => model rank := CnLaw.Semantics.Constitution.CongressStatus.highest.rank
      | NOUN "监察机关" => use_term identity.supervisoryOrganTerm as organ
    | PUNCT "。"
  | S leadership source 125 "2"
    | S
      | PROPN "国家监察委员会" .nsubj => use_term establishment.nationalSupervisionTerm as national
      | VERB
        | VERB "领导" => model lead : ObjectId := ⟨"cn.action.lead"⟩
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN "地方各级监察委员会" => use_term establishment.localSupervisionTerm as localCommission
            | PART "的" .case
          | NOUN "工作" => model work : ObjectId := ⟨"cn.constitution.supervisoryWork"⟩
    | PUNCT "，"
    | S .conj
      | NOUN .nsubj
        | NOUN "上级" .nmod => model upper : ObjectId := ⟨"cn.relation.superiorLevel"⟩ =>
            { relationSlot := .participant ⟨"role.superior"⟩ }
        | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as superior
      | VERB
        | VERB "领导" => model leadUpper := leadership.lead
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN
              | NOUN "下级" .nmod => model lower := leadership.upper =>
                  { relationSlot := .participant ⟨"role.subordinate"⟩ }
              | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as subordinate
            | PART "的" .case
          | NOUN "工作" => model upperWork := leadership.work
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryLeadership

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«125-SupervisoryLeadership»

namespace CheckArticle125Source
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.SupervisoryLeadership
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Independently pinned text and sites in every edition, with one registry.
#guard (checkedSites [article125] article125).any (fun rows =>
  rows.length == 2 && rows.all (fun row =>
    row.source.provision.article == .ordinary 125 &&
    row.source.provision.edition == "2018-03-11")) &&
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all
    (fun e => (indexed article125 e).any List.isEmpty)
end CheckArticle125Source
CNLAW-END-TESTS -/
