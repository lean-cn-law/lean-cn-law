import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryOrganization
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article124
  retained_from .amended2018
  where
  | S establishment source 124 "1"
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as country
    | VERB
      | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establish"⟩
      | NOUN .obj
        | PROPN "国家监察委员会" export_term nationalSupervisionTerm =>
            model national : ObjectId := ⟨"cn-nsc"⟩
        | CCONJ "和"
        | NOUN .conj
          | NOUN "地方" .nmod => use_term powerOrgans.localLevelTerm as level
          | DET "各级" .det => model levels : ScopeQuantifier := .universal
          | NOUN "监察委员会" export_term localSupervisionTerm =>
              model localCommission : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_supervision_commission"⟩)
    | PUNCT "。"
  | S composition source 124 "2"
    | NOUN "监察委员会" .nsubj => use_term identity.supervisoryCommissionTerm as commission
    | VERB
      | ADP .adjunction .obl
        | ADP "由"
        | NOUN .obl
          , { description := "冒号后成员说明此处的人员。", syntaxRef := some `compositionPersonnel
              confirmedApposition := some { supplement := `compositionMembers, reading := .specifies } }
          | DET "下列" .det
          | NOUN "人员" => model personnel : ObjectId := ⟨"cn.constitution.art124.personnel"⟩
      | VERB "组成" => model compose : ObjectId := ⟨"cn.constitution.art124.compose"⟩
      | PUNCT "："
      | NOUN .appos
        , { description := "冒号后列举实际组成职务。", syntaxRef := some `compositionMembers }
        | NOUN "主任" export_term supervisoryDirectorTerm =>
            model director : ObjectId := ⟨"cn.office.supervisionDirector"⟩
        | PUNCT "，"
        | NOUN .conj
          | NOUN "副主任" => model deputy : ObjectId := ⟨"cn.office.supervisionDeputyDirector"⟩
          | NOUN .nummod
            | NUM "若干" .nummod => model deputyQuantity : CnLaw.Quantitative.IndefiniteCardinality := .unspecified
            | NOUN "人" => model deputyUnit : CnLaw.Quantitative.Unit := .count
        | PUNCT "，"
        | NOUN .conj
          | NOUN "委员" => model member : ObjectId := ⟨"cn.office.supervisionMember"⟩
          | NOUN .nummod
            | NUM "若干" .nummod => model memberQuantity : CnLaw.Quantitative.IndefiniteCardinality := .unspecified
            | NOUN "人" => model memberUnit : CnLaw.Quantitative.Unit := .count
    | PUNCT "。"
  | S directorTerm source 124 "3"
    | NOUN .nsubj
      | NOUN .nmod
        | NOUN "监察委员会" .nmod => use_term identity.supervisoryCommissionTerm as commission
        | NOUN "主任" => use_term composition.supervisoryDirectorTerm as director
      | DET "每届" .det => model each : ScopeQuantifier := .universal
      | NOUN "任期" => use_term termLength.tenureTerm as tenure
    | VERB
      | ADP .adjunction .obl
        | ADP "同"
        | NOUN .obl
          | NOUN .nmod
            | NOUN "本级" .nmod => model level : ObjectId := ⟨"cn.relation.sameLevel"⟩
            | NOUN "人民代表大会" => model congress := powerOrgans.organKind
          | DET "每届" .det => model eachCongress : ScopeQuantifier := .universal
          | NOUN "任期" => use_term termLength.tenureTerm as congressTerm
      | ADJ "相同" => model equality : NumericComparison true true := .eq
    | PUNCT "。"
  | S nationalLimit source 124 "3"
    | NOUN .nsubj
      | PROPN "国家监察委员会" .nmod => use_term establishment.nationalSupervisionTerm as national
      | NOUN "主任" => use_term composition.supervisoryDirectorTerm as director
    | VERB as limitFrame
      | VERB .adjunction .advcl
        | ADV "连续" .advmod => model consecutive : ObjectId := ⟨"cn.constitution.art124.consecutive"⟩
        | VERB "任职" => model hold : ObjectId := ⟨"cn.constitution.art124.holding"⟩
      | AUX "不得" .aux => model force : NKind := .prohibition
      | VERB "超过" => model exceed : NumericComparison true true := .gt
      | NOUN .obj
        | NUM "两" .nummod => model maximum : Nat := 2
        | NOUN "届" => model unit : CnLaw.Quantitative.Unit := .count
    | PUNCT "。"
  | S statutoryOrganization source 124 "4"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        , { description := "监察委员会共同限定组织和职权。", adjunctDistribution := .distributive }
        | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as commission
        | PART "的" .case
      | NOUN
        | NOUN "组织" => model organization : ObjectId := ⟨"cn.constitution.organization"⟩
        | CCONJ "和"
        | NOUN "职权" .conj => model authority : ObjectId := ⟨"cn.constitution.authority"⟩
    | VERB
      | ADP .adjunction .obl
        | ADP "由" => model sourceRole : ArgumentStructure.ThetaRole := .agent
        | NOUN "法律" .obl => use_term constitutionalSupremacy.nationalLawTerm as law
      | VERB "规定" => model stipulate : ObjectId := ⟨"cn.action.stipulate"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryOrganization

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«124-SupervisoryOrganization»

import CnLaw.Kernel.Syntax.Tree.Nominal

namespace CheckArticle124Source
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.SupervisoryOrganization
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Independently pinned text and sites in every edition, with one registry.
#guard (checkedSites [article124] article124).any (fun rows =>
  rows.length == 5 && rows.all (fun row =>
    row.source.provision.article == .ordinary 124 &&
    row.source.provision.edition == "2018-03-11")) &&
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all
    (fun e => (indexed article124 e).any List.isEmpty)
-- The actual listed personnel is a forward apposition, not an independent
-- assertion that a concrete person holds any office.
#guard (show Option Bool from do
  let db ← (registryFor [article124]).toOption
  let selected ← (db.atEdition (article124.key `composition) .amended2018).toOption
  let personnel ← (query selected `composition.personnel).toOption
  let director ← (query selected `composition.director).toOption
  let host ← (selected.syntaxEndpoint `compositionPersonnel).toOption
  let members ← (selected.syntaxEndpoint `compositionMembers).toOption
  let actual ← personnel.cursor.appositionGeometry.toOption
  let some group := actual.content.projectedGroup | none
  return actual.head.id == personnel.id && actual.host.id == host.id &&
    actual.supplement.id == members.id && actual.reading == some .specifies &&
    group.members.map (·.spelling) == ["主任","副主任若干人","委员若干人"] &&
    (host.children.getD []).any (fun c => c.spelling == "下列" &&
      c.node.row.grammar.dependency == some .det && c.modality.isNone) &&
    (director.cursor.appositionGeometry.toOption).isNone) == some true
end CheckArticle124Source
CNLAW-END-TESTS -/
