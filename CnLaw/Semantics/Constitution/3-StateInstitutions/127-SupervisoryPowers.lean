import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryPowers
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article127
  retained_from .amended2018
  where
  | S independent source 127 "1"
    | NOUN .nsubj model protectedTheme : ArgumentStructure.ThetaRole := .theme
      | NOUN "监察委员会" => use_term identity.supervisoryCommissionTerm as commission
    | VERB
      | VERB model authority : NKind := .power
        | ADP .adjunction .advmod
          | ADP "依照" => model basis : NormativeBasis := .sourceRequired
          | NOUN .obl
            | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as law
            | NOUN "规定" .compound => model prescriptionKind : ObjectId := ⟨"cn.qualifier.statutoryRule"⟩
        | ADV "独立" .advmod => model independence : ObjectId := ⟨"cn.constitution.independentExercise"⟩
        | VERB "行使" => model exercise : ObjectId := ⟨"cn.action.exercise"⟩
        | NOUN "监察权" .obj => model power : ObjectId := ⟨"cn.constitution.supervisoryPower"⟩
      | PUNCT "，"
      | VERB .conj
        | AUX "不" .aux => model prohibition : NKind := .prohibition
        | VERB "受" => model receive : ObjectId := ⟨"cn.action.receive"⟩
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
    | PUNCT "。"
  | S coordination source 127 "2"
    | NOUN "监察机关" .nsubj => use_term identity.supervisoryOrganTerm as commission
    | VERB .adjunction .advcl
      , { adjunctDistribution := .distributive }
      | VERB "办理" => model handle : ObjectId := ⟨"cn.action.handle"⟩
      | NOUN .obj
        | NOUN .nmod .any
          | NOUN condition violation
            | NOUN "职务违法" => model violation : ObjectId := ⟨"cn.constitution.dutyViolationCase"⟩
          | CCONJ "和"
          | NOUN .conj condition crime
            | NOUN "职务犯罪" => model crime : ObjectId := ⟨"cn.constitution.dutyCrimeCase"⟩
        | NOUN "案件" => model cases : ObjectId := ⟨"cn.constitution.case"⟩
    | PUNCT "，"
    | VERB
      | AUX "应当" .aux => model duty : NKind := .duty
      | ADP .adjunction .obl
        , { description := "三类伙伴共同适用于配合与制约。", adjunctDistribution := .distributive }
        | ADP "与", { relationSlot := .participant ⟨"role.partner"⟩ }
        | NOUN .obl
          | NOUN "审判机关" => model court := stateOrganAccountability.court
          | PUNCT "、"
          | NOUN "检察机关" .conj => model procuratorate := stateOrganAccountability.procuratorate
          | PUNCT "、"
          | NOUN "执法部门" .conj => model enforcement : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.law_enforcement_department"⟩)
      | VERB
        | VERB
          | ADV "互相" .advmod => model mutualDirection : RelationClaims.Direction := .mutual
          | VERB "配合" => model cooperate : ObjectId := ⟨"cn.action.cooperate"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "互相" .advmod => model mutualConstraint := coordination.mutualDirection
          | VERB "制约" => model constrain : ObjectId := ⟨"cn.action.constrain"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«127-SupervisoryPowers»

import CnLaw.Kernel.Syntax.Tree.Nominal

namespace CheckArticle127Source
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution.SupervisoryPowers

-- The new supervisory provision did not exist in the five earlier editions.
private def sourceChecks : Option Bool := do
  let rows ← CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt [article127] article127 .amended2018
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article127]).toOption
  return rows.length == 2 && rows.all (fun row =>
    row.source.provision.article == .ordinary 127 &&
    row.source.provision.edition == "2018-03-11") &&
    (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => e == .amended2018 ||
      !(db.atEdition (article127.key `coordination) e).isOk)

#guard sourceChecks == some true

-- A generic prescription qualifier identifies no specific applicable law.
#guard (show Option Bool from do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article127]).toOption
  let selected ← (db.atEdition (article127.key `independent) .amended2018).toOption
  let p ← (query selected `independent.prescriptionKind).toOption
  let law ← (query selected `independent.law).toOption
  let marker ← (query selected `independent.basis).toOption
  let scope ← marker.cursor.parent?
  let (_,nominal) ← scope.adposition .obl
  let head ← nominal.nominalHead.toOption
  return head.id == law.id && (nominal.children.getD []).any (·.id == p.id) &&
    p.cursor.node.row.grammar.dependency == some .compound &&
    p.cursor.objectId.toOption == some ⟨"cn.qualifier.statutoryRule"⟩ &&
    marker.cursor.binding.bind (·.meaning) == some (.legalBasis .sourceRequired)) == some true
end CheckArticle127Source
CNLAW-END-TESTS -/
