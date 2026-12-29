import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国务院组成及负责制

组成列举属于完整第一款。总理负责制适用于国务院；部长、主任负责制各自适用于所属部委。组织事项由法律规定。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilOrganization
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article86
  retained_from .enacted1982
  where
  | S composition source 86 "1"
    -- AI 层级原文：句子｜国务院由下列人员组成：总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长。
    | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条的国务院机关。" }
    | VERB
      -- AI 层级原文：动词短语｜由下列人员组成：总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由下列人员
        | ADP "由", { explanation := "引出下列组成职务。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜下列人员
          , { description := "冒号后成员说明此处的人员。", syntaxRef := some `compositionPersonnel
              confirmedApposition := some { supplement := `compositionMembers, reading := .specifies } }
          | DET "下列" .det, { explanation := "指向冒号后的整组成员。" }
          | NOUN "人员" =>
              model persons : ObjectId := ⟨"cn.constitution.art86.persons"⟩ =>
                { explanation := "实际人员与职务类别分开。" }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"cn.constitution.art86.compose"⟩ =>
            { explanation := "列举国务院的组成。" }
      | PUNCT "："
      | NOUN .appos
        , { description := "冒号后列举前面的人员；不可误读为组成动作的直接宾语。", syntaxRef := some `compositionMembers }
        -- AI 层级原文：名词短语｜总理，副总理若干人，国务委员若干人，各部部长，各委员会主任，审计长，秘书长
        | NOUN "总理" =>
            model premierSeat : ObjectId := ⟨"cn.office.premier"⟩ =>
              { explanation := "此处列出国务院组成职务。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜副总理若干人
          | NOUN "副总理" =>
              model viceSeat : ObjectId := ⟨"cn.office.vicePremier"⟩ =>
                { explanation := "此处列出国务院组成职务。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model viceCardinality : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "不规定明确人数。" }
            | NOUN "人" =>
                model viceUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "计数单位为人。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜国务委员若干人
          | NOUN "国务委员" =>
              model councillorSeat : ObjectId := ⟨"cn.office.stateCouncillor"⟩ =>
                { explanation := "此处列出国务院组成职务。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model councillorCardinality : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "不规定明确人数。" }
            | NOUN "人" =>
                model councillorUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "计数单位为人。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜各部部长
          | NOUN .nmod
            | DET "各" .det => model ministryOwnerQuantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一覆盖相关的机关，不断言具体机关名册。" }
            | NOUN "部" =>
                model ministryOwner : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩) =>
                  { explanation := "此职务所归属的实际机关类别。" }
          | NOUN "部长" =>
              model ministerSeat : ObjectId := ⟨"cn.office.minister"⟩ =>
                { explanation := "此处列出国务院组成职务。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜各委员会主任
          | NOUN .nmod
            | DET "各" .det => model commissionOwnerQuantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一覆盖相关的机关，不断言具体机关名册。" }
            | NOUN "委员会" =>
                model commissionOwner : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_commission"⟩) =>
                  { explanation := "此职务所归属的实际机关类别。" }
          | NOUN "主任" =>
              model directorSeat : ObjectId := ⟨"cn.office.commissionDirector"⟩ =>
                { explanation := "此处列出国务院组成职务。" }
        | PUNCT "，"
        | NOUN "审计长" .conj =>
            model auditorSeat : ObjectId := ⟨"cn.office.auditorGeneral"⟩ =>
              { explanation := "此处列出国务院组成职务。" }
        | PUNCT "，"
        | NOUN "秘书长" .conj =>
            model secretarySeat : ObjectId := ⟨"cn.office.secretaryGeneral"⟩ =>
              { explanation := "此处列出国务院组成职务。" }
    | PUNCT "。"
  | S councilResponsibility source 86 "2"  -- AI 层级原文：句子｜国务院实行总理负责制。
    | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as council => { explanation := "指第八十五条的国务院机关。" }
    | VERB
      | VERB "实行" =>
          model practice : ObjectId := ⟨"cn.constitution.art86.practice"⟩ =>
            { explanation := "在国务院实行负责制。" }
      | NOUN .obj
        | NOUN "总理" .nmod =>
            model head := composition.premierSeat =>
              { explanation := "国务院层级负责职务为总理。" }
        | NOUN "负责制" =>
            model responsibility : ObjectId := ⟨"cn.constitution.art86.responsibility"⟩ =>
              { explanation := "国务院的总理负责制。" }
    | PUNCT "。"
  | S departmentResponsibility source 86 "2"  -- AI 层级原文：句子｜各部、各委员会实行部长、主任负责制。
    | NOUN .nsubj
      | NOUN export_term ministryTerm
        , { description := "部长所负责的机关类别。", syntaxRef := some `ministryClass }
        | DET "各" .det => model ministryScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "覆盖各部，而非其中一个已知机关。" }
        | NOUN "部" => model ministry := composition.ministryOwner =>
            { explanation := "国务院所属的部门类别。" }
      | PUNCT "、"
      | NOUN .conj export_term commissionTerm
        , { description := "主任所负责的机关类别。", syntaxRef := some `commissionClass }
        | DET "各" .det => model commissionScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "覆盖各委员会，而非其中一个已知机关。" }
        | NOUN "委员会" => model commission := composition.commissionOwner =>
            { explanation := "国务院所属的部门类别。" }
    | VERB
      | VERB "实行" => model practice := councilResponsibility.practice => { explanation := "负责制的实施。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN
            , { description := "此处部长和部相对应。", pairedWith := some `ministryClass }
            | NOUN "部长" => model ministerOffice := composition.ministerSeat =>
                { explanation := "部长负责本部。" }
          | PUNCT "、"
          | NOUN .conj
            , { description := "此处主任和委员会相对应。", pairedWith := some `commissionClass }
            | NOUN "主任" => model directorOffice := composition.directorSeat =>
                { explanation := "主任负责本委员会。" }
        | NOUN "负责制" => model responsibility := councilResponsibility.responsibility =>
            { explanation := "部委各自的负责制。" }
    | PUNCT "。"
  | S organizationReservation source 86 "3"  -- AI 层级原文：句子｜国务院的组织由法律规定。
    | NOUN  -- AI 层级原文：名词短语｜国务院的组织
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国务院的
        | PROPN "国务院" => use_term identity.cabinetTerm as council => { explanation := "指第八十五条的国务院机关。" }
        | PART "的", { explanation := "保留事项属于国务院组织。", value := .term organizationReservation.council }
      | NOUN "组织" =>
          model subject : ObjectId := ⟨"cn.constitution.art86.subject"⟩ =>
            { explanation := "保留事项是组织。" }
    | VERB  -- AI 层级原文：动词短语｜由法律规定
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "明确要求法律规定。", value := .term organizationReservation.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "法律保留的规范层级。" }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art86.prescribe"⟩ =>
            { explanation := "由法律规定国务院组织。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilOrganization

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»

namespace CheckOrg86
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence StateCouncilOrganization

private def registry86 := (History.registryFor [StateInstitution.article62,StateCouncilIdentity.article85,StateCouncilOrganization.article86]).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article86] article86).getD []
private def compositionLines := CnLawNational.N.Constitution.S001.i_176.rules ++ CnLawNational.N.Constitution.S001.i_177.rules ++ CnLawNational.N.Constitution.S001.i_178.rules ++ CnLawNational.N.Constitution.S001.i_179.rules ++ CnLawNational.N.Constitution.S001.i_180.rules ++ CnLawNational.N.Constitution.S001.i_181.rules ++ CnLawNational.N.Constitution.S001.i_182.rules ++ CnLawNational.N.Constitution.S001.i_183.rules
private def responsibility := CnLawNational.N.Constitution.S001.i_184.rules
private def organization := CnLawNational.N.Constitution.S001.i_185.rules
#guard rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation) ==
  [String.join (compositionLines.map (·.quote))] ++ (responsibility.flatMap fun rule =>
    ((rule.quote.splitOn "。").filter (!·.isEmpty)).map (· ++ "。")) ++ organization.map (·.quote)
-- The seven actual member heads and their source-local modifiers; do not read the former author tuple list.
private def expectedOffices : List ObjectId :=
  [⟨"cn.office.premier"⟩, ⟨"cn.office.vicePremier"⟩, ⟨"cn.office.stateCouncillor"⟩,
    ⟨"cn.office.minister"⟩, ⟨"cn.office.commissionDirector"⟩,
    ⟨"cn.office.auditorGeneral"⟩, ⟨"cn.office.secretaryGeneral"⟩]

private def council : ObjectRef := .object ⟨"cn-state-council"⟩
private def department : ObjectRef := .object ⟨"cabinet-department"⟩
private def ministry : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩
private def commission : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_commission"⟩

private def universal86 {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (c : Cursor s) : Option Bool := do
  let det ← qualifier c .det
  return (← det.binding).meaning == some (.quantifier .universal)

private def offices86 (e : Edition) (ownerOnly := false) : Option Bool := do
  let db ← registry86
  let s ← (db.atEdition (article86.key `composition) e).toOption
  let p ← loc s `composition.persons
  let a ← p.apposition.toOption
  let host ← (s.syntaxEndpoint `compositionPersonnel).toOption
  let group ← (s.syntaxEndpoint `compositionMembers).toOption
  guard (a.reading == .specifies && a.host.id == host.id && a.supplement.id == group.id &&
    a.head.id == p.id && idAt p == some ⟨"cn.constitution.art86.persons"⟩ &&
    (← (← loc s `composition.compose).parent?).id == a.governor.id)
  let [premier,vice,councillor,minister,director,auditor,secretary] := pieces group | none
  let m ← qualifier minister .nmod
  let d ← qualifier director .nmod
  guard (refAt m == some ministry && refAt m != some commission &&
    refAt d == some commission && refAt d != some ministry)
  if ownerOnly then return (← universal86 m) && (← universal86 d)
  let offices ← (pieces group).mapM idAt
  let hostVerb := a.governor
  return offices == expectedOffices && !offices.contains ⟨"cn.office.president"⟩ &&
    (hostVerb.role .obj).isNone && ((pieces group).map (·.id)).eraseDups.length == 7 &&
    several vice && several councillor && [premier,minister,director,auditor,secretary].all
      fun c => (c.indefiniteMeasure.toOption).any Option.isNone

#guard History.supportedEditions.all fun e => offices86 e == some true
#guard History.supportedEditions.all fun e => offices86 e true == some true

private def pairsFor? (e : Edition) (owner : Lean.Name) (determiners := false) :
    Option (List (ObjectRef × ObjectId)) := do
  let db ← registry86
  let s ← (db.atEdition (article86.key owner) e).toOption
  let frame ← (← loc s (owner ++ `practice)).predication.toOption
  let roles ← qualifier frame.object .nmod
  let pairs ← if owner == `councilResponsibility then pure [(frame.subject,roles)]
    else (frame.subject.pairedMembers roles).toOption
  pairs.mapM fun (body,seat) => do
    guard (body.id != seat.id)
    if determiners then guard (← universal86 body)
    return (← refAt body,← idAt seat)

private def selects (pairs : List (ObjectRef × ObjectId)) (body : ObjectRef) (office : ObjectId) : Bool :=
  pairs.contains (body,office)

private def departmentResponsibilityAt (pairs : List (ObjectRef × ObjectId))
    (body kind : ObjectRef) (office : ObjectId)
    (memberOf : ObjectRef → ObjectId → ObjectRef → FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (body != council && selects pairs kind office),
    memberOf body ⟨"cn-state-council"⟩ kind]

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (pairsFor? edition `councilResponsibility).any (fun pairs =>
    pairs.length == 1 && selects pairs council ⟨"cn.office.premier"⟩ &&
    !selects pairs council ⟨"cn.office.minister"⟩) &&
  (pairsFor? edition `departmentResponsibility).any (fun pairs =>
    pairs.length == 2 && selects pairs ministry ⟨"cn.office.minister"⟩ &&
    selects pairs commission ⟨"cn.office.commissionDirector"⟩ &&
    !selects pairs ministry ⟨"cn.office.commissionDirector"⟩ &&
    !selects pairs commission ⟨"cn.office.minister"⟩ &&
    pairs.eraseDups.length == 2)

#guard (pairsFor? .amended2018 `departmentResponsibility).any fun pairs =>
  ([.established,.negated,.undetermined] : List FactStatus).all fun belongs =>
    let memberOf := fun body owner kind =>
      if (body,owner,kind) == (department,⟨"cn-state-council"⟩,ministry) then belongs else .undetermined
    departmentResponsibilityAt pairs department ministry ⟨"cn.office.minister"⟩ memberOf == belongs &&
    departmentResponsibilityAt pairs department ministry ⟨"cn.office.commissionDirector"⟩ memberOf == .negated &&
    departmentResponsibilityAt pairs council ministry ⟨"cn.office.minister"⟩ memberOf == .negated


#guard History.supportedEditions.all fun e =>
  (pairsFor? e `departmentResponsibility true).any fun pairs => pairs.length == 2
end CheckOrg86
CNLAW-END-TESTS -/
