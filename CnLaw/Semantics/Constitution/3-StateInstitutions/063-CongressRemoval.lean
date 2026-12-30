import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

/-!
# 全国人民代表大会的罢免职权

「有权罢免」位于统领句，管辖各项所列人员。2018 年新增监察委主任，
后续项号顺移。罢免依据、程序和实际决定另行查证。
-/

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax

formalized_article article63
  retained_from .enacted1982
  source 63
  where
  | S removals source "1"
    -- AI 层级原文：句子｜全国人民代表大会有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）最高人民法院院长；（五）最高人民检察院检察长。
    | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as congress => { explanation := "罢免权的机关。" }
    | VERB
      -- AI 层级原文：动词短语｜有权罢免下列人员：（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）最高人民法院院长；（五）最高人民检察院检察长。
      | AUX "有权" => model authorityMode : NKind := .power => { explanation := "授予罢免职权。" }
      | VERB "罢免" =>
          model removeAction : ObjectId := ⟨"cn.action.remove"⟩ =>
            { explanation := "统领全部明列职位。" }
      | NOUN  -- AI 层级原文：名词短语｜下列人员
        | DET "下列",
          { explanation := "指向冒号后的各法定编号项，按本版名单确定范围。", value := .term removals.holders }
        | NOUN "人员" =>
            model holders : SourceOperation := .exactOfficeHolders =>
              { explanation := "所列人员须是相应机关的职务担任者；职务名本身不证明个人任职。" }
      | PUNCT "："
      | NOUN as offices
        -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；（三）中央军事委员会主席和中央军事委员会其他组成人员；（四）最高人民法院院长；（五）最高人民检察院检察长。
        | NOUN source "1[1].1"  -- AI 层级原文：名词短语｜（一）中华人民共和国主席、副主席；
          | PUNCT "（一）"
          | NOUN  -- AI 层级原文：名词短语｜中华人民共和国主席、副主席
            | NOUN .adjunction .nmod
              , { description := "所属机关分别限定下列并列职位。", adjunctDistribution := .distributive }
              | PROPN "中华人民共和国" =>
                  use_term stateNature.prcTerm =>
                    model countryOfPresidency : ObjectId := stateNature.subject =>
                      { explanation := "主席和副主席所指国家。" }
            | NOUN  -- AI 层级原文：名词短语｜主席、副主席
              | NOUN "主席" =>
                  model presidentOffice : ObjectId := ⟨"cn.office.president"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "副主席" .conj =>
                  model vicePresidentOffice : ObjectId := ⟨"cn.office.vicePresident"⟩ =>
                    { explanation := "罢免权所列职位。" }
          | PUNCT "；"
        | NOUN source "1[1].2"
          -- AI 层级原文：名词短语｜（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；
          | PUNCT "（二）"
          | NOUN  -- AI 层级原文：名词短语｜国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
            | NOUN .adjunction .nmod
              , { description := "所属机关分别限定下列并列职位。", adjunctDistribution := .distributive }
              | PROPN "国务院" =>
                  model cabinet : ObjectId := powers.premierInstitution =>
                    { explanation := "本项职务所属国务院。" }
            | NOUN  -- AI 层级原文：名词短语｜总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
              | NOUN "总理" =>
                  model premierOffice : ObjectId := ⟨"cn.office.premier"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "副总理" .conj =>
                  model vicePremierOffice : ObjectId := ⟨"cn.office.vicePremier"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "国务委员" .conj =>
                  model stateCouncillorOffice : ObjectId := ⟨"cn.office.stateCouncillor"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "各部部长" .conj =>
                  model ministerOffice : ObjectId := ⟨"cn.office.minister"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "各委员会主任" .conj =>
                  model commissionDirectorOffice : ObjectId := ⟨"cn.office.commissionDirector"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "审计长" .conj =>
                  model auditorGeneralOffice : ObjectId := ⟨"cn.office.auditorGeneral"⟩ =>
                    { explanation := "罢免权所列职位。" }
              | PUNCT "、"
              | NOUN "秘书长" .conj =>
                  model secretaryGeneralOffice : ObjectId := ⟨"cn.office.secretaryGeneral"⟩ =>
                    { explanation := "罢免权所列职位。" }
          | PUNCT "；"
        | NOUN source "1[1].3"  -- AI 层级原文：名词短语｜（三）中央军事委员会主席和中央军事委员会其他组成人员；
          | PUNCT "（三）"
          | NOUN  -- AI 层级原文：名词短语｜中央军事委员会主席和中央军事委员会其他组成人员
            | NOUN  -- AI 层级原文：名词短语｜中央军事委员会主席
              | NOUN .adjunction .nmod
                | PROPN "中央军事委员会" =>
                    model militaryChairBody : ObjectId := powers.militaryChairInstitution =>
                      { explanation := "军委主席所属机关。" }
              | NOUN "主席" =>
                  model militaryChairOffice : ObjectId := ⟨"cn.office.militaryChair"⟩ =>
                    { explanation := "罢免权所列职位。" }
            | CCONJ "和"
            | NOUN .conj  -- AI 层级原文：名词短语｜中央军事委员会其他组成人员
              | NOUN .adjunction .nmod
                | PROPN "中央军事委员会" =>
                    model militaryMembersBody : ObjectId := powers.militaryChairInstitution =>
                      { explanation := "其他组成人员所属机关。" }
              | NOUN "其他组成人员" =>
                  model militaryMemberOffice : ObjectId := ⟨"cn.office.militaryMember"⟩ =>
                    { explanation := "罢免权所列职位。" }
          | PUNCT "；"
        | NOUN retained_from .amended2018 source "1[1].4"  -- AI 层级原文：名词短语｜（四）国家监察委员会主任；
          | PUNCT "（四）"
          | NOUN  -- AI 层级原文：名词短语｜国家监察委员会主任
            | NOUN .adjunction .nmod
              | PROPN "国家监察委员会" =>
                  model supervisionBody : ObjectId := powers.directorInstitution =>
                    { explanation := "监察委主任所属机关。" }
            | NOUN "主任" =>
                model supervisionDirectorOffice : ObjectId := ⟨"cn.office.supervisionDirector"⟩ =>
                  { explanation := "罢免权所列职位。" }
          | PUNCT "；"
        | NOUN source "1[1].4" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：名词短语｜（四）最高人民法院院长；
            source "1[1].5" retained_from .amended2018
          | PUNCT "（四）" through .amended2004
          | PUNCT "（五）" retained_from .amended2018
          | NOUN  -- AI 层级原文：名词短语｜最高人民法院院长
            | NOUN .adjunction .nmod
              | PROPN "最高人民法院" =>
                  model courtBody : ObjectId := powers.courtInstitution =>
                    { explanation := "法院院长所属机关。" }
            | NOUN "院长" =>
                model courtPresidentOffice : ObjectId := ⟨"cn.office.courtPresident"⟩ =>
                  { explanation := "罢免权所列职位。" }
          | PUNCT "；"
        | NOUN source "1[1].5" retained_from .enacted1982 through .amended2004
          -- AI 层级原文：名词短语｜（五）最高人民检察院检察长。
            source "1[1].6" retained_from .amended2018
          | PUNCT "（五）" through .amended2004
          | PUNCT "（六）" retained_from .amended2018
          | NOUN  -- AI 层级原文：名词短语｜最高人民检察院检察长
            | NOUN .adjunction .nmod
              | PROPN "最高人民检察院" =>
                  model procuratorateBody : ObjectId := powers.procuratorInstitution =>
                    { explanation := "检察长所属机关。" }
            | NOUN "检察长" =>
                model procuratorGeneralOffice : ObjectId := ⟨"cn.office.procuratorGeneral"⟩ =>
                  { explanation := "罢免权所列职位。" }
          | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»

namespace CnLaw.Semantics.Constitution.Tests.RemovalContract063
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def articles := [article1,article2,article62,article63]
private def database := registryFor articles
private def expected (e : Edition) : List (String × String) :=
  [("cn-prc","cn.office.president"),("cn-prc","cn.office.vicePresident"),
  ("cn-state-council","cn.office.premier"),("cn-state-council","cn.office.vicePremier"),
  ("cn-state-council","cn.office.stateCouncillor"),("cn-state-council","cn.office.minister"),
  ("cn-state-council","cn.office.commissionDirector"),("cn-state-council","cn.office.auditorGeneral"),
  ("cn-state-council","cn.office.secretaryGeneral"),("cn-cmc","cn.office.militaryChair"),
  ("cn-cmc","cn.office.militaryMember")] ++
  (if e == .amended2018 then [("cn-nsc","cn.office.supervisionDirector")] else []) ++
  [("cn-spc","cn.office.courtPresident"),("cn-spp","cn.office.procuratorGeneral")]
private def checkRoster (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article63.key `removals) (.unique e ref) | return false
  let .ok kind := query s `removals.holders | return false
  let .ok offices := query s `removals.offices | return false
  let .ok authority := query s `removals.congress | return false
  let .ok modality := query s `removals.authorityMode | return false
  let .ok remove := query s `removals.removeAction | return false
  let .ok link := authority.cursor.resolve `powerOrgans.npcTerm | return false
  let .ok roster := kind.cursor.exactOfficeHolders offices.cursor | return false
  let expectedIds := (expected e).map (fun (owner,member) => ((⟨owner⟩ : ObjectId),(⟨member⟩ : ObjectId)))
  let actual := roster.mapM (fun office => do
    let owner ← office.owner.identity
    let member ← office.member.identity
    return (owner,member))
  let groups := if e == .amended2018 then [2,7,2,1,1,1] else [2,7,2,1,1]
  let counts := groups.zipIdx |>.map fun (_,i) =>
    (roster.filter fun entry => entry.item.node.row.grammar.address == some (.sentence "1" 1 [i+1])).length
  let .ok grant := select db (article62.key `powers) (.unique e ref) | return false
  let .ok grants := query grant `powers.items | return false
  let election := if e == .amended2018 then
    (grants.cursor.powerItem (.sentence "1" 1 [7])).toOption.any fun item =>
      (item.action `powers.electDirector).toOption.any fun act =>
        act.action.identity == some ⟨"cn.action.elect"⟩ &&
        act.arguments.any (fun root =>
          (query grant `powers.supervisionDirectorOffice).toOption.any fun target =>
            root.node.start ≤ target.id && target.id ≤ root.id &&
            target.cursor.identity == some ⟨"cn.office.supervisionDirector"⟩)
    else (query grant `powers.electDirector).toOption.isNone
  return modality.cursor.modality == some .power &&
    remove.cursor.identity == some ⟨"cn.action.remove"⟩ &&
    link.targetKey == article2.key `powerOrgans && link.target.ref == ref &&
    link.target.record.site.source.provision.article == .ordinary 2 &&
    link.origin.objectReference.toOption == some (.object ⟨"cn-npc"⟩) &&
    actual == some expectedIds && roster.length == expectedIds.length &&
    counts == groups && election &&
    (kind.cursor.exactOfficeHolders authority.cursor).toOption.isNone

#guard supportedEditions.all checkRoster

private def checkVersion (requested supplied : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some rr := articlePreparedWindows.referenceFor? requested | return false
  let some sr := articlePreparedWindows.referenceFor? supplied | return false
  let id := article63.key `removals
  let .ok a := select db id (.unique requested rr) | return false
  let .ok b := select db id (.unique supplied sr) | return false
  return (validate a a.record.site b.record.tree.rows ==
      ((requested == .amended2018) == (supplied == .amended2018))) &&
    (select db id (.unique requested sr)).toOption.isSome == (requested == supplied)
#guard supportedEditions.all fun r => supportedEditions.all (checkVersion r)

private def checkShapes : Bool :=
  (checkedSites [article63] article63 (fun site index =>
    site.source.provision.paragraph == "1" &&
    (childSpellings index).any fun groups =>
      groups.contains ["中央军事委员会主席","和","中央军事委员会其他组成人员"]
  )).any (fun rows => rows.length == 6)
#guard checkShapes
#guard CnLawNational.N.Constitution.S001.i_135.rules.length == 7 &&
  CnLawNational.N.Constitution.S001.i_135.rules.all fun record =>
    record.kind == .power && record.who == "全国人民代表大会"

private def checkMutations (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok s := select db (article63.key `removals) (.unique e ref) | return false
  let .ok modal := query s `removals.authorityMode | return false
  let .ok action := query s `removals.removeAction | return false
  let .ok kind := query s `removals.holders | return false
  let .ok offices := query s `removals.offices | return false
  let .ok roster := kind.cursor.exactOfficeHolders offices.cursor | return false
  let rows := s.record.tree.rows
  let index := s.record.tree.index
  let wrap := fun (first second : Nat) => Id.run do
    let [parent] := index.nodes.toList.zipIdx.filter (fun (node,_) =>
      node.children.contains first && node.children.contains second) | []
    let some firstRow := rows[first]? | []
    let .branch arity := parent.1.row.shape | []
    return rows.zipIdx.flatMap (fun (row,i) =>
      if i == second then [row,{firstRow with shape := .branch 2, names := [], value := none, input := none, exports := [], grammar := {firstRow.grammar with references := []}}]
      else if i == parent.2 then [{row with shape := .branch (arity-1)}]
      else [row])
  let [det] := index.nodes.toList.zipIdx.filter (fun (node,_) => node.row.shape == .token "下列") | return false
  let wrongModal := wrap modal.id action.id
  let wrongHead := wrap det.2 kind.id
  let [court,procurator] := roster.drop (roster.length-2) | return false
  let duplicate := rows.zipIdx.map fun (row,i) =>
    if i == procurator.owner.id then {row with value := court.owner.node.row.value, grammar := {row.grammar with references := court.owner.node.row.grammar.references}}
    else if i == procurator.member.id then {row with value := court.member.node.row.value}
    else row
  let invalid := fun candidate => candidate != rows &&
    (prepare candidate).any (fun tree => tree.text == index.text) &&
    !validate s s.record.site candidate
  return validate s s.record.site rows && invalid wrongModal &&
    invalid wrongHead && invalid duplicate
#guard supportedEditions.all checkMutations
end CnLaw.Semantics.Constitution.Tests.RemovalContract063
CNLAW-END-TESTS -/
