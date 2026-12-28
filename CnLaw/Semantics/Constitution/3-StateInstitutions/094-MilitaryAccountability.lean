import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«093-MilitaryCommission»

/-!
# 中央军事委员会主席的负责对象

本条同时列两机关，未按闭会与否分配，也未在“负责”之外写出“报告工作”。
-/
namespace CnLaw.Semantics.Constitution.MilitaryAccountability

open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.MilitaryCommission

formalized_article article94
  retained_from .enacted1982
  source 94
  where
  | S accountability source "1"
    -- AI 层级原文：句子｜中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中央军事委员会主席
      | PROPN "中央军事委员会" .nmod =>
          use_term leadership.commissionTerm as commission =>
            { explanation := "限定主席所属机关，责任主体为该机关的主席。" }
      | NOUN "主席" =>
          model chair := responsibility.head =>
            { explanation := "沿用第九十三条主席负责制的职务，不含副主席。" }
    | VERB as duty model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜对全国人民代表大会和全国人民代表大会常务委员会负责
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会和全国人民代表大会常务委员会
        | ADP "对", { explanation := "引出两项负责对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
          | PROPN "全国人民代表大会" =>
              use_term powerOrgans.npcTerm =>
                model congress := CnLaw.Semantics.OrganizationAuthority.npcOrgId =>
                  { explanation := "全国人大是第一项负责对象。" }
          | CCONJ "和"
          | PROPN "全国人民代表大会常务委员会" .conj =>
              use_term standing.npcscTerm =>
                model committee := CnLaw.Semantics.OrganizationAuthority.npcscOrgId =>
                  { explanation := "全国人大常委会是独立的第二项负责对象。" }
      | VERB "负责" =>
          model answer := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
            { explanation := "只沿用负责行为，不引入第六十九条的报告义务。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MilitaryAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«094-MilitaryAccountability»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MilitaryAccountability
open CnLaw.Semantics.Constitution.MilitaryCommission
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

#guard
  let rows := article94.reviewProjection.get.sentences
  let rules := CnLawNational.N.Constitution.S001.i_204.rules
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rules.map (·.kind) == [.duty] && rows.all fun row =>
      row.source.provision.paragraph == "1" && [String.join row.tree.tokens] == rules.map (·.quote)
#guard
  let frame := accountability.duty
  accountability.dutyKind == .duty &&
    frame.predicate == some accountability.answer &&
    frame.membersAt? .nsubj == some [composition.chairSeat] &&
    frame.membersAt? .obl == some [CnLaw.Semantics.OrganizationAuthority.npcOrgId,CnLaw.Semantics.OrganizationAuthority.npcscOrgId] &&
    (frame.argumentAt? .nsubj).any (fun arg =>
      arg.nominalStructure.any (fun member =>
        (member.ownerAlong? [.nmod]).any (·.value == some leadership.commission)))
#guard
  let reading := accountability.model.reading
  let npc := CnLaw.Semantics.OrganizationAuthority.npcOrgId
  let committee := CnLaw.Semantics.OrganizationAuthority.npcscOrgId
  let matter : ObjectId := ⟨"test.matter"⟩
  let observe (office recipient action : ObjectId) (answer : Bool) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let roles : List (ObjectId × ObjectId) := [(⟨"role.institution"⟩, ⟨"cn-cmc"⟩),
      (⟨"role.office"⟩, office), (⟨"role.recipient"⟩, recipient), (⟨"role.matter"⟩, matter)]
    ⟨fun role => roles.lookup role,
      ⟨matter, [], [⟨matter, action, answer, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := fun day rows recipient occurrence ownerRoles =>
    accountability.duty.query.evaluate ({
      evidence := ⟨day, [⟨accountability.answer, [reading], []⟩], rows, fun _ _ => true⟩
      sourceRoles := [⟨⟨"role.institution"⟩,[.argument .nsubj ownerRoles],.identity⟩,
        ⟨⟨"role.office"⟩,[.subject],.identity⟩,
        ⟨⟨"role.recipient"⟩,[.argumentMember .obl (.object recipient)],.identity⟩]
      observedRoles := [(⟨"role.matter"⟩,occurrence)] } : PredicateEventCase Nat)
  let chair := composition.chairSeat
  let yes := observe chair npc accountability.answer true
  let no := observe chair committee accountability.answer false
  query 20201201 [yes, no] npc matter [.nmod] == some true &&
    query 20201201 [yes, no] committee matter [.nmod] == some false &&
    query 20201201 [yes] committee matter [.nmod] == none &&
    query 20201201 [yes] npc ⟨"test.other"⟩ [.nmod] == none &&
    query 20201202 [yes] npc matter [.nmod] == none &&
    query 20201201 [yes] npc matter [.compound] == none &&
    query 20201201 [yes] ⟨"not.recipient"⟩ matter [.nmod] == none &&
    query 20201201 [observe composition.viceSeat npc accountability.answer true] npc matter [.nmod] == none &&
    query 20201201 [observe chair npc ⟨"cn.constitution.art69.report"⟩ true] npc matter [.nmod] == none
CNLAW-END-TESTS -/
