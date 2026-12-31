-- @audit-tag item-addresses
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Syntax
private def powers62 : List SourceText :=
  [LegislativePowers.legislativeFunctions.reading.source,
   LegislativePowers.superviseConstitutionImplementation.reading.source,
   LegislativePowers.basicLegislationPowers.reading.source,
   Personnel.selectionItem4.reading.source,
   Personnel.selectionItem5.reading.source,
   Personnel.selectionItem6.reading.source,
   Personnel.selectionItem7.reading.source,
   Personnel.selectionItem8.reading.source,
   Personnel.selectionItem9.reading.source,
   ListedPowers.listedPairsItem10.reading.source,
   ListedPowers.listedPairsItem11.reading.source,
   ListedPowers.listedPairsItem12.reading.source,
   ListedPowers.listedPairsItem13.reading.source,
   ListedPowers.listedPairsItem14.reading.source,
   ListedPowers.listedPairsItem15.reading.source,
   ListedPowers.residualPowerScope.reading.source]

#guard Personnel.selectionItem7.expected == [⟨npcOrgId,.elect,.supervisionDirector,none⟩]
#guard Personnel.removalForOffice .supervisionDirector == ⟨npcOrgId,.remove,.supervisionDirector,none⟩
#guard !(Personnel.selectionItem8.expected.contains ⟨npcOrgId,.elect,.supervisionDirector,none⟩)
#guard (Personnel.selectionItem5.expected.length,Personnel.selectionItem6.expected.length) == (7,2)
#guard ListedPowers.residualPower npcOrgId "matter" none == .undetermined

-- 独立抽取核对 2018 年的职权清单。实际表决和任免另需个案证据。
private def extracted62 := CnLawNational.N.Constitution.S001.i_134.rules
#guard extracted62.map (·.quote) == powers62.map (·.quotation)
#guard extracted62.all fun record => record.kind == .power && record.who == "全国人民代表大会"
#guard ([Personnel.selectionItem4, Personnel.selectionItem5, Personnel.selectionItem6,
    Personnel.selectionItem7, Personnel.selectionItem8, Personnel.selectionItem9].zip
    ((extracted62.drop 3).take 6)).all fun (model, record) =>
  Personnel.decodeSelectionRecord record.what == some model.expected

-- Each provision keeps its own authority conditions. Evidence for the premier's
-- nomination does not satisfy the president's or the CMC chair's route.
#guard (Personnel.selectionForOffice .premier).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .undetermined
#guard (Personnel.selectionForOffice .vicePremier).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .established
#guard (Personnel.selectionForOffice .militaryMember).nominationEvidence
  (fun source => if source == .premier then .established else .undetermined) == .undetermined
#guard ListedPowers.listedPower npcOrgId .change .standingCommitteeDecision .undetermined == .undetermined
#guard ListedPowers.listedPower npcscOrgId .change .standingCommitteeDecision .established == .negated
#guard ListedPowers.listedPower npcOrgId .change .stateBudget .established == .negated

-- 保持公开机关接口，并与正式树的当版主体核对。
#guard Congress.Function.electSupervisionDirector.holder == npcOrgId
-- 用迁移前保留的短语配对检查查询在整个有限输入域的结果。
private def independentListedPairs :=
  [ListedPowers.listedPairsItem10Mapping.entries, ListedPowers.listedPairsItem11Mapping.entries,
   ListedPowers.listedPairsItem12Mapping.entries, ListedPowers.listedPairsItem13Mapping.entries,
   ListedPowers.listedPairsItem14Mapping.entries, ListedPowers.listedPairsItem15Mapping.entries]
    |>.flatten |>.flatMap Prod.snd

#guard [npcOrgId, npcscOrgId].all fun actor =>
  ListedPowers.actionUniverse.all fun action =>
    ListedPowers.listedSubjectTerms.expected.all fun subject =>
      [FactStatus.established, .negated, .undetermined].all fun evidence =>
        let expected :=
          if actor != npcOrgId || !independentListedPairs.contains (action, subject) then .negated
          else if subject == .standingCommitteeDecision then evidence else .established
        ListedPowers.listedPower actor action subject evidence == expected

-- 保留旧签名和定义等价性，生产调用经新入口读取同一条文模型。
set_option linter.deprecated false in
example : Personnel.selection = Personnel.selectionForOffice := rfl

set_option linter.deprecated false in
example : Personnel.removal = Personnel.removalForOffice := rfl

set_option linter.deprecated false in
example : ListedPowers.listed = ListedPowers.listedPower := rfl

set_option linter.deprecated false in
example :
    ListedPowers.listed (actor := npcOrgId) (action := .change)
      (subject := .standingCommitteeDecision) (impropriety := .established) =
    ListedPowers.listedPower npcOrgId .change .standingCommitteeDecision .established := rfl

set_option linter.deprecated false in
example {Matter : Type} :
    ListedPowers.otherPower (Matter := Matter) = ListedPowers.residualPower (Matter := Matter) := rfl

set_option linter.deprecated false in
example : LegislativePowers.holder = LegislativePowers.legislativePowerHolder := rfl
