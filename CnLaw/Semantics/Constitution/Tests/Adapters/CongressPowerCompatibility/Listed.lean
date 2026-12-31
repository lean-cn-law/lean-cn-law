-- @audit-tag item-addresses
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers

/-! Independent listed-power finite input audit, separate from personnel,
printed-source identity and legislative compatibility checks. -/

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Syntax

#guard ListedPowers.residualPower npcOrgId "matter" none == .undetermined
#guard ListedPowers.listedPower npcOrgId .change .standingCommitteeDecision .undetermined == .undetermined
#guard ListedPowers.listedPower npcscOrgId .change .standingCommitteeDecision .established == .negated
#guard ListedPowers.listedPower npcOrgId .change .stateBudget .established == .negated
-- 用迁移前保留的短语配对检查查询在整个有限输入域的结果。
private def independentListedPairs :=
  [ListedPowers.listedPairsItem10Mapping.entries, ListedPowers.listedPairsItem11Mapping.entries,
   ListedPowers.listedPairsItem12Mapping.entries, ListedPowers.listedPairsItem13Mapping.entries,
   ListedPowers.listedPairsItem14Mapping.entries, ListedPowers.listedPairsItem15Mapping.entries]
    |>.flatten |>.flatMap Prod.snd

#guard
  let check := ListedPowers.listedPower
  [npcOrgId, npcscOrgId].all fun actor =>
    ListedPowers.actionUniverse.all fun action =>
      ListedPowers.listedSubjectTerms.expected.all fun subject =>
        [FactStatus.established, .negated, .undetermined].all fun evidence =>
          let expected :=
            if actor != npcOrgId || !independentListedPairs.contains (action, subject) then .negated
            else if subject == .standingCommitteeDecision then evidence else .established
          check actor action subject evidence == expected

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
