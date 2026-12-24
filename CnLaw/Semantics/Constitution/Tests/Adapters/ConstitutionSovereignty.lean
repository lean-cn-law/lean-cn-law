-- @audit-support
import CnLawNormVerify.CheckedAspect
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-! Preserve the four reviewed extraction checks on the compiled sentences.
These partial correspondences do not turn the definition into a grant of
authority or the two conditions into an individual right. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
open CnLawNormVerify
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans

open CnLawNormVerify.CheckedAspect
export CnLawNormVerify.CheckedAspect (regressions checkedEvidence describe)

private def first := popularSovereigntyHistory.ruleAt ⟨.amended2018, by decide⟩
private def second := powerOrgansHistory.ruleAt ⟨.amended2018, by decide⟩
private def third := publicManagementHistory.ruleAt ⟨.amended2018, by decide⟩

def holder : Aspect first ObjectId where
  select m := if m.state == stateNature.subject && m.quantifier == .universal &&
      m.power.key == "cn.constitution.allPower" && m.holder.key == "cn.constitution.people"
    then [m.relation] else []
  mapping := { entries := [(String.join (popularSovereignty.components.dropLast.map (·.text)),
    [⟨"cn.constitution.art2.belongsToPeople"⟩])] }
  compare mapping :=
    { relation := .purpose, actor := "中华人民共和国",
      decode := fun text => mapping.decode ("中华人民共和国的" ++ text) }

def organs : Aspect second ObjectRef where
  select m :=
    if m.actor == first.expected.holder && powerOrgans.statePower.key == "cn.constitution.statePower" &&
        powerOrgans.levelQuantifier == .universal &&
        m.exercise.actor == m.actor && m.exercise.action == powerOrgans.action &&
        m.exercise.target == powerOrgans.statePower && m.exercise.channels == [powerOrgans.npc, powerOrgans.localCongress] &&
        powerOrgans.identificationOf == (.definition, stateNature.subject, powerOrgans.statePower, [powerOrgans.npc, powerOrgans.localCongress])
    then m.exercise.channels else []
  mapping := { entries := [("全国人民代表大会",[.object npcOrgId]),
    ("地方各级人民代表大会",[.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩])] }
  compare mapping :=
    { relation := .authority, focus := .subject "行使国家权力", auditModelOmissions := true,
      decode := decodeCoveredClauses "和" mapping.decode }

def exercise : Aspect second (ObjectRef × ObjectId) where
  select m := (organs.select m).filterMap fun ref => do
    let link ← m.exercise.via? ref
    guard (link.participants true == first.expected.holder && link.participants false == powerOrgans.statePower)
    return (ref, link.property)
  mapping := { entries := [(String.join (powerOrgans.components.dropLast.map (·.text)),
                 [(.object npcOrgId, ⟨"cn.constitution.art2.exerciseStatePower"⟩),
                  (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩, ⟨"cn.constitution.art2.exerciseStatePower"⟩)])]
               termsPresent := by simp; decide }
  compare _ :=
    { relation := .authority, focus := .subject "行使国家权力", auditModelOmissions := true,
      decode := fun text => do
        let refs ← (organs.compare organs.mapping).decode text
        return refs.map fun ref => (ref, powerOrgans.action) }

def matters : Aspect third (ObjectId × ObjectId) where
  select m :=
    if m.management.effect.1 == .right && m.management.effect.2.1 == m.actor &&
        m.management.effect.2.2.map (fun step => (step.1, step.2.1)) ==
          [m.stateAffairs, m.economyCulture, m.socialAffairs].map (m.action, ·) &&
        m.actor == first.expected.holder && m.action.key == "cn.constitution.art2.managePublicAffairs" &&
        publicManagement.manageEconomy == m.action && publicManagement.manageSociety == m.action &&
        publicManagement.legalBasis.key == "cn.constitution.art2.legalBasis" &&
        publicManagement.channels.key == "cn.constitution.channelsAndForms" &&
        m.management.activeStatus (.established, fun _ => .established) == .established &&
        [publicManagement.legalBasis, publicManagement.channels].all (fun required =>
          m.management.activeStatus (.established,
            fun key => if key == required then .negated else .established) == .negated)
    then [m.stateAffairs, m.economyCulture, m.socialAffairs].map (m.action, ·) else []
  mapping := { entries := [(String.join (publicManagement.components.dropLast.map (·.text)),
                 [(publicManagement.action, ⟨"cn.constitution.stateAffairs"⟩),
                  (publicManagement.action, ⟨"cn.constitution.economyCultureAffairs"⟩),
                  (publicManagement.action, ⟨"cn.constitution.socialAffairs"⟩)])]
               termsPresent := by simp; decide }
  compare mapping :=
    { relation := .right, actor := "人民", prerequisites := ["依照法律规定"], auditModelOmissions := true,
      decode := fun text => mapping.decode ("人民" ++ text) }

-- Changing only the supplied rule must change the audit outcome.
#guard
  let source := third.expected
  let weakened := { source.management with
    applies := fun (scope, observe) => scope.and (observe publicManagement.channels) }
  !(matters.select source).isEmpty &&
    (matters.select { source with management := weakened }).isEmpty

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
