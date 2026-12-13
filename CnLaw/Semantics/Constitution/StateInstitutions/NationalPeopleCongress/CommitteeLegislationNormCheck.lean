-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLegislation

namespace NormSemanticsPilot.CommitteeLegislationFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CommitteeLegislation

private def lines67 := ["（一）解释宪法，监督宪法的实施；",
  "（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；",
  "（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；",
  "（四）解释法律；"]

private def firstFour (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).take 4
#guard firstFour (include_str "../../../../../corpus/constitution-history/edition-2018.txt") == lines67
#guard firstFour (include_str "../../../../../corpus/constitution-history/edition-2004.txt") == lines67

private def record (index : Nat) (edit : Norm → Norm) : Option Norm := do
  let line ← lines67[index]?
  let rs ← (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
  let [n] := rs.filter (·.quote == line) | none
  let r := edit n
  guard (r.kind == .power && r.quote == line && r.refs.isEmpty && r.scope.isEmpty &&
    r.amt.isEmpty && r.when.isEmpty)
  return r

private def actor (s : String) : Option OrgId :=
  if s == "全国人民代表大会常务委员会" then some npcscOrgId
  else if s == "全国人民代表大会" then some npcOrgId else none

open CnLaw.Semantics.Constitution in
private def interpreted (index : Nat) (edit : Norm → Norm) : Option Bool := do
  let r ← record index edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let fs : List StandingCommitteeFunction ←
    if r.what == "解释宪法，监督宪法的实施" || r.what == "监督宪法的实施，解释宪法"
    then some [.interpretConstitution,.superviseImplementation]
    else if r.what == "解释法律" then some [.interpretStatute]
    else none
  return fs.all fun f => who == npcscOrgId && f.item == index + 1

#guard interpreted 0 id == some true
#guard interpreted 3 id == some true
#guard interpreted 0 (fun r => {r with what := "监督宪法的实施，解释宪法"}) == some true
#guard interpreted 3 (fun r => {r with what := "解释宪法，监督宪法的实施"}) == some false
#guard interpreted 0 (fun r => {r with who := ""}) == none

private def second (edit : Norm → Norm) : Option Bool := do
  let r ← record 1 edit
  let who ← actor r.who
  guard (r.exc.isEmpty && r.cond.isEmpty)
  let isOther ← if r.what == "制定和修改除应当由全国人民代表大会制定的法律以外的其他法律" then some true
    else if r.what == "制定和修改应当由全国人民代表大会制定的法律" then some false else none
  return [true,false].all fun reserved => [Action.enact,.amend,.supplement].all fun a =>
    FactStatus.ofBool (who == npcscOrgId && a != .supplement && reserved != isOther) ==
      otherLaw npcscOrgId a (.ofBool reserved)

private def third (edit : Norm → Norm) : Option Bool := do
  let r ← record 2 edit
  let who ← actor r.who
  guard (r.what == "在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改" &&
    r.exc == ["不得同该法律的基本原则相抵触"])
  let requiresRecess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
    else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
  let bs := [true,false]
  return bs.all fun enacted => bs.all fun part => bs.all fun recess => bs.all fun conflict =>
    [Action.enact,.amend,.supplement].all fun a =>
      FactStatus.ofBool (who == npcscOrgId && a != .enact && enacted && part &&
        recess == requiresRecess && !conflict) ==
        npcLawChange npcscOrgId a (.ofBool enacted) (.ofBool part) (.ofBool recess) (.ofBool conflict)

#guard second id == some true
#guard second (fun r => {r with what := "制定和修改应当由全国人民代表大会制定的法律"}) == some false
#guard second (fun r => {r with who := "全国人民代表大会"}) == some false
#guard third id == some true
#guard third (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false
#guard third (fun r => {r with cond := []}) == none
#guard third (fun r => {r with exc := []}) == none
#guard npcLawChange npcscOrgId .supplement .established .established .established .undetermined == .undetermined
#guard otherLaw npcscOrgId .enact .undetermined == .undetermined

end NormSemanticsPilot.CommitteeLegislationFixtures
