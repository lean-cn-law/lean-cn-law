import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 地方政府与本级人大每届任期相同 -/
namespace CnLaw.Semantics.Constitution.LocalExecutiveTerm
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.CongressTerm
open CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw.Syntax.Terminology (readAt)
open CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw.Semantics.Constitution.StateCouncilTerm

formalized_article article106
  retained_from .enacted1982
  source 106
  where

  | S correspondingTerm source "1"  -- AI 层级原文：句子｜地方各级人民政府每届任期同本级人民代表大会每届任期相同。
    | NOUN  -- AI 层级原文：名词短语｜地方各级人民政府每届任期
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm as government =>
            { explanation := "地方政府任期，不是个人任职年限。" }
      | DET "每届" => model eachGov := termLength.eachTerm => { explanation := "逐届比较。" }
      | NOUN "任期" =>
          use_term termLength.tenureTerm as govTerm =>
            { explanation := "比较年数，不推定起止日在同一天。" }
    | VERB  -- AI 层级原文：动词短语｜同本级人民代表大会每届任期相同
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同本级人民代表大会每届任期
        | ADP "同", { explanation := "引出比较基准。", value := .term correspondingTerm.peer }
        | NOUN  -- AI 层级原文：名词短语｜本级人民代表大会每届任期
          | NOUN "本级" => model peer := executiveHeads.same => { explanation := "不能跨级借用任期。" }
          | NOUN "人民代表大会" =>
              model congress := ordinaryLocal.congress =>
                { explanation := "沿用本级人大当版任期。" }
          | DET "每届" => model eachBody := termLength.eachTerm => { explanation := "不涉及连任届数。" }
          | NOUN "任期" => use_term termLength.tenureTerm as bodyTerm => { explanation := "依第九十八条当版确定。" }
      | ADJ "相同" => model equalYears := duration.equality => { explanation := "以当版任期年数为准，不写死五年。" }
      , { formalization := fun node =>
          model root_field comparison :=
            (correspondingTerm.government, correspondingTerm.eachGov, correspondingTerm.govTerm,
              correspondingTerm.peer, correspondingTerm.congress, correspondingTerm.eachBody,
              correspondingTerm.bodyTerm) =>
          model agreesWithTerm :=
            (fun edition (organ : CnLaw.Objects.ObjectRef) (area : ObjectId) districts (years : Nat) =>
              match correspondingTerm.comparison with
              | (government, _, _, _, congress, _, _) =>
                if organ != government then none else
                match [ readAt edition originalFive.modelAt (·.termFor congress area districts),
                  readAt edition originalThree.modelAt (·.termFor congress area districts),
                  readAt edition revisedFive.modelAt (·.termFor congress area districts),
                  readAt edition revisedThree.modelAt (·.termFor congress area districts),
                  readAt edition uniformTerm.modelAt (·.termFor congress) ].filterMap id with
                | [(_, _, count, _)] => some (correspondingTerm.equalYears years count)
                | _ => none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalExecutiveTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«106-LocalExecutiveTerm»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalExecutiveTerm
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalInstitutions
#guard
  let rows := article106.reviewProjection.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_228.rules.map (·.kind) == [.other] &&
    rows.all fun r => String.join r.tree.tokens == String.join (i_228.rules.map (·.quote))
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  let query := fun e => correspondingTerm.agreesWithTerm e ordinaryLocal.government
  let city := divisionOutline.kindCity
  dates.all (fun e => query e city (some true) 5 == some true) &&
    dates.map (fun e => query e city none 5) == [none, none, some true, some true, some true, some true] &&
    dates.map (fun e => query e divisionOutline.kindCounty none 3) ==
      [some true, some true, some false, some false, some false, some false] &&
    dates.map (fun e => query e divisionOutline.kindTownship none 5) ==
      [some false, some false, some false, some false, some true, some true] &&
    query .enacted1982 city (some false) 3 == some true &&
    correspondingTerm.agreesWithTerm .amended2018 ordinaryLocal.congress city (some true) 5 == none

-- Preserve both comparison endpoints independently of the dated answer.
example : correspondingTerm.model.expected.comparison = correspondingTerm.comparison := rfl

-- A hypothetical comparison on the source sentence never changes the default.
open CnLaw.Semantics.Constitution.LocalCongressTerms
private def fixedFive :=
  (originalFive.retainedBinding .enacted1982).get (by decide +kernel)
private def question : Terminology.QueryContext originalFive.model.Shape (Option Bool) Nat Nat :=
  ⟨fixedFive.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun rule _ district => (rule.termFor ordinaryLocal.congress divisionOutline.kindCity district).map
      (·.2.2.1)⟩
private def changed : Terminology.Candidate originalFive.model.Shape :=
  ⟨fixedFive.inherited.term, `different, fun _ =>
    { fixedFive.model.expected with termFor := fun body area district =>
        (originalFive.termFor body area district).map fun (a,b,_,d) => (a,b,4,d) }⟩

#guard
  let ask := fun day known choice =>
    fixedFive.queryUseAt question article98.sourceWindow TemporalValidity.dateClock day known choice
  ask 19821204 (some true) none == some 5 &&
    ask 19821204 (some true) (some ⟨changed, by
      refine ⟨19821204, some true, rfl, by decide +kernel, by decide +kernel, ?_⟩
      change (5 : Nat) ≠ 4
      decide⟩) == some 4 &&
    ask 19821204 none none == none &&
    ask 20180311 (some true) none == none &&
    ask 19821204 (some true) none == some 5
CNLAW-END-TESTS -/
