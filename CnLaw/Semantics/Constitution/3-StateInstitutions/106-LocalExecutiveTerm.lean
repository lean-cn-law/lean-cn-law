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
open CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw.Semantics.Constitution.StateCouncilTerm

formalized_article article106
  retained_from .enacted1982
  source 106
  where

  -- AI 层级原文：句子｜地方各级人民政府每届任期同本级人民代表大会每届任期相同。
  | S correspondingTerm source "1"
    -- AI 层级原文：名词短语｜地方各级人民政府每届任期
    | NOUN
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm =>
            model government := ordinaryLocal.government =>
              { explanation := "地方政府任期，不是个人任职年限。" }
      | DET "每届" =>
          model eachGov := termLength.eachTerm =>
            { explanation := "逐届比较。" }
      | NOUN "任期" =>
          use_term termLength.tenureTerm as govTerm =>
            { explanation := "比较年数，不推定起止日在同一天。" }
    -- AI 层级原文：动词短语｜同本级人民代表大会每届任期相同
    | VERB
      -- AI 层级原文：介词短语·修饰｜同本级人民代表大会每届任期
      | ADP .adjunction
        | ADP "同", { explanation := "引出比较基准。", value := .term correspondingTerm.peer }
        -- AI 层级原文：名词短语｜本级人民代表大会每届任期
        | NOUN
          | NOUN "本级" =>
              model peer := executiveHeads.same =>
                { explanation := "不能跨级借用任期。" }
          | NOUN "人民代表大会" =>
              model congress := ordinaryLocal.congress =>
                { explanation := "沿用本级人大当版任期。" }
          | DET "每届" =>
              model eachBody := termLength.eachTerm =>
                { explanation := "不涉及连任届数。" }
          | NOUN "任期" =>
              use_term termLength.tenureTerm as bodyTerm =>
                { explanation := "依第九十八条当版确定。" }
      | ADJ "相同" =>
          model equalYears := duration.equality =>
            { explanation := "以当版任期年数为准，不写死五年。" }
      , { formalization := fun node =>
          model root_field comparison :=
            (correspondingTerm.government, correspondingTerm.eachGov, correspondingTerm.govTerm,
              correspondingTerm.peer, correspondingTerm.congress, correspondingTerm.eachBody,
              correspondingTerm.bodyTerm) =>
          model agreesWithTerm :=
            (fun edition (organ : CnLaw.Organization.OrgType) (area : ObjectId) districts (years : Nat) =>
              if organ != correspondingTerm.government then none else
              match [ (originalFive.modelAt edition).bind (fun _ =>
                        originalFive.termFor correspondingTerm.congress area districts),
                      (originalThree.modelAt edition).bind (fun _ =>
                        originalThree.termFor correspondingTerm.congress area districts),
                      (revisedFive.modelAt edition).bind (fun _ =>
                        revisedFive.termFor correspondingTerm.congress area districts),
                      (revisedThree.modelAt edition).bind (fun _ =>
                        revisedThree.termFor correspondingTerm.congress area districts),
                      (uniformTerm.modelAt edition).bind (fun _ =>
                        uniformTerm.termFor correspondingTerm.congress) ].filterMap id with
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
CNLAW-END-TESTS -/
