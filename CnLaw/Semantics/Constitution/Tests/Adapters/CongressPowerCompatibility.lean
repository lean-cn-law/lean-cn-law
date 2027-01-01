-- @audit-tag item-addresses
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionLegislativePowers
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Syntax CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
open CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
private def powers62 : List SourceText :=
  [LegislativePowers.legislativeFunctions.reading.source,
   LegislativePowers.superviseConstitutionImplementation.reading.source,
   LegislativePowers.basicLegislationPowers.reading.source,
   selectionItem4Review.source,
   selectionItem5Review.source,
   selectionItem6Review.source,
   selectionItem7Review.source,
   selectionItem8Review.source,
   selectionItem9Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem10Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem11Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem12Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem13Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem14Review.source,
   CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionListedPowers.listedItem15Review.source,
   ListedPowers.residualPowerScope.reading.source]

-- Use the actual edition-specific location of each registered native
-- review, not a positional lookup in the retired filtered Data table.
private def reviewedSelectionRows : Option (List (List Personnel.Power)) := do
  let plan ← selectionPlanAt? .amended2018
  selectionReviews.mapM fun review => do
    let .enumerationAt address _ _ _ := review.review.scope | none
    plan.atAddress address

private def actualSelection (office : Personnel.Office) : Option Personnel.Power := do
  let rows ← reviewedSelectionRows
  let [power] := rows.flatten.filter (·.office == office) | none
  return power

private def actualRemoval (office : Personnel.Office) : Option Personnel.Power := do
  let selected ← removalAt? .amended2018
  let [power] := selected.rows.flatten.filter (·.office == office) | none
  return power

#guard (selectionReviews ++ removalReviews).all fun review => review.describe.isSome
#guard removalIntroductionReview.describe.isSome

#guard reviewedSelectionRows.any fun rows =>
  rows[3]? == some [⟨npcOrgId,.elect,.supervisionDirector,none⟩]
#guard actualRemoval .supervisionDirector == some ⟨npcOrgId,.remove,.supervisionDirector,none⟩
#guard reviewedSelectionRows.any fun rows => rows[4]?.any fun row =>
  !row.contains ⟨npcOrgId,.elect,.supervisionDirector,none⟩
#guard reviewedSelectionRows.any fun rows =>
  rows[1]?.map List.length == some 7 && rows[2]?.map List.length == some 2

-- 独立抽取核对 2018 年的职权清单。实际表决和任免另需个案证据。
private def extracted62 := CnLawNational.N.Constitution.S001.i_134.rules
#guard extracted62.map (·.quote) == powers62.map (·.quotation)
#guard extracted62.all fun record => record.kind == .power && record.who == "全国人民代表大会"
#guard reviewedSelectionRows.any fun rows =>
  rows.length == 6 && ((extracted62.drop 3).take 6).length == rows.length &&
    (rows.zip ((extracted62.drop 3).take 6)).all fun (expected, record) =>
      Personnel.decodeSelectionRecord record.what == some expected

-- Each provision keeps its own authority conditions. Evidence for the premier's
-- nomination does not satisfy the president's or the CMC chair's route.
#guard (actualSelection .premier).map (fun power => power.nominationEvidence
  (fun source => if source == .premier then .established else .undetermined)) == some .undetermined
#guard (actualSelection .vicePremier).map (fun power => power.nominationEvidence
  (fun source => if source == .premier then .established else .undetermined)) == some .established
#guard (actualSelection .militaryMember).map (fun power => power.nominationEvidence
  (fun source => if source == .premier then .established else .undetermined)) == some .undetermined

-- 保持公开机关接口，并与正式树的当版主体核对。
#guard Congress.Function.electSupervisionDirector.holder == some npcOrgId
-- 保留旧签名和定义等价性，生产调用经新入口读取同一条文模型。
set_option linter.deprecated false in
example : Personnel.selection = Personnel.selectionForOffice := rfl

set_option linter.deprecated false in
example : Personnel.removal = Personnel.removalForOffice := rfl

set_option linter.deprecated false in
example : LegislativePowers.holder = LegislativePowers.legislativePowerHolder := rfl
