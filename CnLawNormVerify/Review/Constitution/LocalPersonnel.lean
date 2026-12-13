import CnLawNormVerify.Adapter
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Personnel

/-! 第101条真实 Norm 与独立模型的明列职务及批准程序对照。 -/
namespace CnLawNormVerify.Review.Constitution.LocalPersonnel
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans.Personnel
open NormSemanticsPilot (lookup)

private def ordinaryFields (r : Norm) : Bool :=
  r.exc.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty

private def compareGovernment (r : Norm) : Option Bool := do
  guard (ordinaryFields r && r.cond.isEmpty)
  let leading := governmentActionPhrase
  guard (r.what.startsWith leading)
  let lists ← ((r.what.drop leading.length).toString.splitOn "、").mapM governmentPair
  return r.kind == .power && r.who == localCongressPhrase &&
    decide (lists.flatten.Perm governmentOfficeBinding.expected)

private def compareJudicial (r : Norm) : Option Bool := do
  guard (ordinaryFields r && r.cond.isEmpty)
  let leading := judicialActionPhrase
  guard (r.what.startsWith leading)
  let tokens := ((r.what.drop leading.length).toString.replace "和" "、").splitOn "、"
  let agrees ← CnLawNormVerify.compareEnumeration tokens judicialOffice judicialOfficeBinding.expected
  return r.kind == .power && r.who == countyOrHigherCongressPhrase && agrees

private def compareApproval (r : Norm) : Option Bool := do
  guard (ordinaryFields r)
  guard (r.cond == [approvalTriggerPhrase])
  let stages ← approvalStagesForPhrase r.what
  return r.kind == .procedure && r.who == countyOrHigherCongressPhrase &&
    decide (stages.Perm (procuratorApprovalBinding.expected .procuratorGeneral .elect)) &&
    decide (stages.Perm (procuratorApprovalBinding.expected .procuratorGeneral .remove))

def localPersonnelRegressions (snapshot : CnLawNormVerify.Snapshot)
    (edition2004 edition2018 : String) : List Bool :=
  let rows (p : LawSource.Provision) := (lookup p snapshot).decode some
  let government (edit : Norm → Norm) : Option Bool := do
    let [r] ← rows governmentOfficeBinding.provision | none
    compareGovernment (edit r)
  let judicial (edit : Norm → Norm) : Option Bool := do
    let [r,_] ← rows judicialOfficeBinding.provision | none
    compareJudicial (edit r)
  let approval (edit : Norm → Norm) : Option Bool := do
    let [_,r] ← rows procuratorApprovalBinding.provision | none
    compareApproval (edit r)
  let articleLines (text : String) := (text.splitOn "\n").dropWhile (!·.startsWith "第一百零一条")
  let quotes (p : LawSource.Provision) := (rows p).map (fun rs => String.join (rs.map Norm.quote))
  [government id == some true,
   government (fun r => {r with what := r.what.replace "省长和副省长、市长和副市长" "市长和副市长、省长和副省长"}) == some true,
   government (fun r => {r with what := r.what.replace "、镇长和副镇长" ""}) == some false,
   government (fun r => {r with who := "全国人民代表大会"}) == some false,
   judicial id == some true,
   judicial (fun r => {r with what := r.what.replace "本级监察委员会主任、" ""}) == some false,
   judicial (fun r => {r with what := r.what.replace "本级人民法院院长" "本级监察委员会主任"}) == some false,
   judicial (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   judicial (fun r => {r with scope := "其他机关"}) == none,
   judicial (fun r => {r with what := r.what.replace "本级人民法院院长" "本级人民法院副院长"}) == none,
   approval id == some true,
   approval (fun r => {r with what := r.what.replace "该级人民代表大会常务委员会批准" ""}) == some false,
   approval (fun r => {r with cond := []}) == none,
   quotes governmentOfficeBinding.provision == some governmentOfficeBinding.quotation,
   quotes judicialOfficeBinding.provision == some judicialOfficeBinding.quotation,
   ((articleLines edition2018).head?).map (fun s => (s.drop "第一百零一条　".length).toString) == some governmentOfficeBinding.quotation,
   (articleLines edition2018)[1]? == some judicialOfficeBinding.quotation,
   ((articleLines edition2004).head?).map (fun s => (s.drop "第一百零一条 ".length).toString) == some historicGovernmentOfficeBinding.quotation,
   (articleLines edition2004)[1]? == some historicJudicialOfficeBinding.quotation,
   (lookup historicJudicialOfficeBinding.provision snapshot).decode some == none,
   (lookup judicialOfficeBinding.provision {snapshot with items := []}).decode some == none,
   judicialAuthority .amended2018 .procuratorGeneral .elect none .established .established == .undetermined,
   approvalEvidence .procuratorGeneral .elect (fun _ => .undetermined) == .undetermined]
end CnLawNormVerify.Review.Constitution.LocalPersonnel
