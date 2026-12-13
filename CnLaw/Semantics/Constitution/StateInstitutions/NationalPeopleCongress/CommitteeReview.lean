import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitutional.Legislation.Conflict

/-! 第67条第5、7、8项在2004及2018年修正文本中保留。 -/
namespace CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.ListedPowers CnLaw.Semantics.Legislation

/-! ## 形式化模型 -/

/-- 各项事实须对应同一份计划或预算调整方案。实际审查、批准及其法律效果另行核验。 -/
def adjustment (actor : OrgId) (action : Action) (subject : Subject)
    (recess duringExecution necessary partialChange : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (actor == npcscOrgId && (action == .examine || action == .approve) &&
    (subject == .developmentPlan || subject == .stateBudget)), recess, duringExecution, necessary, partialChange]

inductive Issuer where
  | stateCouncil | provincialLevelStatePowerOrgan | other
  deriving DecidableEq, Repr

inductive Instrument where
  | regulation (kind : Kind) | decision | order | resolution
  deriving DecidableEq, Repr

/-- 第67条第7、8项分别限定制定机关与文件类型。省级国家权力机关包括省、自治区、直辖市的国家权力机关。 -/
def grounds : Issuer → Instrument → List Kind
  | .stateCouncil, .regulation .administrativeRegulation
  | .stateCouncil, .decision | .stateCouncil, .order => [.constitution,.law]
  | .provincialLevelStatePowerOrgan, .regulation .localRegulation
  | .provincialLevelStatePowerOrgan, .resolution => [.constitution,.law,.administrativeRegulation]
  | _, _ => []

/-- 抵触证据须关联同一文件与相应类别的适用上位法；任一项抵触成立即可满足该项事由。 -/
def revocation (actor : OrgId) (issuer : Issuer) (instrument : Instrument)
    (conflict : Kind → FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId)).and
    ((grounds issuer instrument).foldl (fun found k => found.or (conflict k)) .negated)


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation
open CnLaw.Semantics.Constitution.CommitteeReview
open CnLaw.Semantics.Constitution
open NormSemanticsPilot (lookup)
-- An independently evaluated OR over every admissible comparator, with
-- inapplicable ranks set to established to expose accidental rank leakage.

def committeeReviewNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let fifth := "（五）在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案；"
  let seventh := "（七）撤销国务院制定的同宪法、法律相抵触的行政法规、决定和命令；"
  let eighth := "（八）撤销省、自治区、直辖市国家权力机关制定的同宪法、法律和行政法规相抵触的地方性法规和决议；"
  let anchored (text : String) :=
    let ss := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十七条")).drop 1).takeWhile
      (!·.startsWith "第六十八条")
    ss[4]? == some fifth && ss[6]? == some seventh && ss[7]? == some eighth
  let readRow (quote : String) (edit : Norm → Norm) : Option Norm := do
    let rs ← (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode some
    let [n] := rs.filter (·.quote == quote) | none
    let r := edit n
    guard (r.quote == quote && r.kind == .power && r.who == "全国人民代表大会常务委员会" &&
      r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.exc.isEmpty)
    return r
  let adjustmentAgrees (edit : Norm → Norm) : Option Bool := do
    let r ← readRow fifth edit
    guard (r.what == "在全国人民代表大会闭会期间，审查和批准国民经济和社会发展计划、国家预算在执行过程中所必须作的部分调整方案")
    let recess ← if r.cond == ["在全国人民代表大会闭会期间"] then some true
      else if r.cond == ["在全国人民代表大会开会期间"] then some false else none
    let bs := [true,false]
    return bs.all fun closed => bs.all fun executing => bs.all fun necessary => bs.all fun part =>
      [ListedPowers.Action.examine,.approve].all fun a =>
        [ListedPowers.Subject.developmentPlan,.stateBudget].all fun s =>
          adjustment npcscOrgId a s (.ofBool closed) (.ofBool executing) (.ofBool necessary) (.ofBool part) ==
          .ofBool (closed == recess && executing && necessary && part)
  let parseKind : String → Option Kind
    | "宪法" => some .constitution
    | "法律" => some .law
    | "行政法规" => some .administrativeRegulation
    | _ => none
  let parseInstrument : String → Option CommitteeReview.Instrument
    | "行政法规" => some (.regulation .administrativeRegulation)
    | "地方性法规" => some (.regulation .localRegulation)
    | "决定" => some .decision
    | "命令" => some .order
    | "决议" => some .resolution
    | _ => none
  let enumWords (s : String) := (s.replace "和" "、").splitOn "、"
  let revokeAgrees (quote : String) (expectedIssuer : Issuer) (edit : Norm → Norm) : Option Bool := do
    let r ← readRow quote edit
    guard r.cond.isEmpty
    let [first, rest] := r.what.splitOn "制定的同" | none
    let issuer ← if first == "撤销国务院" then some Issuer.stateCouncil
      else if first == "撤销省、自治区、直辖市国家权力机关" then some .provincialLevelStatePowerOrgan else none
    let [standards, objects] := rest.splitOn "相抵触的" | none
    let ks ← (enumWords standards).mapM parseKind
    let os ← (enumWords objects).mapM parseInstrument
    guard (ks.Nodup && os.Nodup)
    return issuer == expectedIssuer && [CommitteeReview.Instrument.regulation .administrativeRegulation,
      .regulation .localRegulation,.decision,.order,.resolution].all fun o =>
        decide ((if os.contains o then ks else []).Perm (grounds issuer o))
  let statuses := [FactStatus.established,.negated,.undetermined]
  [anchored edition_2004,
   anchored edition_2018,
   adjustmentAgrees id == some true,
   adjustmentAgrees (fun r => {r with cond := []}) == none,
   adjustmentAgrees (fun r => {r with who := "全国人民代表大会"}) == none,
   adjustment npcOrgId .approve .stateBudget .established .established .established .established == .negated,
   adjustment npcscOrgId .change .stateBudget .established .established .established .established == .negated,
   adjustmentAgrees (fun r => {r with cond := ["在全国人民代表大会开会期间"]}) == some false,
   ["在执行过程中","必须","部分"].all fun word => adjustmentAgrees (fun r => {r with what := r.what.replace word ""}) == none,
   adjustment npcscOrgId .approve .budgetExecutionReport .established .established .established .established == .negated,
   adjustment npcscOrgId .approve .stateBudget .established .established .undetermined .established == .undetermined,
   revokeAgrees seventh .stateCouncil id == some true,
   revokeAgrees eighth .provincialLevelStatePowerOrgan id == some true,
   revokeAgrees seventh .stateCouncil (fun r => {r with what := r.what.replace "宪法、法律" "法律和宪法"}) == some true,
   revokeAgrees seventh .stateCouncil (fun r => {r with what := r.what.replace "宪法、法律" "宪法、法律和行政法规"}) == some false,
   revokeAgrees eighth .provincialLevelStatePowerOrgan (fun r => {r with what := r.what.replace "和决议" "和决定"}) == some false,
   revokeAgrees eighth .provincialLevelStatePowerOrgan (fun r => {r with what := r.what.replace "省、自治区、直辖市国家权力机关" "国务院"}) == some false,
   revocation npcscOrgId .stateCouncil .order (fun _ => .undetermined) == .undetermined,
   revocation npcscOrgId .provincialLevelStatePowerOrgan .resolution (fun k => if k == .administrativeRegulation then .established else .undetermined) == .established,
   revocation npcscOrgId .stateCouncil .order (fun k => if k == .administrativeRegulation then .established else .negated) == .negated,
   statuses.all fun c => statuses.all fun l => statuses.all fun a => let evidence := fun (k : Kind) => match k with   | .constitution => c | .law => l | .administrativeRegulation => a | _ => .established
     revocation npcscOrgId .stateCouncil .decision evidence == c.or l &&   revocation npcscOrgId .provincialLevelStatePowerOrgan .resolution evidence == (c.or l).or a,
   revocation npcOrgId .stateCouncil .order (fun _ => .established) == .negated]

end CnLaw.Semantics.Constitution.CommitteeReview
