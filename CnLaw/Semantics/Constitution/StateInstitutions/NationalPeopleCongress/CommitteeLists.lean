import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 2004及2018年宪法第65条末款与第67条第6项。前者列举机关类别，后者列举受监督的具体机关，两处范围不同。 -/
namespace CnLaw.Semantics.Constitution.CommitteeLists

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Edition where | amended2004 | amended2018 deriving DecidableEq, Repr
inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr
inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

def incompatibleOffices : Edition → List OfficeClass
  | .amended2004 => [.administration, .adjudication, .prosecution]
  | .amended2018 => [.administration, .supervision, .adjudication, .prosecution]

/-- 常委会成员身份和在相应机关任职须属于同一人在同一时间的事实；此处仅核验第65条明文规定的兼职限制。 -/
def expressIncompatibility (edition : Edition) (office : Option OfficeClass)
    (member holdsOffice : FactStatus) : FactStatus :=
  let listed := match office with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool ((incompatibleOffices edition).contains k)
  member.and (holdsOffice.and listed)

def oversightTargets : Edition → List OversightTarget
  | .amended2004 => [.stateCouncil, .militaryCommission, .supremeCourt, .supremeProcuratorate]
  | .amended2018 => [.stateCouncil, .militaryCommission, .supervisionCommission, .supremeCourt,
      .supremeProcuratorate]

def hasListedOversight (edition : Edition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.CommitteeLists
open CnLaw.Semantics.OrganizationAuthority
open NormSemanticsPilot (lookup)
-- Read only between neighboring article headings; both paragraphs are compared
-- against the model lists without substituting the 2018 Norm for a historical one.
-- Control for the neighboring provision retained between the two editions.
-- Normalize only the separator following the article number.

def committeeListsNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2004 edition_2018 : String) : List Bool :=
  let readOffice : String → Option OfficeClass
    | "国家行政机关" => some .administration
    | "监察机关" => some .supervision
    | "审判机关" => some .adjudication
    | "检察机关" => some .prosecution
    | _ => none
  let readTarget : String → Option OversightTarget
    | "国务院" => some .stateCouncil
    | "中央军事委员会" => some .militaryCommission
    | "国家监察委员会" => some .supervisionCommission
    | "最高人民法院" => some .supremeCourt
    | "最高人民检察院" => some .supremeProcuratorate
    | _ => none
  let items {α : Type} (pre post s : String) (read : String → Option α) : Option (List α) := do
    guard (s.startsWith pre && s.endsWith post)
    let body := ((s.dropPrefix pre).dropSuffix post).toString
    ((body.replace "和" "、").splitOn "、").mapM read
  let offices (s : String) := items "不得担任" "的职务" s readOffice
  let targets (s : String) := items "监督" "的工作" s readTarget
  let same {α : Type} [DecidableEq α] (a b : List α) := decide (a.Perm b)
  let clean (r : Norm) := r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty
  let compare65 (edit : Norm → Norm) : Option Bool :=
    (lookup ⟨constitution.law, constitution.edition, ⟨65,0⟩, "8"⟩ constitution).decode fun rs => do
      let [original] := rs | none
      let r := edit original
      guard (clean r && r.kind == .prohibition)
      let xs ← offices r.what
      guard (r.who == "全国人民代表大会常务委员会的组成人员" || r.who == "全国人民代表大会代表")
      return r.who == "全国人民代表大会常务委员会的组成人员" && same xs (incompatibleOffices .amended2018)
  let compare67 (edit : Norm → Norm) : Option Bool :=
    (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode fun rs => do
      let [original] := rs.filter (fun r => r.quote.startsWith "（六）") | none
      let r := edit original
      guard (r.kind == .power && r.who == "全国人民代表大会常务委员会" && clean r)
      return same (← targets r.what) (oversightTargets .amended2018)
  let historical (edition : Edition) (text : String) : Option Bool := do
    let lines := text.splitOn "\n"
    let articleBody := fun (start stop : String) =>
      ((lines.dropWhile (!·.startsWith start)).drop 1).takeWhile (!·.startsWith stop)
    let [a] := (articleBody "第六十五条" "第六十六条").filter (·.startsWith "全国人民代表大会常务委员会的组成人员不得") | none
    let [b] := (articleBody "第六十七条" "第六十八条").filter (·.startsWith "（六）") | none
    let xs ← offices ((a.dropPrefix "全国人民代表大会常务委员会的组成人员").dropSuffix "。").toString
    let ys ← targets ((b.dropPrefix "（六）").dropSuffix "；").toString
    return same xs (incompatibleOffices edition) && same ys (oversightTargets edition)
  let oldText := edition_2004
  let newText := edition_2018
  let termParagraphs (text : String) : List String :=
    let lines := (text.splitOn "\n").dropWhile (!·.startsWith "第六十六条")
    (lines.takeWhile (!·.startsWith "第六十七条")).map fun s =>
      ((s.dropPrefix "第六十六条").dropPrefix "　").toString.trimAscii.toString
  let termText := ["全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。",
    "委员长、副委员长连续任职不得超过两届。"]
  [compare65 id == some true,
   compare65 (fun r => {r with who := "全国人民代表大会代表"}) == some false,
   compare65 (fun r => {r with what := r.what.replace "监察机关、" ""}) == some false,
   compare65 (fun r => {r with what := r.what.replace "监察机关、审判机关" "审判机关、监察机关"}) == some true,
   compare65 (fun r => {r with what := r.what.replace "监察机关" "某机关"}) == none,
   expressIncompatibility .amended2018 (some .supervision) .established .undetermined == .undetermined,
   expressIncompatibility .amended2004 (some .supervision) .established .established == .negated,
   compare67 id == some true,
   compare67 (fun r => {r with what := r.what.replace "国家监察委员会、" ""}) == some false,
   hasListedOversight .amended2018 npcOrgId .supervisionCommission == false,
   termParagraphs oldText == termText,
   termParagraphs newText == termText,
   termParagraphs (oldText.replace "委员长、副委员长连续任职" "委员长连续任职") != termText,
   historical .amended2004 oldText == some true,
   historical .amended2018 newText == some true,
   historical .amended2018 oldText == some false,
   historical .amended2004 newText == some false,
   lookup ⟨constitution.law, "2004-03-14", ⟨65,0⟩, "8"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.CommitteeLists
