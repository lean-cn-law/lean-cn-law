import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大每届任期的三段沿革 -/
namespace CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article98
  retained_from .enacted1982
  source 98
  where
  | S originalFive source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。" }) retained_from .enacted1982 through .amended1988
    -- AI 层级原文：句子｜省、直辖市、设区的市的人民代表大会每届任期五年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会每届
      | NOUN  -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、直辖市、设区的市的
          | NOUN  -- AI 层级原文：名词短语｜省、直辖市、设区的市
            | NOUN "省" =>
                model province : ObjectId := ordinaryLocal.province =>
                  { explanation := "本项按省类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "直辖市" .conj =>
                use_term divisionOutline.municipalityTerm =>
                  model municipality : ObjectId := ordinaryLocal.municipality =>
                    { explanation := "本项按直辖市类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜设区的市
              | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜设区的
                | VERB "设" => model partition := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                | NOUN "区" .obj => model districts := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                | PART "的", { explanation := "只修饰本项的市。" }
              | NOUN "市" =>
                  model city : ObjectId := divisionOutline.kindCity =>
                    { explanation := "保留设区条件，不从市名推断级别。" }
          | PART "的", { explanation := "限定本句所列的人大。" }
        | NOUN "人民代表大会" => model body := ordinaryLocal.congress => { explanation := "由本句所列地方范围限定。" }
      | DET "每届" .det => model eachTerm := termLength.eachTerm => { explanation := "逐届适用，不据此限制连任次数。" }
    | NOUN as termMeasure : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期五年
      | NOUN "任期" => use_term termLength.tenureTerm as duration => { explanation := "沿用任期概念，年数由本句确定。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜五年
        | NUM "五" .nummod => model years : Nat := 5 => { explanation := "本句所定年数。" }
        | NOUN "年" => model year := termLength.year => { explanation := "按年计。" }
    | PUNCT "。"

  | S originalThree source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。" }) retained_from .enacted1982 through .amended1988
    -- AI 层级原文：句子｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届
      | NOUN  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县、不设区的市、市辖区、乡、民族乡、镇的
          | NOUN  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇
            | NOUN "县" =>
                model county : ObjectId := ordinaryLocal.county =>
                  { explanation := "本项按县类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜不设区的市
              | VERB .adjunction .acl .not .all  -- AI 层级原文：动词短语·修饰｜不设区的
                | ADV "不", { explanation := "只否定设区，不否定选举。" }
                | VERB "设" => model partition := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                | NOUN "区" .obj => model districts := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                | PART "的", { explanation := "只修饰本项的市。" }
              | NOUN "市" =>
                  model city : ObjectId := divisionOutline.kindCity =>
                    { explanation := "保留设区条件，不从市名推断级别。" }
            | PUNCT "、"
            | NOUN "市辖区" .conj =>
                model district : ObjectId := ordinaryLocal.district =>
                  { explanation := "本项按市辖区类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "乡" .conj =>
                model township : ObjectId := ordinaryLocal.township =>
                  { explanation := "本项按乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm =>
                  model ethnicTownship : ObjectId := ordinaryLocal.ethnicTownship =>
                    { explanation := "本项按民族乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "镇" .conj =>
                model town : ObjectId := ordinaryLocal.town =>
                  { explanation := "本项按镇类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。" }
        | NOUN "人民代表大会" => model body := ordinaryLocal.congress => { explanation := "由本句所列地方范围限定。" }
      | DET "每届" .det => model eachTerm := termLength.eachTerm => { explanation := "逐届适用，不据此限制连任次数。" }
    | NOUN as termMeasure : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期三年
      | NOUN "任期" => use_term termLength.tenureTerm as duration => { explanation := "沿用任期概念，年数由本句确定。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜三年
        | NUM "三" .nummod => model years : Nat := 3 => { explanation := "本句所定年数。" }
        | NOUN "年" => model year := termLength.year => { explanation := "按年计。" }
    | PUNCT "。"

  | S revisedFive source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。" }) retained_from .amended1993 through .amended1999
    -- AI 层级原文：句子｜省、直辖市、县、市、市辖区的人民代表大会每届任期五年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区的人民代表大会每届
      | NOUN  -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区的人民代表大会
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、直辖市、县、市、市辖区的
          | NOUN  -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区
            | NOUN "省" =>
                model province : ObjectId := ordinaryLocal.province =>
                  { explanation := "本项按省类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "直辖市" .conj =>
                use_term divisionOutline.municipalityTerm =>
                  model municipality : ObjectId := ordinaryLocal.municipality =>
                    { explanation := "本项按直辖市类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "县" .conj =>
                model county : ObjectId := ordinaryLocal.county =>
                  { explanation := "本项按县类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "市" .conj =>
                model city : ObjectId := ordinaryLocal.city =>
                  { explanation := "本项按市类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "市辖区" .conj =>
                model district : ObjectId := ordinaryLocal.district =>
                  { explanation := "本项按市辖区类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。" }
        | NOUN "人民代表大会" => model body := ordinaryLocal.congress => { explanation := "由本句所列地方范围限定。" }
      | DET "每届" .det => model eachTerm := termLength.eachTerm => { explanation := "逐届适用，不据此限制连任次数。" }
    | NOUN as termMeasure : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期五年
      | NOUN "任期" => use_term termLength.tenureTerm as duration => { explanation := "沿用任期概念，年数由本句确定。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜五年
        | NUM "五" .nummod => model years : Nat := 5 => { explanation := "本句所定年数。" }
        | NOUN "年" => model year := termLength.year => { explanation := "按年计。" }
    | PUNCT "。"

  | S revisedThree source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。" }) retained_from .amended1993 through .amended1999
    -- AI 层级原文：句子｜乡、民族乡、镇的人民代表大会每届任期三年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜乡、民族乡、镇的人民代表大会每届
      | NOUN  -- AI 层级原文：名词短语｜乡、民族乡、镇的人民代表大会
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
          | NOUN  -- AI 层级原文：名词短语｜乡、民族乡、镇
            | NOUN "乡" =>
                model township : ObjectId := ordinaryLocal.township =>
                  { explanation := "本项按乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm =>
                  model ethnicTownship : ObjectId := ordinaryLocal.ethnicTownship =>
                    { explanation := "本项按民族乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "镇" .conj =>
                model town : ObjectId := ordinaryLocal.town =>
                  { explanation := "本项按镇类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。" }
        | NOUN "人民代表大会" => model body := ordinaryLocal.congress => { explanation := "由本句所列地方范围限定。" }
      | DET "每届" .det => model eachTerm := termLength.eachTerm => { explanation := "逐届适用，不据此限制连任次数。" }
    | NOUN as termMeasure : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期三年
      | NOUN "任期" => use_term termLength.tenureTerm as duration => { explanation := "沿用任期概念，年数由本句确定。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜三年
        | NUM "三" .nummod => model years : Nat := 3 => { explanation := "本句所定年数。" }
        | NOUN "年" => model year := termLength.year => { explanation := "按年计。" }
    | PUNCT "。"

  | S uniformTerm source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。" }) retained_from .amended2004  -- AI 层级原文：句子｜地方各级人民代表大会每届任期五年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜地方各级人民代表大会每届
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm as body =>
            { explanation := "地方各级人大，不能继续按旧名单区分任期。" }
      | DET "每届" .det => model eachTerm := termLength.eachTerm => { explanation := "逐届适用，不据此限制连任次数。" }
    | NOUN as termMeasure : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期五年
      | NOUN "任期" => use_term termLength.tenureTerm as duration => { explanation := "沿用任期概念，年数由本句确定。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜五年
        | NUM "五" .nummod => model years : Nat := 5 => { explanation := "本句所定年数。" }
        | NOUN "年" => model year := termLength.year => { explanation := "按年计。" }
    | PUNCT "。"


end CnLaw.Semantics.Constitution.LocalCongressTerms



/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace AssemblyTest98
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalCongressTerms
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  CongressTerm.article60,
  CongressLegislativeReservation.article78,
  LocalInstitutions.article95,
  LocalCongressTerms.article98,
  StateInstitution.article112]
private def registry := (History.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article98] article98 | return false
  return rows.length == 10 && (rows.filter (fun r => r.source.provision.edition == "2018-03-11")).map
    (fun r => r.source.quotation) == i_212.rules.map (·.quote)
#guard
  let dates := History.supportedEditions
  let present (name : Lean.Name) := fun e => registry.any fun db =>
    (db.atEdition (article98.key name) e).toOption.isSome
  let early := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988]
  let middle := [CnLaw.Semantics.Constitution.Edition.amended1993, .amended1999]
  dates.filter (present `originalFive) == early && dates.filter (present `originalThree) == early &&
    dates.filter (present `revisedFive) == middle && dates.filter (present `revisedThree) == middle &&
    dates.filter (present `uniformTerm) == [.amended2004,.amended2018]

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let sites ← Sources.HistoricalCorpus.checkedSitesAt [article98] article98 e
  let selected ← sites.mapM fun site => do
    let s ← (db.atEdition site.identity e).toOption
    guard (s.record.site == site && s.record.tree.index.text == site.source.quotation)
    return s.record.site
  return selected.length == (if e == .amended2004 || e == .amended2018 then 1 else 2)) == some true

private def localAssembly : ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
private def executive : ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩

private def assess (e : Edition) (root : Lean.Name) (kind : ObjectId)
    (districts : FactStatus) (qualified : Bool := true) (body : ObjectRef := localAssembly) :
    Option (FactStatus × Nat) := do
  let s ← ((← registry).atEdition (article98.key root) e).toOption
  let subject ← (← loc s root).role .nsubj
  let quantifier ← subject.role .det
  let duration ← loc s (root ++ `termMeasure)
  let m ← (← duration.role .nmod).measure.toOption
  guard ((← quantifier.binding).meaning == some (.quantifier .universal) &&
    idAt duration == some ⟨"cn.constitution.art60.tenure"⟩ && m.scale == .calendarYear)
  let eligible := FactStatus.ofBool (refAt subject == some body)
  let scope ← (subject.nominalModifier .nmod).toOption
  if !qualified then
    guard scope.isNone
    return (eligible,m.amount)
  let some region := scope | none
  let [listed,marker] ← region.children | none
  guard (marker.node.row.grammar.category == .lex .PART)
  let members ← (pieces listed).mapM fun member => do
    let head ← member.nominalHead.toOption
    let value ← (← head.binding).identity
    let matched := FactStatus.ofBool (value == kind)
    let some clause := member.role .acl | return matched
    let verb ← loc s (root ++ `partition)
    guard (verb.id >= clause.node.start && verb.id < clause.id &&
      idAt verb == some ⟨"cn.constitution.art30.citySubdivision"⟩ &&
      idAt (← clause.role .obj) == some (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId))
    let mode := clause.node.row.group.getD .all
    return matched.and (mode.evaluate districts [])
  return (eligible.and (FactStatus.any members),m.amount)

private def statedTerm (e : Edition) (root : Lean.Name) (kind : ObjectId)
    (districts : FactStatus) (qualified : Bool := true) (body : ObjectRef := localAssembly) : Option Nat := do
  let (.established,amount) ← assess e root kind districts qualified body | none
  return amount

#guard
  let old := fun kind districts =>
    [`originalFive,`originalThree].filterMap fun name => statedTerm .enacted1982 name kind districts
  let revised := fun kind =>
    [`revisedFive,`revisedThree].filterMap fun name => statedTerm .amended1993 name kind .undetermined
  let city := (⟨"cn.category.administrative-division.city"⟩ : ObjectId)
  old city .established == [5] && old city .negated == [3] && old city .undetermined == [] &&
    old (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) .undetermined == [5] && revised city == [5] &&
    [(⟨"cn.category.administrative-division.county"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId)].all (fun k => old k .undetermined == [3] && revised k == [5]) &&
    [(⟨"cn.category.administrative-division.township"⟩ : ObjectId), (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId), (⟨"cn.category.administrative-division.town"⟩ : ObjectId)].all
      (fun k => old k .undetermined == [3] && revised k == [3]) &&
    statedTerm .amended2004 `uniformTerm city .undetermined false == some 5 &&
    (statedTerm .amended2004 `uniformTerm city .undetermined false executive).isNone

#guard [Edition.enacted1982,.amended1988].all fun edition =>
  [FactStatus.established,.negated,.undetermined].all fun status =>
    let read := fun name => (assess edition name (⟨"cn.category.administrative-division.city"⟩ : ObjectId) status).map Prod.fst
    read `originalFive == some status && read `originalThree == some status.not

end AssemblyTest98
CNLAW-END-TESTS -/
