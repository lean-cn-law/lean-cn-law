import CnLaw.Kernel.Syntax.Query.SourceQueries.Measures
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»

/-! # 地方人大每届任期的三段沿革 -/
namespace CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.CongressTerm
open CnLaw.Semantics.Constitution.LocalInstitutions

formalized_article article98
  retained_from .enacted1982
  source 98
  where
  | S originalFive source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。", value := some termMeasure }) retained_from .enacted1982 through .amended1988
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

  | S originalThree source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。", value := some termMeasure }) retained_from .enacted1982 through .amended1988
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

  | S revisedFive source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。", value := some termMeasure }) retained_from .amended1993 through .amended1999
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

  | S revisedThree source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。", value := some termMeasure }) retained_from .amended1993 through .amended1999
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

  | S uniformTerm source "1" ({ conclusion := "法定每届任期", scopeNote := "按实际主体及所列地域资格选取当版任期。", value := some termMeasure }) retained_from .amended2004  -- AI 层级原文：句子｜地方各级人民代表大会每届任期五年。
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
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001
open CnLaw.Semantics.Constitution.LocalInstitutions

#guard
  let rows := article98.reviewProjection.get.sentences
  rows.length == 10 && (rows.filter (fun r => r.source.provision.edition == "2018-03-11")).map
    (fun r => String.join r.tree.tokens) == i_212.rules.map (·.quote)
#guard
  let dates := article98.retainedEditions
  let early := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988]
  let middle := [CnLaw.Semantics.Constitution.Edition.amended1993, .amended1999]
  dates.filter (fun e => (originalFive.modelAt e).isSome) == early &&
    dates.filter (fun e => (originalThree.modelAt e).isSome) == early &&
    dates.filter (fun e => (revisedFive.modelAt e).isSome) == middle &&
    dates.filter (fun e => (revisedThree.modelAt e).isSome) == middle &&
    dates.filter (fun e => (uniformTerm.modelAt e).isSome) == [.amended2004,.amended2018]
#guard article98.retainedEditions.all fun edition =>
  let sources := article98.nativeSourcesAt edition
  let expectedCount := if edition == .amended2004 || edition == .amended2018 then 1 else 2
  sources.length == expectedCount && sources.all (fun source =>
    source.tree.matchesReading source.reading &&
    (article98 edition).any (fun sentence => sentence.model.reading.source == source.reading.source))

private def facts98 (kind : ObjectId) (districts : FactStatus) (qualified : Bool := true)
    (body : ObjectRef := ordinaryLocal.congress) : QualifiedMeasureCase where
  scope := .established
  subject b := FactStatus.ofBool (b.referent == some body)
  qualifierRole := if qualified then some .nmod else none
  qualification := {
    candidate := kind
    member b k := FactStatus.ofBool (b.value == some k)
    modifier _ _ _ := .undetermined
    predicate _ frame _ :=
      if frame.predicate == some cityDivision.divide && frame.membersAt? .obj == some [cityDivision.district]
      then districts else .undetermined
  }

private def statedTerm (treeOption : Option (ClauseTree ReviewTypeBinding))
    (kind : ObjectId) (districts : FactStatus) (qualified : Bool := true)
    (body : ObjectRef := ordinaryLocal.congress) : Option Nat := do
  let some tree := treeOption | none
  let report ← (tree.qualifiedMeasureAt ⟨[]⟩ (facts98 kind districts qualified body)).toOption
  guard (report.applicability == .established && report.quantifier.value == .universal &&
    report.measurement.head.value == some ⟨"cn.constitution.art60.tenure"⟩)
  let [measure] := report.measurement.measures | none
  guard (measure.unit.value == .calendarYear)
  return measure.magnitude.value
#guard
  let old := fun kind districts =>
    [statedTerm ((originalFive.retainedSyntax .enacted1982).join) kind districts,
      statedTerm ((originalThree.retainedSyntax .enacted1982).join) kind districts].filterMap id
  let revised := fun kind =>
    [statedTerm ((revisedFive.retainedSyntax .amended1993).join) kind .undetermined,
      statedTerm ((revisedThree.retainedSyntax .amended1993).join) kind .undetermined].filterMap id
  let city := divisionOutline.kindCity
  old city .established == [5] && old city .negated == [3] && old city .undetermined == [] &&
    old divisionOutline.kindMunicipality .undetermined == [5] && revised city == [5] &&
    [divisionOutline.kindCounty, cityDivision.district].all (fun k => old k .undetermined == [3] && revised k == [5]) &&
    [divisionOutline.kindTownship, divisionOutline.kindEthnicTownship, divisionOutline.kindTown].all
      (fun k => old k .undetermined == [3] && revised k == [3]) &&
    statedTerm ((uniformTerm.retainedSyntax .amended2004).join) city .undetermined false == some 5 &&
    (statedTerm ((uniformTerm.retainedSyntax .amended2004).join) city .undetermined false ordinaryLocal.government).isNone

#guard [Edition.enacted1982,.amended1988].all fun edition =>
  [FactStatus.established,.negated,.undetermined].all fun status =>
    let read := fun (tree : Option (ClauseTree ReviewTypeBinding)) => tree.bind fun t =>
      (t.qualifiedMeasureAt ⟨[]⟩ (facts98 divisionOutline.kindCity status)).toOption.map (·.applicability)
    read ((originalFive.retainedSyntax edition).join) == some status &&
    read ((originalThree.retainedSyntax edition).join) == some status.not
CNLAW-END-TESTS -/
