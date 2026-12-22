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
  -- AI 层级原文：句子｜省、直辖市、设区的市的人民代表大会每届任期五年。
  | S originalFive source "1" retained_from .enacted1982 through .amended1988
    -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会每届
    | NOUN
      -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会
      | NOUN
        -- AI 层级原文：名词短语·修饰｜省、直辖市、设区的市的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜省、直辖市、设区的市
          | NOUN collect areas
            | NOUN "省" =>
                model province : (ObjectId × Option Bool) := (ordinaryLocal.province, none) =>
                  { explanation := "本项按省类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "直辖市" .conj =>
                use_term divisionOutline.municipalityTerm =>
                  model municipality : (ObjectId × Option Bool) := (ordinaryLocal.municipality, none) =>
                    { explanation := "本项按直辖市类别适用，未另加设区条件。" }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜设区的市
            | NOUN .conj
              -- AI 层级原文：动词短语·修饰｜设区的
              | VERB .adjunction
                | VERB "设", { explanation := "市是否设区，需按当时实际情况核证。", value := .term originalFive.city.2 }
                | NOUN "区", { explanation := "市所设的区，不是自治区域。", value := .term cityDivision.district }
                | PART "的", { explanation := "只修饰本项的市。", value := .term originalFive.city }
              | NOUN "市" =>
                  model city : (ObjectId × Option Bool) := (divisionOutline.kindCity, some true) =>
                    { explanation := "保留设区条件，不从市名推断级别。" }
          | PART "的", { explanation := "限定本句所列的人大。", value := .term originalFive.areas }
        | NOUN "人民代表大会" =>
            model body := ordinaryLocal.congress =>
              { explanation := "由本句所列地方范围限定。" }
      | DET "每届" =>
          model eachTerm := termLength.eachTerm =>
            { explanation := "逐届适用，不据此限制连任次数。" }
    -- AI 层级原文：名词短语｜任期五年
    | NOUN
      | NOUN "任期" =>
          use_term termLength.tenureTerm as duration =>
            { explanation := "沿用任期概念，年数由本句确定。" }
      -- AI 层级原文：名词短语｜五年
      | NOUN
        | NUM "五" =>
            model years : Nat := 5 =>
              { explanation := "本句所定年数。" }
        | NOUN "年" =>
            model year := termLength.year =>
              { explanation := "按年计。" }
      , { formalization := fun node =>
          model root_field termFor :=
            (fun (body : CnLaw.Organization.OrgType) (kind : ObjectId) (districts : Option Bool) =>
              if body == originalFive.body && originalFive.areas.any (fun item =>
                  item.1 == kind && (item.2.isNone || item.2 == districts)) then
                some (originalFive.eachTerm, originalFive.duration, originalFive.years, originalFive.year)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。
  | S originalThree source "1" retained_from .enacted1982 through .amended1988
    -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届
    | NOUN
      -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会
      | NOUN
        -- AI 层级原文：名词短语·修饰｜县、不设区的市、市辖区、乡、民族乡、镇的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇
          | NOUN collect areas
            | NOUN "县" =>
                model county : (ObjectId × Option Bool) := (ordinaryLocal.county, none) =>
                  { explanation := "本项按县类别适用，未另加设区条件。" }
            | PUNCT "、"
            -- AI 层级原文：名词短语｜不设区的市
            | NOUN .conj
              -- AI 层级原文：动词短语·修饰｜不设区的
              | VERB .adjunction
                | ADV "不", { explanation := "只否定设区，不否定选举。", value := .term originalThree.city.2 }
                | VERB "设", { explanation := "市是否设区，需按当时实际情况核证。", value := .term originalThree.city.2 }
                | NOUN "区", { explanation := "市所设的区，不是自治区域。", value := .term cityDivision.district }
                | PART "的", { explanation := "只修饰本项的市。", value := .term originalThree.city }
              | NOUN "市" =>
                  model city : (ObjectId × Option Bool) := (divisionOutline.kindCity, some false) =>
                    { explanation := "保留设区条件，不从市名推断级别。" }
            | PUNCT "、"
            | NOUN "市辖区" .conj =>
                model district : (ObjectId × Option Bool) := (ordinaryLocal.district, none) =>
                  { explanation := "本项按市辖区类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "乡" .conj =>
                model township : (ObjectId × Option Bool) := (ordinaryLocal.township, none) =>
                  { explanation := "本项按乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm =>
                  model ethnicTownship : (ObjectId × Option Bool) := (ordinaryLocal.ethnicTownship, none) =>
                    { explanation := "本项按民族乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "镇" .conj =>
                model town : (ObjectId × Option Bool) := (ordinaryLocal.town, none) =>
                  { explanation := "本项按镇类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。", value := .term originalThree.areas }
        | NOUN "人民代表大会" =>
            model body := ordinaryLocal.congress =>
              { explanation := "由本句所列地方范围限定。" }
      | DET "每届" =>
          model eachTerm := termLength.eachTerm =>
            { explanation := "逐届适用，不据此限制连任次数。" }
    -- AI 层级原文：名词短语｜任期三年
    | NOUN
      | NOUN "任期" =>
          use_term termLength.tenureTerm as duration =>
            { explanation := "沿用任期概念，年数由本句确定。" }
      -- AI 层级原文：名词短语｜三年
      | NOUN
        | NUM "三" =>
            model years : Nat := 3 =>
              { explanation := "本句所定年数。" }
        | NOUN "年" =>
            model year := termLength.year =>
              { explanation := "按年计。" }
      , { formalization := fun node =>
          model root_field termFor :=
            (fun (body : CnLaw.Organization.OrgType) (kind : ObjectId) (districts : Option Bool) =>
              if body == originalThree.body && originalThree.areas.any (fun item =>
                  item.1 == kind && (item.2.isNone || item.2 == districts)) then
                some (originalThree.eachTerm, originalThree.duration, originalThree.years, originalThree.year)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜省、直辖市、县、市、市辖区的人民代表大会每届任期五年。
  | S revisedFive source "1" retained_from .amended1993 through .amended1999
    -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区的人民代表大会每届
    | NOUN
      -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区的人民代表大会
      | NOUN
        -- AI 层级原文：名词短语·修饰｜省、直辖市、县、市、市辖区的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区
          | NOUN collect areas
            | NOUN "省" =>
                model province : (ObjectId × Option Bool) := (ordinaryLocal.province, none) =>
                  { explanation := "本项按省类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "直辖市" .conj =>
                use_term divisionOutline.municipalityTerm =>
                  model municipality : (ObjectId × Option Bool) := (ordinaryLocal.municipality, none) =>
                    { explanation := "本项按直辖市类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "县" .conj =>
                model county : (ObjectId × Option Bool) := (ordinaryLocal.county, none) =>
                  { explanation := "本项按县类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "市" .conj =>
                model city : (ObjectId × Option Bool) := (ordinaryLocal.city, none) =>
                  { explanation := "本项按市类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "市辖区" .conj =>
                model district : (ObjectId × Option Bool) := (ordinaryLocal.district, none) =>
                  { explanation := "本项按市辖区类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。", value := .term revisedFive.areas }
        | NOUN "人民代表大会" =>
            model body := ordinaryLocal.congress =>
              { explanation := "由本句所列地方范围限定。" }
      | DET "每届" =>
          model eachTerm := termLength.eachTerm =>
            { explanation := "逐届适用，不据此限制连任次数。" }
    -- AI 层级原文：名词短语｜任期五年
    | NOUN
      | NOUN "任期" =>
          use_term termLength.tenureTerm as duration =>
            { explanation := "沿用任期概念，年数由本句确定。" }
      -- AI 层级原文：名词短语｜五年
      | NOUN
        | NUM "五" =>
            model years : Nat := 5 =>
              { explanation := "本句所定年数。" }
        | NOUN "年" =>
            model year := termLength.year =>
              { explanation := "按年计。" }
      , { formalization := fun node =>
          model root_field termFor :=
            (fun (body : CnLaw.Organization.OrgType) (kind : ObjectId) (districts : Option Bool) =>
              if body == revisedFive.body && revisedFive.areas.any (fun item =>
                  item.1 == kind && (item.2.isNone || item.2 == districts)) then
                some (revisedFive.eachTerm, revisedFive.duration, revisedFive.years, revisedFive.year)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜乡、民族乡、镇的人民代表大会每届任期三年。
  | S revisedThree source "1" retained_from .amended1993 through .amended1999
    -- AI 层级原文：名词短语｜乡、民族乡、镇的人民代表大会每届
    | NOUN
      -- AI 层级原文：名词短语｜乡、民族乡、镇的人民代表大会
      | NOUN
        -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜乡、民族乡、镇
          | NOUN collect areas
            | NOUN "乡" =>
                model township : (ObjectId × Option Bool) := (ordinaryLocal.township, none) =>
                  { explanation := "本项按乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm =>
                  model ethnicTownship : (ObjectId × Option Bool) := (ordinaryLocal.ethnicTownship, none) =>
                    { explanation := "本项按民族乡类别适用，未另加设区条件。" }
            | PUNCT "、"
            | NOUN "镇" .conj =>
                model town : (ObjectId × Option Bool) := (ordinaryLocal.town, none) =>
                  { explanation := "本项按镇类别适用，未另加设区条件。" }
          | PART "的", { explanation := "限定本句所列的人大。", value := .term revisedThree.areas }
        | NOUN "人民代表大会" =>
            model body := ordinaryLocal.congress =>
              { explanation := "由本句所列地方范围限定。" }
      | DET "每届" =>
          model eachTerm := termLength.eachTerm =>
            { explanation := "逐届适用，不据此限制连任次数。" }
    -- AI 层级原文：名词短语｜任期三年
    | NOUN
      | NOUN "任期" =>
          use_term termLength.tenureTerm as duration =>
            { explanation := "沿用任期概念，年数由本句确定。" }
      -- AI 层级原文：名词短语｜三年
      | NOUN
        | NUM "三" =>
            model years : Nat := 3 =>
              { explanation := "本句所定年数。" }
        | NOUN "年" =>
            model year := termLength.year =>
              { explanation := "按年计。" }
      , { formalization := fun node =>
          model root_field termFor :=
            (fun (body : CnLaw.Organization.OrgType) (kind : ObjectId) (districts : Option Bool) =>
              if body == revisedThree.body && revisedThree.areas.any (fun item =>
                  item.1 == kind && (item.2.isNone || item.2 == districts)) then
                some (revisedThree.eachTerm, revisedThree.duration, revisedThree.years, revisedThree.year)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜地方各级人民代表大会每届任期五年。
  | S uniformTerm source "1" retained_from .amended2004
    -- AI 层级原文：名词短语｜地方各级人民代表大会每届
    | NOUN
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model body := ordinaryLocal.congress =>
              { explanation := "地方各级人大，不能继续按旧名单区分任期。" }
      | DET "每届" =>
          model eachTerm := termLength.eachTerm =>
            { explanation := "逐届适用，不据此限制连任次数。" }
    -- AI 层级原文：名词短语｜任期五年
    | NOUN
      | NOUN "任期" =>
          use_term termLength.tenureTerm as duration =>
            { explanation := "沿用任期概念，年数由本句确定。" }
      -- AI 层级原文：名词短语｜五年
      | NOUN
        | NUM "五" =>
            model years : Nat := 5 =>
              { explanation := "本句所定年数。" }
        | NOUN "年" =>
            model year := termLength.year =>
              { explanation := "按年计。" }
      , { formalization := fun node =>
          model root_field termFor :=
            (fun (body : CnLaw.Organization.OrgType) =>
              if body == uniformTerm.body then
                some (uniformTerm.eachTerm, uniformTerm.duration, uniformTerm.years, uniformTerm.year)
              else none) => node }
    | PUNCT "。"


end CnLaw.Semantics.Constitution.LocalCongressTerms

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001
open CnLaw.Semantics.Constitution.LocalInstitutions

#guard
  let rows := article98.reviewProjection.sentences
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
#guard
  let body := ordinaryLocal.congress
  let old := fun kind districts =>
    [originalFive.termFor body kind districts, originalThree.termFor body kind districts].filterMap
      (fun row => row.map fun r => r.2.2.1)
  let revised := fun kind =>
    [revisedFive.termFor body kind none, revisedThree.termFor body kind none].filterMap
      (fun row => row.map fun r => r.2.2.1)
  let city := divisionOutline.kindCity
  old city (some true) == [5] && old city (some false) == [3] && old city none == [] &&
    old divisionOutline.kindMunicipality none == [5] && revised city == [5] &&
    [divisionOutline.kindCounty, cityDivision.district].all (fun k => old k none == [3] && revised k == [5]) &&
    [divisionOutline.kindTownship, divisionOutline.kindEthnicTownship, divisionOutline.kindTown].all
      (fun k => old k none == [3] && revised k == [3]) &&
    ((uniformTerm.termFor body).map fun r => r.2.2.1) == some 5 &&
    (uniformTerm.termFor ordinaryLocal.government).isNone
CNLAW-END-TESTS -/
