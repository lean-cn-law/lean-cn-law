import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 中华人民共和国宪法第30条及1975年第21条第二款：行政区划与特别行政区

行政区划的法定类别来自具体宪法正文，不在内核中列举。
第30条规定行政区划类型和若干直接划分关系，并不枚举实际的行政区划名称或证明现实隶属关系。
“市”保留原词，省、自治区及自治州的划分关系由各自的“分为”限定。
本条未写“县级市”或“地级市”。“较大的市”另需适用依据，不能凭级别或市名推定。
第31条另规定特别行政区制度的法律依据，不能推定适用第30条的每一普通地方规则。
-/
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

/-! ## 第30条：在原文节点登记区划类别 -/

formalized_article article30
  retained_from .enacted1982
  where
  | S divisionOutline source 30 "1"
    | S
      | NOUN
        | NOUN .adjunction
          | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state =>
              { explanation := "复用第一条的国家身份；划分是对该国行政区域的类型关系。" }
          | PART "的", { explanation := "行政区域的所属国家。", value := .term divisionOutline.state }
        | NOUN
          | ADJ "行政" =>
              model administrative : ObjectId := ⟨"cn.constitution.art30.administrativeCharacter"⟩ =>
                { explanation := "区域的行政用途，不是任意地理区域。" }
          | NOUN "区域" =>
              model territories : ObjectId := ⟨"cn.constitution.art30.administrativeTerritories"⟩ =>
                { explanation := "本款划分的客体，不证明现实隶属。" }
      | VERB
        | VERB "划分" =>
            model system : ObjectId := ⟨"cn.classification.administrative-division"⟩ =>
              { explanation := "登记本条的行政区划体系；各处分为引出该体系的具体规则。" }
        | ADV "如下" =>
            model heading : NKind := .definition =>
              { explanation := "引出本款三个印刷编号，不是另一个区划类别。" }
      | PUNCT "："
    | S
      | PUNCT "（"
      | NUM "一" => model firstPart : Nat := 1
      | PUNCT "）"
      | NOUN "全国" .nsubj =>
          model wholeCountry := stateNature.subject =>
            { explanation := "全国在本项承接第一行中华人民共和国。" }
      | VERB
        | VERB "分为" =>
            model nationalDivision : ObjectId := ⟨"cn.constitution.art30.nationalDivision"⟩ =>
              { explanation := "明列全国直接划分的行政区类型。" }
        | NOUN .obj as nationalUnits
          | NOUN "省" =>
              model kindProvince : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.province"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "自治区" .conj export_term autonomousRegionTerm =>
              model kindAutonomousRegion : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.autonomous-region"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "直辖市" .conj export_term municipalityTerm =>
              model kindMunicipality : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.municipality"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          , { description := "这里登记全国直接划分的普通行政区划类型；特别行政区由第31条另行规定。" }
      | PUNCT "；"
    | S
      | PUNCT "（"
      | NUM "二" => model secondPart : Nat := 2
      | PUNCT "）"
      | NOUN .nsubj as provincialParents
        | NOUN "省" =>
            model kindProvince1 := divisionOutline.kindProvince =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
        | PUNCT "、"
        | NOUN "自治区" .conj =>
            model kindAutonomousRegion1 := divisionOutline.kindAutonomousRegion =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
      | VERB
        | VERB "分为" =>
            model provinceDivision : ObjectId := ⟨"cn.constitution.art30.provinceDivision"⟩ =>
              { explanation := "明列省、自治区的行政区类型关系。" }
        | NOUN .obj as provincialUnits
          | NOUN "自治州" export_term autonomousPrefectureTerm =>
              model kindAutonomousPrefecture : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.autonomous-prefecture"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "县" .conj =>
              model kindCounty : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.county"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "自治县" .conj export_term autonomousCountyTerm =>
              model kindAutonomousCounty : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.autonomous-county"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "市" .conj =>
              model kindCity : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.city"⟩) =>
                { explanation := "省或自治区划分出的市，未指定行政级别。" }
          , { description := "省和自治区分别可以划分为这四种类别，不证明某个具体市的上下级关系。" }
      | PUNCT "；"
    | S
      | PUNCT "（"
      | NUM "三" => model thirdPart : Nat := 3
      | PUNCT "）"
      | NOUN .nsubj as countyParents
        | NOUN "县" =>
            model kindCounty1 := divisionOutline.kindCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model kindAutonomousCounty1 := divisionOutline.kindAutonomousCounty =>
              { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
      | VERB
        | VERB "分为" =>
            model countyDivision : ObjectId := ⟨"cn.constitution.art30.countyDivision"⟩ =>
              { explanation := "明列县和自治县的划分关系。" }
        | NOUN .obj as countyUnits
          | NOUN "乡" =>
              model kindTownship : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.township"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "民族乡" .conj export_term ethnicTownshipTerm =>
              model kindEthnicTownship : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.ethnic-township"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
          | PUNCT "、"
          | NOUN "镇" .conj =>
              model kindTown : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.town"⟩) =>
                { explanation := "原文所在层级的行政区划类别，不是具体地域隶属证明。" }
      | PUNCT "。"

  | S cityDivision source 30 "2"
    | NOUN .nsubj as parentScope
      | NOUN "直辖市" =>
          model municipalityKind := divisionOutline.kindMunicipality =>
            { explanation := "本句第一类市，复用同条首款的类型。" }
      | CCONJ "和", { explanation := "两类市均可划分区、县。" }
      | NOUN .conj
        | ADJ .adjunction
          | ADV "较", { explanation := "较大是需另行查明的资格。", value := .term cityDivision.qualifiedCity }
          | ADJ "大" =>
              model qualifiedCity : ObjectId := ⟨"cn.constitution.art30.legallyLargerCity"⟩ =>
                { explanation := "法律上的较大的市须有依据，不由人口或一律由市名判定。" }
          | PART "的", { explanation := "只修饰第二类市。", value := .term cityDivision.cityKind }
        | NOUN "市" =>
            model cityKind := divisionOutline.kindCity =>
              { explanation := "须有「较大的市」的法定资格，不由同名推定。" }
      , { description := "「较大的」只限定后项「市」，其法律资格不能由市名或人口阈值自行确定。" }
    | VERB
      | VERB "分为" =>
          model divide : ObjectId := ⟨"cn.constitution.art30.citySubdivision"⟩ =>
            { explanation := "表达类型关系而非批准真实地区划分。" }
      | NOUN .obj as units
        | NOUN "区" =>
            model district : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.municipal-district"⟩) =>
              { explanation := "按本款语境解释为市辖区。" }
        | PUNCT "、"
        | NOUN "县" .conj =>
            model countyKind := divisionOutline.kindCounty =>
              { explanation := "是本款明列的另一单位类型。" }
        , { description := "此句的「区」按市辖区理解，参照第95条；不把其他上下文的「区」一概认作市辖区。" }
    | PUNCT "。"

  | S prefectureDivision source 30 "2"
    | NOUN "自治州" .nsubj =>
        model prefectureKind := divisionOutline.kindAutonomousPrefecture =>
          { explanation := "本句限定被划分的地域类型。" }
    | VERB
      | VERB "分为" =>
          model divide : ObjectId := ⟨"cn.constitution.art30.prefectureSubdivision"⟩ =>
            { explanation := "限定自治州可划分的下级地域类别。" }
      | NOUN .obj as units
        | NOUN "县" => model countyKind := divisionOutline.kindCounty => { explanation := "自治州可划分的类型之一。" }
        | PUNCT "、"
        | NOUN "自治县" .conj =>
            model autonomousCountyKind := divisionOutline.kindAutonomousCounty =>
              { explanation := "与县分开的自治类别。" }
        | PUNCT "、"
        | NOUN "市" .conj =>
            model cityKind := divisionOutline.kindCity =>
              { explanation := "此处的市是自治州划分的对象，未指明级别或具体隶属事实。" }
    | PUNCT "。"

  | S autonomousAreas source 30 "3"
    | NOUN .nsubj export_term unitsTerm as units
      , { description := "本款列明三类民族自治地方，民族乡不属于此列举。" }
      | NOUN "自治区" =>
          model regionKind := divisionOutline.kindAutonomousRegion =>
            { explanation := "本段民族自治地方之一。" }
      | PUNCT "、"
      | NOUN "自治州" .conj =>
          model prefectureKind := divisionOutline.kindAutonomousPrefecture
      | PUNCT "、"
      | NOUN "自治县" .conj =>
          model countyKind := divisionOutline.kindAutonomousCounty
    | VERB
      | ADV "都", { explanation := "三类分别属于民族自治地方。", value := .term autonomousAreas.units }
      | AUX "是", { explanation := "表达归类，不是直接上下级划分。", value := .term autonomousAreas.place }
      | NOUN
        | NOUN "民族" =>
            model ethnic : ObjectId := ⟨"cn.constitution.art30.ethnicCharacter"⟩ =>
              { explanation := "限定地方自治的法定类别，与民族乡不能画等号。" }
        | ADJ "自治" =>
            model autonomy : ObjectId := ⟨"cn.constitution.art30.ethnicAutonomy"⟩ =>
              { explanation := "本款表达自治地方分类，不规定某项具体自治权。" }
        | NOUN "地方" =>
            model place : ObjectRef := (.category divisionOutline.system ⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩) =>
              { explanation := "地方类别，不直接枚举个案或决定机关权力。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckScope30
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence GeneralPrinciple
private def registry30 := (HistoricalCorpus.registryFor [Preamble.Paragraph05.preamble,
  GeneralPrinciple.article1,GeneralPrinciple.article30]).toOption
open LocalOrgans
private def identifier (owner name : Lean.Name) (e : Edition) : Option ObjectId := do
  let db ← registry30
  let s ← (db.atEdition (article30.key owner) e).toOption
  let h ← loc s (owner ++ name)
  let ref ← refAt h
  match ref with
  | .object id => some id
  | .category .. => do
    let outline ← (db.atEdition (article30.key `divisionOutline) e).toOption
    let system ← idAt (← loc outline `divisionOutline.system)
    ref.categoryKeyFor? system
  | .unidentified => none

private def members30 (owner name : Lean.Name) (e : Edition) : Option (List ObjectId) := do
  let db ← registry30
  let s ← (db.atEdition (article30.key owner) e).toOption
  let group ← (← loc s (owner ++ name)).coordination
  let outline ← (db.atEdition (article30.key `divisionOutline) e).toOption
  let system ← idAt (← loc outline `divisionOutline.system)
  group.members.mapM (categoryAt system)

private def part30 (n : Nat) (fieldName action : Lean.Name) (e : Edition) : Option Bool := do
  let db ← registry30
  let s ← (db.atEdition (article30.key `divisionOutline) e).toOption
  let segments ← (← loc s `divisionOutline).children
  let item ← segments[n]?
  let label ← loc s (`divisionOutline ++ fieldName)
  let predicate ← loc s (`divisionOutline ++ action)
  guard (item.node.children.contains label.id && item.node.start ≤ predicate.id && predicate.id < item.id)
  return (← label.binding).meaning == some (.quantityMagnitude n) &&
    (← predicate.predication.toOption).subject.id == (← item.role .nsubj).id

private def city30 (e : Edition) : Option (List (ObjectId × Option ObjectId) × ObjectId × List ObjectId) := do
  let db ← registry30
  let s ← (db.atEdition (article30.key `cityDivision) e).toOption
  let f ← (← loc s `cityDivision.divide).predication.toOption
  let [municipality,city] := (← f.subject.coordination).members | none
  let q ← loc s `cityDivision.qualifiedCity
  guard (municipality.id < city.node.start && city.node.start ≤ q.id && q.id < city.id)
  let outline ← (db.atEdition (article30.key `divisionOutline) e).toOption
  let system ← idAt (← loc outline `divisionOutline.system)
  return ([(← categoryAt system municipality,none),(← categoryAt system city,some (← idAt q))],← idAt f.predicate,
    ← (← f.object.coordination).members.mapM (categoryAt system))

private def jurisdictionFor (parent kind child category : ObjectId)
    (eligible : ObjectId → ObjectId → FactStatus)
    (division : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let some (actors,operation,children) := city30 .amended2018 | return .undetermined
  let some requirement := actors.lookup kind | return .undetermined
  unless children.contains category do return .undetermined
  let level := (requirement.map (eligible parent)).getD .established
  return level.and (division parent kind operation child category)

private def source30 (owner : Lean.Name) (e : Edition) : Option LegalModel.ConceptReading := do
  let db ← registry30
  let s ← (db.atEdition (article30.key owner) e).toOption
  return stated s

private def active30 (clock : TemporalValidity.EditionClock Bool) (e : Edition) :
    LegalModel.PropertyPeriod Bool :=
  ⟨fun instant => match (articlePreparedWindows.windowIndex article30.domain.editions).selectionAt (clock.legalDay instant) with
    | .unique selected _ => selected == e
    | _ => false⟩

private def hierarchy30 (clock : TemporalValidity.EditionClock Bool) (e : Edition) :
    List (RelationClaims.DatedClaim Bool LawSource.SourceText) := Id.run do
  let some reading := source30 `autonomousAreas e | return []
  let some system := identifier `divisionOutline `system e | return []
  let some place := identifier `autonomousAreas `place e | return []
  let some kinds := members30 `autonomousAreas `units e | return []
  return kinds.map fun kind =>
    RelationClaims.subcategoryRecord kind system kind place (active30 clock e) (.recorded reading.source) true

private def system30 (clock : TemporalValidity.EditionClock Bool) (e : Edition) :
    Option (RelationClaims.DatedClaim Bool LawSource.SourceText) := do
  let reading ← source30 `divisionOutline e
  let system ← identifier `divisionOutline `system e
  return RelationClaims.existenceRecord system system (active30 clock e) (.recorded reading.source) true

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article30] article30).getD []
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (city30 e).any fun (actors,op,_) =>
  actors == [((⟨"cn.category.administrative-division.municipality"⟩ : ObjectId),none),((⟨"cn.category.administrative-division.city"⟩ : ObjectId),some (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId))] &&
    op == (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId)
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1.1")).length == 0
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  (identifier `divisionOutline `system e).map ObjectId.key == some "cn.classification.administrative-division"
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  ((members30 `divisionOutline `nationalUnits e).getD []).map ObjectId.key ==
  ["cn.category.administrative-division.province", "cn.category.administrative-division.autonomous-region",
   "cn.category.administrative-division.municipality"]
#guard firstLevelUnits == [.province, .autonomousRegion, .municipality]
#guard firstParagraphEdges.length == 17
#guard secondParagraphEdges.expected.length == 7
#guard directSubdivision .city .county .undetermined == .undetermined
#guard directSubdivision .city .county .established == .established
#guard directSubdivision .city .county .negated == .negated
#guard directSubdivision .municipality .municipalDistrict .undetermined == .established
#guard directSubdivision .autonomousPrefecture .autonomousPrefecture .established == .negated
#guard !ethnicAutonomousAreas.contains .ethnicTownship

#guard printedDivisionParts ==
  ["中华人民共和国的行政区域划分如下：", "（一）全国分为省、自治区、直辖市；",
   "（二）省、自治区分为自治州、县、自治县、市；", "（三）县、自治县分为乡、民族乡、镇。"]

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  (source30 `divisionOutline e).any fun r => String.join printedDivisionParts == r.source.quotation
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article30] article30 (fun site index => if site.source.provision.paragraph == "1" then
  index.nodes.back?.any (fun node => node.children.length == 4) && index.text == String.join ["中华人民共和国的行政区域划分如下：", "（一）全国分为省、自治区、直辖市；", "（二）省、自治区分为自治州、县、自治县、市；", "（三）县、自治县分为乡、民族乡、镇。"]
  else true)).isSome

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => Id.run do
  let some db := registry30 | return false
  let .ok s := db.atEdition (article30.key `divisionOutline) e | return false
  return [(`autonomousRegionTerm,"自治区"),(`municipalityTerm,"直辖市"),(`autonomousPrefectureTerm,"自治州"),
    (`autonomousCountyTerm,"自治县"),(`ethnicTownshipTerm,"民族乡")].all fun (name,text) =>
      (s.term (`divisionOutline ++ name)).toOption.any fun entry => entry.origin.spelling == text
#guard subdivisionFor .city .county (fun condition =>
  if condition == (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) then .undetermined else .established) == .undetermined
#guard subdivisionFor .city .county (fun condition =>
  if condition == (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) then .established else .negated) == .established
#guard subdivisionFor .municipality .county (fun _ => .negated) == .established

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => part30 1 `firstPart `nationalDivision e == some true
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => identifier `divisionOutline `wholeCountry e ==
  identifier `divisionOutline `state e && identifier `divisionOutline `state e == some ⟨"cn-prc"⟩
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => part30 2 `secondPart `provinceDivision e == some true
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => part30 3 `thirdPart `countyDivision e == some true
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  Id.run do
    let some db := registry30 | return false
    let .ok s := db.atEdition (article30.key `divisionOutline) e | return false
    let some root := loc s `divisionOutline | return false
    let some (heading :: _) := root.children | return false
    let some [region,_,_] := heading.children | return false
    let some [owner,territory] := region.children | return false
    let some [character,item] := territory.children | return false
    return idAt owner == some ⟨"cn-prc"⟩ && idAt item == some (⟨"cn.constitution.art30.administrativeTerritories"⟩ : ObjectId) &&
      idAt character == some (⟨"cn.constitution.art30.administrativeCharacter"⟩ : ObjectId)
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (city30 e).any fun (_,_,targets) =>
  targets == [(⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId),(⟨"cn.category.administrative-division.county"⟩ : ObjectId)]
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  identifier `prefectureDivision `prefectureKind e == some (⟨"cn.category.administrative-division.autonomous-prefecture"⟩ : ObjectId)
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  identifier `autonomousAreas `ethnic e == some (⟨"cn.constitution.art30.ethnicCharacter"⟩ : ObjectId) &&
  identifier `autonomousAreas `autonomy e == some (⟨"cn.constitution.art30.ethnicAutonomy"⟩ : ObjectId) &&
  identifier `autonomousAreas `place e == some (⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ : ObjectId)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article30] article30 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    match site.source.provision.paragraph with
    | "1" => groups.contains ["（", "一", "）", "全国", "分为省、自治区、直辖市", "；"] &&
        groups.contains ["（", "二", "）", "省、自治区", "分为自治州、县、自治县、市", "；"] &&
        groups.contains ["（", "三", "）", "县、自治县", "分为乡、民族乡、镇", "。"]
    | "2" => if site.source.quotation.startsWith "直辖市" then
        groups.contains ["直辖市", "和", "较大的市"] && groups.contains ["较大的", "市"] &&
        groups.contains ["较", "大", "的"] && groups.contains ["分为", "区、县"]
      else groups.contains ["自治州", "分为县、自治县、市", "。"]
    | "3" => groups.contains ["自治区、自治州、自治县", "都是民族自治地方", "。"] &&
        groups.contains ["都", "是", "民族自治地方"]
    | _ => false
)).isSome

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  members30 `divisionOutline `nationalUnits e == some [(⟨"cn.category.administrative-division.province"⟩ : ObjectId),(⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId),(⟨"cn.category.administrative-division.municipality"⟩ : ObjectId)] &&
  members30 `divisionOutline `provincialParents e == some [(⟨"cn.category.administrative-division.province"⟩ : ObjectId),(⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId)] &&
  members30 `divisionOutline `provincialUnits e == some [(⟨"cn.category.administrative-division.autonomous-prefecture"⟩ : ObjectId),(⟨"cn.category.administrative-division.county"⟩ : ObjectId),
    (⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId),(⟨"cn.category.administrative-division.city"⟩ : ObjectId)] &&
  members30 `divisionOutline `countyParents e == some [(⟨"cn.category.administrative-division.county"⟩ : ObjectId),(⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId)] &&
  members30 `divisionOutline `countyUnits e == some [(⟨"cn.category.administrative-division.township"⟩ : ObjectId),(⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId),(⟨"cn.category.administrative-division.town"⟩ : ObjectId)] &&
  identifier `divisionOutline `provinceDivision e == some (⟨"cn.constitution.art30.provinceDivision"⟩ : ObjectId) &&
  identifier `divisionOutline `countyDivision e == some (⟨"cn.constitution.art30.countyDivision"⟩ : ObjectId) &&
  identifier `prefectureDivision `divide e == some (⟨"cn.constitution.art30.prefectureSubdivision"⟩ : ObjectId) &&
  members30 `prefectureDivision `units e == some [(⟨"cn.category.administrative-division.county"⟩ : ObjectId),(⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId),(⟨"cn.category.administrative-division.city"⟩ : ObjectId)] &&
  ethnicAutonomousAreas == [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]
#guard firstParagraphEdges.eraseDups.length == 17 && firstParagraphEdges.all fun (parent, child) =>
  match parent with
  | none => firstLevelUnits.contains child
  | some above => directSubdivision above child .undetermined == .established

#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  members30 `autonomousAreas `units e == some [(⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId),
    (⟨"cn.category.administrative-division.autonomous-prefecture"⟩ : ObjectId),(⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId)]
#guard CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  (members30 `autonomousAreas `units e).any fun listed =>
    [(⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId),⟨"cn.category.administrative-division.special-administrative-region"⟩,
     (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId),(⟨"cn.category.administrative-division.county"⟩ : ObjectId)].all fun kind => !listed.contains kind
#guard
  let city : CnLaw.Objects.ObjectId := ⟨"case.city"⟩
  let county : CnLaw.Objects.ObjectId := ⟨"case.county"⟩
  let other : CnLaw.Objects.ObjectId := ⟨"case.other"⟩
  let query := fun parent kind child category status =>
    jurisdictionFor parent kind child category
      (fun who key => if who == city && key == (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) then status else .undetermined)
      (fun who level op what unit =>
        if who == city && level == (⟨"cn.category.administrative-division.city"⟩ : ObjectId) && op == (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) && what == county && unit == (⟨"cn.category.administrative-division.county"⟩ : ObjectId) then .established
        else if who == other && level == (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) && op == (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) && what == county && unit == (⟨"cn.category.administrative-division.county"⟩ : ObjectId) then .established
        else .undetermined)
  query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .established == .established &&
    query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .negated == .negated &&
    query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .undetermined == .undetermined &&
    query other (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .established == .undetermined &&
    query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) other (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .established == .undetermined &&
    query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId) .established == .undetermined &&
    query other (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .negated == .established &&
    query city (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .established == .undetermined &&
    query city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId) .established == .undetermined &&
    query city (⟨"cn.category.administrative-division.autonomous-prefecture"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId) .established == .undetermined

-- 只给出级别证据或另一个“分为”的证据，都不能证明本句的区县划分。
#guard
  let city : CnLaw.Objects.ObjectId := ⟨"case.city"⟩
  let county : CnLaw.Objects.ObjectId := ⟨"case.county"⟩
  let check := fun evidence operation =>
    jurisdictionFor city (⟨"cn.category.administrative-division.city"⟩ : ObjectId) county (⟨"cn.category.administrative-division.county"⟩ : ObjectId)
      (fun who key => if who == city && key == evidence then .established else .undetermined)
      (fun _ _ op _ _ => if op == operation then .established else .undetermined)
  check ⟨"fixture.rank.countyLevelCity"⟩ (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) == .undetermined &&
  check ⟨"fixture.rank.prefectureLevelCity"⟩ (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) == .undetermined &&
  check (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) (⟨"cn.constitution.art30.provinceDivision"⟩ : ObjectId) == .undetermined &&
  check (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) (⟨"cn.constitution.art30.prefectureSubdivision"⟩ : ObjectId) == .undetermined &&
  check (⟨"cn.constitution.art30.legallyLargerCity"⟩ : ObjectId) (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) == .established

open CnLaw.Objects CnLaw.Objects.RelationClaims in
#guard
  let clock : CnLaw.TemporalValidity.EditionClock Bool := { legalDay := fun after => if after then 19821204 else 19821203 }
  (source30 `autonomousAreas .enacted1982).any fun selected =>
  let source := selected.source
  let system := (⟨"cn.classification.administrative-division"⟩ : ObjectId)
  let area : ObjectId := ⟨"fixture.area"⟩
  let period : CnLaw.LegalModel.PropertyPeriod Bool := ⟨fun _ => true⟩
  let existence := existenceRecord ⟨"fixture.exists"⟩ area period (.recorded source) true
  let apply := fun (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText) (_ : Bool) =>
    reading.source.provision.edition == "1982-12-04"
  let query := fun edition kind after =>
    let membership := classificationRecord ⟨"fixture.membership"⟩ system area kind
      period (.recorded source) true
    classificationAt (existence :: membership :: hierarchy30 clock edition)
      apply system area (⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ : ObjectId) after
  query .enacted1982 (⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId) true == some true &&
    query .amended2018 (⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId) true == none &&
    query .enacted1982 (⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId) true == some true &&
    query .enacted1982 (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId) true == none &&
    query .enacted1982 (⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId) false == none &&
    classificationAt (existence :: hierarchy30 clock .enacted1982) apply
      system area (⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ : ObjectId) true == none &&
    classificationAt
      (existence :: classificationRecord ⟨"fixture.other-membership"⟩ ⟨"fixture.other-system"⟩
        area (⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId) period (.recorded source) true ::
        hierarchy30 clock .enacted1982)
      apply ⟨"fixture.other-system"⟩ area (⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩ : ObjectId) true == none &&
    query .enacted1982 (⟨"cn.constitution.art30.citySubdivision"⟩ : ObjectId) true == none &&
    query .enacted1982 ⟨"fixture.concrete-county"⟩ true == none &&
    source.provision.article == .ordinary 30 && source.provision.paragraph == "3"

open CnLaw.Objects CnLaw.Objects.RelationClaims in
#guard
  let clock : CnLaw.TemporalValidity.EditionClock Bool := { legalDay := fun after => if after then 19821204 else 19821203 }
  (source30 `divisionOutline .enacted1982).any fun selected =>
  let accepts := fun (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText) (_ : Bool) =>
    reading.source.provision.article == .ordinary 30 && reading.source.provision.paragraph == "1" &&
      reading.source.provision.edition == "1982-12-04"
  (system30 clock .enacted1982).any fun declaration =>
    let system := (⟨"cn.classification.administrative-division"⟩ : ObjectId)
    let metaSystem : ObjectId := ⟨"fixture.classification-of-systems"⟩
    let admin : ObjectId := ⟨"fixture.administrative-classification"⟩
    let metaMembership := classificationRecord ⟨"fixture.system-membership"⟩ metaSystem system admin
      ⟨fun _ => true⟩ (.recorded selected.source) true
    existenceAt [declaration] accepts system true == some true &&
      existenceAt [declaration] accepts system false == none &&
      classificationAt [declaration] accepts metaSystem system admin true == none &&
      classificationAt [declaration, metaMembership] accepts metaSystem system admin true == some true &&
      ((system30 clock .amended2018).any fun other =>
        (existenceAt [other] accepts system true).isSome) == false

section AdministrativeDivisionExamples
open CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

example (larger : FactStatus) : directSubdivision .city .county larger = larger := by
  cases larger <;> decide

/-- 同为市，若未证实为较大的市，则本条的区县划分判断待定。 -/
example : directSubdivision .city .municipalDistrict .undetermined = .undetermined := by decide
example : directSubdivision .city .municipalDistrict .established = .established := by decide
example : directSubdivision .autonomousPrefecture .autonomousPrefecture .established = .negated := by decide
example : ethnicAutonomousAreas.contains .ethnicTownship = false := by decide

end AdministrativeDivisionExamples
end CheckScope30
CNLAW-END-TESTS -/
