import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.LitigationLanguage
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article139
  retained_from .enacted1982
  source 134 retained_from .enacted1982 through .amended2004
  source 139 retained_from .amended2018
  where
  | S ethnicLanguageRight source "1"
    | NOUN .nsubj
      | DET "各" .det => model allGroups : ScopeQuantifier := .universal
      | NOUN "民族" .nmod => model ethnicity : ObjectId := ⟨"cn.category.ethnicity"⟩
      | NOUN "公民" => model citizen := defineCitizenship.citizenClass
    | VERB
      | ADV "都" .advmod => model allCitizens : ScopeQuantifier := .universal
      | VERB "有" => model right : NKind := .right
      | NOUN .obj
        | S .acl
          | ADP .adjunction .obl
            | ADP "用"
            | NOUN .obl condition language
              | NOUN .nmod
                | DET "本" .det => model own : ObjectId := ⟨"cn.qualifier.own"⟩
                | NOUN "民族" => model ownEthnicity := ethnicLanguageRight.ethnicity
              | NOUN export_term litigationLanguageScript model language := culturalFreedoms.languageScript
                | NOUN "语言" export_term litigationLanguage => model languageFacet := culturalFreedoms.languageFacet
                | NOUN "文字" export_term litigationWriting => model writingFacet := culturalFreedoms.writingFacet
          | VERB "进行" => model conduct : ObjectId := ⟨"cn.action.conduct"⟩
          | NOUN "诉讼" .obj => model proceedings : ObjectId := ⟨"cn.action.useLanguageInProceedings"⟩
        | PART "的" .case
        | NOUN "权利" => model entitlement : NKind := .right
    | PUNCT "。"
  | S translation source "1"
    | NOUN .nsubj
      | NOUN "人民法院" => use_term courtNature.courtTerm as court
      | CCONJ "和"
      | NOUN "人民检察院" .conj => use_term procuratorateNature.procuratorateTerm as procuratorate
    | VERB
      | ADP .adjunction .obl
        | ADP "对于" => model recipientRole : ArgumentStructure.ThetaRole := .recipient
        | NOUN .obl
          | S .acl condition understand
            | ADV "不" .advmod => model negation : SourceOperation := .negation
            | VERB "通晓" => model understand : ObjectId := ⟨"cn.action.understand"⟩
            | NOUN .obj
              | S .acl
                | NOUN "当地" .nsubj => model locality : ObjectId := ⟨"cn.qualifier.locality"⟩
                | VERB "通用" => model commonUse : ObjectId := ⟨"cn.qualifier.locallyCommon"⟩
              | PART "的" .case
              | NOUN model commonLanguage := culturalFreedoms.languageScript
                | NOUN "语言" => model commonLanguageFacet := culturalFreedoms.languageFacet
                | NOUN "文字" => model commonWritingFacet := culturalFreedoms.writingFacet
          | PART "的" .case
          | NOUN "诉讼参与人" => model participant : ObjectId := ⟨"cn.category.litigationParticipant"⟩
      | PUNCT "，"
      | AUX "应当" .aux => model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "为"
        | PRON "他们" .obl => model beneficiaries := translation.participant
      | VERB "翻译" => model translate : ObjectId := ⟨"cn.action.translate"⟩
    | PUNCT "。"
  | S localProceedings source "2"
    | S as requirements
      | ADP .adjunction .advcl
        | ADP "在", { relationSlot := .participant ⟨"role.location"⟩ }
        | NOUN .obl as residenceRegion
          | S .adjunction .acl .any as residenceConditions
            | S condition concentrate
              | NOUN "少数民族" .nsubj => model minority : ObjectId := ⟨"cn.category.ethnicMinority"⟩
              | VERB "聚居" => model concentrate : ObjectId := ⟨"cn.constitution.minorityConcentration"⟩
            | CCONJ "或者" .any
            | S .conj condition reside
              | NOUN "多民族" .nsubj => model multiple : ObjectId := ⟨"cn.category.multipleEthnicGroups"⟩
              | VERB
                | ADV "共同" .advmod => model joint : ObjectId := ⟨"cn.qualifier.joint"⟩
                | VERB "居住" => model reside : ObjectId := ⟨"cn.action.reside"⟩
          | PART "的" .case
          | NOUN "地区" => model area : ObjectId := ⟨"cn.category.region"⟩
        , { adjunctDistribution := .distributive }
      | PUNCT "，" .punct
      | S
        | VERB
          | AUX "应当" .aux => model hearingDuty : NKind := .duty
          | ADP .adjunction .obl
            | ADP "用"
            | NOUN .obl
              | ADJ .adjunction .amod
                | NOUN "当地" .obl => model hearingLocality : ReferentConstraint := (.sameFromSource `residenceRegion)
                | ADJ "通用" => model hearingCommon := translation.commonUse
              | PART "的" .case
              | NOUN "语言" => model hearingLanguage := culturalFreedoms.languageFacet
          | VERB "进行" => model conduct : ObjectId := ⟨"cn.action.conduct"⟩
          | NOUN "审理" .obj => model adjudication : ObjectId := ⟨"cn.action.adjudicate"⟩
      | PUNCT "；"
      | S .conj
        | NOUN .nsubj as documents
          | NOUN "起诉书" => model indictment : ObjectId := ⟨"cn.category.indictment"⟩
          | PUNCT "、"
          | NOUN "判决书" .conj => model judgment : ObjectId := ⟨"cn.category.judgmentDocument"⟩
          | PUNCT "、"
          | NOUN "布告" .conj => model notice : ObjectId := ⟨"cn.category.publicNotice"⟩
          | CCONJ "和"
          | NOUN .conj
            | DET "其他" .det => model residual : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
            | NOUN "文书" => model otherDocument : ObjectId := ⟨"cn.category.otherJudicialDocument"⟩
        | VERB
          | AUX "应当" .aux => model documentDuty : NKind := .duty
          | ADP .adjunction .advmod
            | ADP "根据", { relationSlot := .participant ⟨"role.basis"⟩ }
            | NOUN .obl condition need
              | ADJ "实际" .amod => model actual : ObjectId := ⟨"cn.qualifier.actual"⟩
              | NOUN "需要" => model need : ObjectId := ⟨"cn.constitution.actualNeed"⟩
          | VERB "使用" => model use : ObjectId := ⟨"cn.action.use"⟩
          | NOUN .obj
            | ADJ .adjunction .amod
              | NOUN "当地" .obl => model writingLocality : ReferentConstraint := (.sameFromSource `residenceRegion)
              | ADJ "通用" => model writingCommon := translation.commonUse
            | PART "的" .case
            | NOUN .nummod .any model minimum : NumericComparison true true := .ge
              | NOUN
                | NUM "一" .nummod => model one : Nat := 1
                | NOUN "种" => model countUnit : CnLaw.Quantitative.Unit := .count
              | CCONJ "或者" .any
              | NOUN .conj
                | NUM "几" .nummod => model several : CnLaw.Quantitative.IndefiniteCardinality := .unspecified
                | NOUN "种" => model severalUnit := localProceedings.countUnit
            | NOUN "文字" => model writing := culturalFreedoms.writingFacet
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LitigationLanguage

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.ScopedNominalRequirements
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«128-CourtNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«134-ProcuratorateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«139-LitigationLanguage»

namespace CheckArticle139
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple LitigationLanguage
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article139] article139 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 139 else 134))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,EthnicRelations.article4,PrivateProperty.article13,
    CitizenshipAndRights.article33,CourtNature.article128,ProcuratorateNature.article134,article139]).toOption
  for e in supportedEditions do
    let rights ← (db.atEdition (article139.key `ethnicLanguageRight) e).toOption
    let citizen ← (query rights `ethnicLanguageRight.citizen).toOption
    let language ← (query rights `ethnicLanguageRight.languageFacet).toOption
    let writing ← (query rights `ethnicLanguageRight.writingFacet).toOption
    let citizenship ← (db.atEdition (CitizenshipAndRights.article33.key `defineCitizenship) e).toOption
    let originCitizen ← (query citizenship `defineCitizenship.citizenClass).toOption
    let ethnic ← (db.atEdition (EthnicRelations.article4.key `culturalFreedoms) e).toOption
    let originLanguage ← (query ethnic `culturalFreedoms.languageFacet).toOption
    let originWriting ← (query ethnic `culturalFreedoms.writingFacet).toOption
    guard ((← citizen.cursor.objectReference.toOption) == (← originCitizen.cursor.objectReference.toOption) &&
      (← language.cursor.objectReference.toOption) == (← originLanguage.cursor.objectReference.toOption) &&
      (← writing.cursor.objectReference.toOption) == (← originWriting.cursor.objectReference.toOption) &&
      (← language.cursor.objectReference.toOption) != (← writing.cursor.objectReference.toOption))
    let s0 ← (db.atEdition (article139.key `translation) e).toOption
    let h0 ← (query s0 `translation.translate).toOption
    guard (h0.cursor.identity == some ⟨"cn.action.translate"⟩)
    guard ((query s0 `translation.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article139.key `translation) e).toOption
    let h1 ← (query s1 `translation.participant).toOption
    guard (h1.cursor.identity == some ⟨"cn.category.litigationParticipant"⟩)
    guard ((query s1 `translation.notDeclared).toOption.isNone)
    let s2 ← (db.atEdition (article139.key `localProceedings) e).toOption
    let h2 ← (query s2 `localProceedings.concentrate).toOption
    guard (h2.cursor.identity == some ⟨"cn.constitution.minorityConcentration"⟩)
    guard ((query s2 `localProceedings.notDeclared).toOption.isNone)
    let s3 ← (db.atEdition (article139.key `localProceedings) e).toOption
    let h3 ← (query s3 `localProceedings.reside).toOption
    guard (h3.cursor.identity == some ⟨"cn.action.reside"⟩)
    guard ((query s3 `localProceedings.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- Source locative alternatives, actual region classification, common
-- language/script and the concrete document's actual need are distinct.
private def regionalControls : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,EthnicRelations.article4,PrivateProperty.article13,
    CitizenshipAndRights.article33,CourtNature.article128,ProcuratorateNature.article134,article139]).toOption
  let selected ← (db.atEdition (article139.key `localProceedings) .amended2018).toOption
  let group ← (query selected `localProceedings.residenceConditions).toOption
  let hearing ← (query selected `localProceedings.conduct).toOption
  let document ← (query selected `localProceedings.use).toOption
  let speechProperty ← (query selected `localProceedings.hearingCommon).toOption
  let scriptProperty ← (query selected `localProceedings.writingCommon).toOption
  let hf ← (hearing.cursor.predicateContentFor none).toOption
  let df ← (document.cursor.predicateContentFor none).toOption
  let day : Nat := 20201201
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,day⟩
  let region : ObjectId := ⟨"fixture.region"⟩
  let language : ObjectId := ⟨"fixture.language"⟩
  let writing : ObjectId := ⟨"fixture.writing"⟩
  let record : ObjectId := ⟨"fixture.document"⟩
  let h ← (hf.locativeCondition group event region).toOption
  let d ← (df.locativeCondition group event region).toOption
  guard (h.classification == d.classification && h.conditions.demands == d.conditions.demands)
  let [(_,concentrated),(_,residence)] := h.conditions.demands | none
  let .nominalPredicateCondition r0 governor0 .acl clause0 _ := concentrated.role | none
  let .nominalPredicateCondition r1 governor1 .acl clause1 manner := residence.role | none
  guard (r0 == region && r1 == region && decide (governor0 = governor1) &&
    governor0.identity == .object ⟨"cn.category.region"⟩ &&
    clause0.subject.map (·.identity) == some ⟨"cn.category.ethnicMinority"⟩ &&
    clause1.subject.map (·.identity) == some ⟨"cn.category.multipleEthnicGroups"⟩ &&
    clause0.predicate.identity == some ⟨"cn.constitution.minorityConcentration"⟩ &&
    clause1.predicate.identity == some ⟨"cn.action.reside"⟩ &&
    manner.any (fun m => m.member.identity == ⟨"cn.qualifier.joint"⟩))
  let speech ← (h.propertyDemand hf speechProperty.cursor language).toOption
  let script ← (d.propertyDemand df scriptProperty.cursor writing).toOption
  let need ← (df.circumstantialBasisDemand event record).toOption
  let .relation l p r := speech.property.role | none
  let .relation w q r' := script.property.role | none
  let .qualifiedCondition doc action target qualifies := need.role | none
  guard (l == language && w == writing && r == region && r' == region && p == q &&
    speech.kind != script.kind && speech.property != script.property && doc == record &&
    action.identity == some ⟨"cn.action.use"⟩ && target.identity == ⟨"cn.constitution.actualNeed"⟩ &&
    qualifies.any (fun x => x.member.identity == ⟨"cn.qualifier.actual"⟩))
  guard ((h.propertyDemand df speechProperty.cursor language).toOption.isNone &&
    (hf.circumstantialBasisDemand event record).toOption.isNone)
  let values := [FactStatus.established,.negated,.undetermined]
  for a in values do
    for b in values do
      for classified in values do
        let facts := [(h.classification,classified),(concentrated,a),(residence,b)]
        guard ((h.applicability articlePreparedWindows facts).toOption == some (classified.and (a.or b)))
  let facts := [(h.classification,FactStatus.established),(concentrated,.established),
    (speech.kind,.established),(speech.property,.established)]
  guard ((h.applicability articlePreparedWindows facts).toOption == some .established &&
    speech.evaluate facts == .established && script.evaluate facts == .undetermined &&
    need.read facts == .undetermined)
  let wrong ← (hf.locativeCondition group event ⟨"fixture.otherRegion"⟩).toOption
  let otherCase ← (hf.locativeCondition group {event with event := ⟨"fixture.otherCase"⟩} region).toOption
  guard ((wrong.applicability articlePreparedWindows facts).toOption == some .undetermined &&
    (otherCase.applicability articlePreparedWindows facts).toOption == some .undetermined)
  let judgment ← (query selected `localProceedings.judgment).toOption
  let otherDoc ← (query selected `localProceedings.otherDocument).toOption
  let named ← (df.scopedNominalRequirements d judgment.cursor scriptProperty.cursor record writing).toOption
  let residual ← (df.scopedNominalRequirements d otherDoc.cursor scriptProperty.cursor record writing).toOption
  guard (!named.member.residual && residual.member.residual &&
    named.member.membership != residual.member.membership && named.quantity.key == residual.quantity.key &&
    named.quantity.limit == 1 && named.quantity.unit == .count && named.quantity.operation == .ge)
  let basis : CnLaw.Quantitative.Basis := ⟨record.key,"writing-system-count"⟩
  let count := fun n => (⟨n,.count,basis,event.event.key⟩ : CnLaw.Quantitative.QuantitySample)
  let answer := fun (demand : ScopedNominalRequirements selected Nat) n concentration shared needCommon propertyCommon memberStatus =>
    (demand.evaluate articlePreparedWindows basis
      [(d.classification,.established),(concentrated,concentration),(residence,shared),
       (demand.basis,needCommon),(demand.property.kind,.established),
       (demand.property.property,propertyCommon),(demand.member.membership,memberStatus)]
      [(demand.quantity.key,count n)]).toOption
  -- Every original document-language example, including residual scope and
  -- independent necessity/local-common evidence, now reads the actual clause.
  guard (answer named 0 .established .negated .established .established .established == some .negated &&
    answer named 1 .negated .established .undetermined .established .established == some .undetermined &&
    answer named 1 .negated .established .established .established .established == some .established &&
    answer residual 1 .established .negated .established .established .undetermined == some .undetermined &&
    answer residual 2 .established .negated .established .established .undetermined == some .undetermined &&
    answer named 1 .established .negated .established .undetermined .established == some .undetermined &&
    answer named 1 .established .negated .established .negated .established == some .negated &&
    answer named 2 .established .negated .established .established .established == some .established &&
    answer residual 2 .established .negated .established .established .negated == some .negated &&
    answer named 1 .negated .negated .established .established .established == some .undetermined)
  let allKnown := [(d.classification,FactStatus.established),(concentrated,.established),
    (named.basis,.established),(named.property.kind,.established),(named.property.property,.established),
    (named.member.membership,.established)]
  let assess := fun samples => (named.evaluate articlePreparedWindows basis allKnown samples).toOption
  let wrongKey := {named.quantity.key with instanceId := {event with instant := day+1}}
  let otherEvent := {named.quantity.key with instanceId := {event with event := ⟨"fixture.otherCase"⟩}}
  let wrongOccurrence := {named.quantity.key with occurrence := speechProperty.id}
  let earlier ← (db.atEdition (article139.key `localProceedings) .enacted1982).toOption
  let wrongSite := {named.quantity.key with site := earlier.record.site}
  guard (assess [] == some .undetermined &&
    assess [(wrongKey,count 2)] == some .undetermined &&
    assess [(wrongSite,count 2)] == some .undetermined &&
    assess [(wrongOccurrence,count 2)] == some .undetermined &&
    assess [(otherEvent,count 2)] == some .undetermined &&
    (named.evaluate articlePreparedWindows {basis with subject := "fixture.otherDocument"} allKnown
      [(named.quantity.key,count 2)]).toOption == some .undetermined &&
    assess [(named.quantity.key,count 1),(named.quantity.key,count 2)] == some .undetermined &&
    assess [(named.quantity.key,{count 2 with caseKey := "other.case"})] == some .undetermined &&
    assess [(named.quantity.key,{count 2 with unit := .calendarDay})] == some .undetermined &&
    (df.scopedNominalRequirements d speechProperty.cursor scriptProperty.cursor record writing).toOption.isNone)
  return true

#guard regionalControls == some true
end CheckArticle139
CNLAW-END-TESTS -/
