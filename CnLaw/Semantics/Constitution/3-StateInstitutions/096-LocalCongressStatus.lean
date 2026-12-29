import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大的机关地位及常委会的设立 -/
namespace CnLaw.Semantics.Constitution.LocalCongressStatus
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article96
  retained_from .enacted1982
  source 96
  where
  | S localStatus source "1"  -- AI 层级原文：句子｜地方各级人民代表大会是地方国家权力机关。
    | NOUN "地方各级人民代表大会" .nsubj =>
        use_term powerOrgans.localCongressTerm as body =>
          { explanation := "地方各级人大，不含全国人大或同级政府。" }
    | AUX "是" .cop => model classification : NKind := .definition => { explanation := "确认机关地位，未列举具体职权。" }
    | NOUN as statusFrame  -- AI 层级原文：名词短语｜地方国家权力机关
      | NOUN "地方" .nmod =>
          use_term powerOrgans.localLevelTerm as level =>
            { explanation := "限定国家权力机关为地方层次，不能推得全国最高地位。" }
      | NOUN  -- AI 层级原文：名词短语｜国家权力机关
        | NOUN "国家权力" .compound =>
            use_term powerOrgans.statePowerTerm =>
              model power := powerOrgans.statePower =>
                { explanation := "与第二条同指国家权力。" }
        | NOUN "机关" => model kind := powerOrgans.organKind => { explanation := "承接第二条的行权机关类别。" }
    | PUNCT "。"

  | S localStanding source "2"  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会设立常务委员会。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" export_term countyRankTerm =>
            model threshold : ObjectId := ⟨"cn.rank.local.county"⟩ =>
              { explanation := "层级标准，不等同于县这一行政区划类别。" }
        | ADP "以上" .nmod =>
            model inclusive : ObjectId := ⟨"relation.rank.atLeast"⟩ =>
              { explanation := "包含本级。具体单位是否达到该级要有依据。" }
        | PART "的" .case, { explanation := "仅限本句设立常委会的主体。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm as body =>
            { explanation := "受县级以上限定的地方人大。" }
    | VERB as establishmentFrame  -- AI 层级原文：动词短语｜设立常务委员会
      | VERB "设立" =>
          use_term ordinaryLocal.establishLocalTerm as establish =>
            { explanation := "设立规则不证明某地已经设立。" }
      | NOUN "常务委员会" .obj export_term localCommitteeTerm =>
          model committee : ObjectId := ⟨"cn.organ.localCongress.standingCommittee"⟩ =>
            { explanation := "本级地方人大的常委会，不是全国人大常委会。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCongressStatus

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»

namespace CheckOrg96
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence LocalCongressStatus
open CnLawNational.N.Constitution.S001
private def registry96 := (History.registryFor [GeneralPrinciple.article2,LocalInstitutions.article95,LocalCongressStatus.article96]).toOption
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article96] article96 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_208.rules.map (·.kind) == [.definition] && rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_208.rules else i_209.rules
      rules.map (·.quote) == [r.source.quotation]
private def statusGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (NKind × ObjectRef × ObjectId × ObjectId × ObjectId) := do

  let db ← registry96
  let s ← (db.atEdition (article96.key `localStatus) edition).toOption
  let root ← loc s `localStatus
  let head ← loc s `localStatus.statusFrame
  return (← (← root.role .cop).modality,← refAt (← root.role .nsubj),
    ← idAt (← qualifier head .nmod),← idAt (← qualifier head .compound),← idAt head)
private def standingGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × ObjectId) := do

  let db ← registry96
  let s ← (db.atEdition (article96.key `localStanding) edition).toOption
  let f ← (← loc s `localStanding.establish).predication.toOption
  let rank ← qualifier f.subject .nmod
  return (← refAt f.subject,← idAt (← qualifier rank .nmod),← idAt rank,← idAt f.predicate,← idAt f.object)
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    statusGeometry? edition == some (.definition, .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩,
      ⟨"cn.constitution.localLevel"⟩,⟨"cn.constitution.statePower"⟩,⟨"cn.constitution.statePowerOrgan"⟩) &&
    standingGeometry? edition == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩,
      ⟨"relation.rank.atLeast"⟩,⟨"cn.rank.local.county"⟩,⟨"cn.action.establishLocalOrgan"⟩,
      ⟨"cn.organ.localCongress.standingCommittee"⟩)

-- Independent case evidence uses actual source geometry for every legal
-- operand; missing classification/rank/establishment evidence is unchanged.
private def instanceAt (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (institution place : ObjectId) : Option Bool := do
  let some (kind,body,level,power,relation) := statusGeometry? .amended2018 | none
  guard (kind == .definition && facts.classificationAt institution body == some true)
  let .category system cat := body | none
  facts.answer relation [(⟨"role.institution"⟩,institution),(⟨"role.place"⟩,place),
    (⟨"role.organSystem"⟩,system),(⟨"role.organKind"⟩,cat),(⟨"role.level"⟩,level),(⟨"role.power"⟩,power)]

private def appliesAt (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (institution : ObjectId) : Option Bool := do
  let some (body,inclusive,threshold,_,_) := standingGeometry? .amended2018 | none
  guard (facts.classificationAt institution body == some true)
  let .category system kind := body | none
  facts.answer inclusive [(⟨"role.institution"⟩,institution),(⟨"role.organSystem"⟩,system),
    (⟨"role.organKind"⟩,kind),(⟨"role.threshold"⟩,threshold)]

private def establishmentAt (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (institution committee : ObjectId) : Option Bool := do
  let some (_,_,_,action,kind) := standingGeometry? .amended2018 | none
  guard (appliesAt facts institution == some true)
  facts.answer action [(⟨"role.institution"⟩,institution),(⟨"role.committee"⟩,committee),
    (⟨"role.organKind"⟩,kind)]

#guard Id.run do
  let some db := registry96 | return false
  let .ok s := db.atEdition (article96.key `localStanding) .amended2018 | return false
  let some (_,inclusive,threshold,establish,committeeKind) := standingGeometry? .amended2018 | return false
  let some (_,_,level,power,kind) := statusGeometry? .amended2018 | return false
  let owner : ObjectId := ⟨"fixture.local.congress"⟩
  let other : ObjectId := ⟨"fixture.other"⟩
  let committee : ObjectId := ⟨"fixture.local.committee"⟩
  let reading := stated s
  let observe (roles : List (ObjectId × ObjectId)) (relation : ObjectId) (value : Bool) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨owner, [], [⟨owner, relation, value, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let system : ObjectId := ⟨"cn.classification.state-organ"⟩
  let rank := fun who kind => observe [(⟨"role.institution"⟩, who), (⟨"role.organSystem"⟩, system), (⟨"role.organKind"⟩, kind),
    (⟨"role.threshold"⟩, threshold)] inclusive
  let done := observe [(⟨"role.institution"⟩, owner), (⟨"role.committee"⟩, committee),
    (⟨"role.organKind"⟩, committeeKind)] establish true
  let life := CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.life"⟩ owner
    ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let membership := fun sys untilDay => CnLaw.Objects.RelationClaims.classificationRecord
    ⟨"fixture.class"⟩ sys owner ⟨"prc.local_people_congress"⟩
    ⟨fun (d : Nat) => d < untilDay⟩ (.recorded reading.source) true
  let evidence := fun rows => (⟨20201201, [⟨inclusive, [reading], []⟩,
    ⟨CnLaw.Objects.RelationClaims.classificationKey, [reading], []⟩,
    ⟨kind, [reading], []⟩, ⟨establish, [reading], []⟩], rows, fun _ _ => true⟩ :
      RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
  let facts := fun rows => evidence (life :: membership system 20201202 :: rows)
  let ok := rank owner ⟨"prc.local_people_congress"⟩ true
  let check := fun rows => establishmentAt (facts rows) owner committee
  let withProof := fun extra => establishmentAt (evidence (ok :: done :: extra)) owner committee
  let place : ObjectId := ⟨"fixture.place"⟩
  let status := observe [(⟨"role.institution"⟩, owner), (⟨"role.place"⟩, place),
    (⟨"role.organSystem"⟩, system), (⟨"role.organKind"⟩, ⟨"prc.local_people_congress"⟩),
    (⟨"role.level"⟩, level), (⟨"role.power"⟩, power)] kind true
  return instanceAt (facts [status]) owner place == some true &&
    instanceAt (facts [status]) other place == none &&
    instanceAt (evidence [life,status]) owner place == none &&
    withProof [life, membership system 20201202] == some true &&
    withProof [life, membership ⟨"cn.classification.administrative-division"⟩ 20201202] == none &&
    withProof [life, membership system 20201201] == none &&
    withProof [membership system 20201202] == none &&
    appliesAt (facts [ok]) owner == some true &&
    appliesAt (facts [rank owner ⟨"prc.local_people_congress"⟩ false]) owner == some false &&
    check [ok,done] == some true && check [ok] == none && check [done] == none &&
    check [rank owner ⟨"prc.local_people_government"⟩ true,done] == none &&
    check [rank other ⟨"prc.local_people_congress"⟩ true,done] == none &&
    establishmentAt (facts [ok,done]) owner other == none
end CheckOrg96
CNLAW-END-TESTS -/
