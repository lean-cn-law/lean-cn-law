import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-! # 地方性法规的制定、备案和批准 -/
namespace CnLaw.Semantics.Constitution.LocalLegislation
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article100
  retained_from .enacted1982
  source 100
  where
  | S provinceLegislation source "1"
    | NOUN
      | NOUN .adjunction
        | NOUN as areas
          | NOUN "省" => model province := divisionOutline.kindProvince
          | PUNCT "、"
          | NOUN "直辖市" .conj =>
              use_term divisionOutline.municipalityTerm as municipality
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term provinceLegislation.congress }
      | NOUN
        | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress => { explanation := "制定机关之一。" }
        | CCONJ "和"
        | NOUN .conj
          | PRON "它们的" => model owners := provinceLegislation.congress => { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    | VERB
      | ADP .adjunction
        | ADP "在", { explanation := "引出制定前提。", value := .term provinceLegislation.premise }
        | VERB
          | ADV "不" => model negate : SourceOperation := .booleanComplement => { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term provinceLegislation.conflict }
          | NOUN as standards
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj => use_term constitutionalSupremacy.administrativeRegulationTerm as admin =>
                { explanation := "行政法规与法律分列。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" => model discretion := (.permission : NKind) => { explanation := "制定许可，不证明已制定。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as instrument =>
          { explanation := "本款制定的文种。" }
    | PUNCT "，"
    | VERB .conj
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      | PROPN "全国人民代表大会常务委员会" =>
          use_term standing.npcscTerm as recipient =>
              { explanation := "备案机关。" }
      | VERB "备案" => model file : ObjectId := ⟨"cn.action.fileForRecord"⟩ => { explanation := "备案不等同批准。" }
    | PUNCT "。"

  | S cityLegislation source "2" retained_from .amended2018
    | NOUN
      | NOUN .adjunction
        | NOUN as eligibleCity
          | VERB .adjunction .acl
            | VERB "设" => model partition := localElection.partition => { explanation := "设区须按实际证据确认。" }
            | NOUN "区" .obj => model districts := localElection.districts => { explanation := "市所设的区。" }
            | PART "的", { explanation := "只限定本款所指的市。" }
          | NOUN "市" => model city := localElection.city => { explanation := "保留实际设区限定，不能仅凭市名识别。" }
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term cityLegislation.congress }
      | NOUN
        | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress => { explanation := "制定机关之一。" }
        | CCONJ "和"
        | NOUN .conj
          | PRON "它们的" => model owners := cityLegislation.congress => { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    | VERB
      | ADP .adjunction
        | ADP "在", { explanation := "引出制定前提。", value := .term cityLegislation.premise }
        | VERB
          | ADV "不" => model negate : SourceOperation := .booleanComplement => { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term cityLegislation.conflict }
          | NOUN as standards
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj => use_term constitutionalSupremacy.administrativeRegulationTerm as admin =>
                { explanation := "行政法规与法律分列。" }
            | CCONJ "和"
            | NOUN .conj
              | NOUN .adjunction
                | DET "本" =>
                    model own : ObjectId := ⟨"cn.scope.ownProvinceOrRegion"⟩ =>
                      { explanation := "限本市所属的省或自治区。" }
                | NOUN as superiors
                  | NOUN "省" => model province := divisionOutline.kindProvince => { explanation := "本省。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      use_term divisionOutline.autonomousRegionTerm as region =>
                        { explanation := "本自治区。" }
                | PART "的", { explanation := "限定比较基准的制定区域。", value := .term cityLegislation.own }
              | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as superiorLaw =>
                  { explanation := "上级地方性法规。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" => model discretion := (.permission : NKind) => { explanation := "制定许可，不证明已制定。" }
      | ADP "依照法律规定" .obl =>
          model basis := constitutionalSupremacy.nationalLaw =>
            { explanation := "本款另要求法律依据。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as instrument =>
          { explanation := "本款制定的文种。" }
    | PUNCT "，"
    | VERB .conj
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      | NOUN
        | DET "本" => model home := cityLegislation.own => { explanation := "本市所属区域。" }
        | NOUN as receivingAreas
          | NOUN "省" =>
              model receivingProvince := divisionOutline.kindProvince =>
                { explanation := "由省人大常委会批准。" }
          | PUNCT "、"
          | NOUN "自治区" .conj =>
              use_term divisionOutline.autonomousRegionTerm as receivingRegion =>
                { explanation := "由自治区人大常委会批准。" }
        | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as parentBody => { explanation := "接收机关的所属人大。" }
        | NOUN "常务委员会" =>
            use_term localStanding.localCommitteeTerm as recipient =>
              { explanation := "须核上级而非制定方的常委会。" }
      | VERB "批准" => model approval := powers.approvePlan => { explanation := "批准不能由备案代替。" }
      | ADP "后" => model after : ObjectId := ⟨"relation.time.after"⟩ => { explanation := "施行在批准之后。" }
      | VERB "施行" =>
          model implement : ObjectId := ⟨"cn.action.bringIntoEffect"⟩ =>
            { explanation := "获准不表示已施行。" }
    | PUNCT "。"


end CnLaw.Semantics.Constitution.LocalLegislation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«100-LocalLegislation»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution GeneralPrinciple LocalLegislation Tests.InstitutionEvidence
open CnLawNational.N.Constitution.S001
private def city100 : ObjectId := ⟨"cn.category.administrative-division.city"⟩
private def municipality100 : ObjectId := ⟨"cn.category.administrative-division.municipality"⟩
private def province100 : ObjectId := ⟨"cn.category.administrative-division.province"⟩
private def autonomous100 : ObjectId := ⟨"cn.category.administrative-division.autonomous-region"⟩
private def registry100 := (HistoricalCorpus.registryFor [Preamble.Paragraph13.preamble,GeneralPrinciple.article2,RuleOfLaw.article5,article30,CongressStatus.article57,
  StateInstitution.article62,LocalInstitutions.article95,LocalCongressStatus.article96,LocalDeputyElections.article97,article100]).toOption
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article100] article100 | return false
  return rows.length == 7 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_216.rules.map (·.kind) == [.permission] && i_217.rules.map (·.kind) == [.permission] &&
    rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_216.rules else i_217.rules
      String.join (rules.map (·.quote)) == r.source.quotation
#guard registry100.any fun db =>
  HistoricalCorpus.supportedEditions.filter (fun e => (db.atEdition (article100.key `cityLegislation) e).toOption.isSome) == [.amended2018] &&
  HistoricalCorpus.supportedEditions.all (fun e => (db.atEdition (article100.key `provinceLegislation) e).toOption.isSome)

-- The actual nominal head and restrictive relative predicate define the
-- evidentiary question. No city category is inferred from the noun spelling.
private def qualification100 {db : Registry Edition} {k : ProvisionId}
    (source : Selected db k) (area : ObjectId) (district : Option Bool) : Option FactStatus := do
  let n ← loc source `cityLegislation.eligibleCity
  let head ← n.nominalHead.toOption
  let [acl] ← (n.nominalDependents (· == .acl)).toOption | none
  let (verb,patient) ← (acl.relativeRelation .obj).toOption
  let actualVerb ← loc source `cityLegislation.partition
  let actualObject ← loc source `cityLegislation.districts
  let category ← loc source `cityLegislation.city
  guard (head.id == category.id && verb.id == actualVerb.id && patient.id == actualObject.id)
  let categoryId ← categoryAt administrativeDivisionSystem head
  let action ← verb.objectId.toOption
  let obj ← categoryAt administrativeDivisionSystem patient
  let wanted : FactKey ObjectId := ⟨source.record.site,verb.id,area,.relation area action obj⟩
  let evidence := district.map (fun b => [(wanted,FactStatus.ofBool b)]) |>.getD []
  return (FactStatus.ofBool (area == categoryId)).and (wanted.read evidence)
#guard (show Option Bool from do
  let db ← registry100
  let s ← (db.atEdition (article100.key `cityLegislation) .amended2018).toOption
  let n ← loc s `cityLegislation.eligibleCity
  let [acl] ← (n.nominalDependents (· == .acl)).toOption | none
  let wrong := s.record.tree.rows.zipIdx.map fun (r,i) => if i == acl.id then {r with grammar.dependency := some .obj} else r
  let tree ← certify wrong
  let override (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == article100.key `cityLegislation && e == .amended2018 then .ok ⟨s.record.site,tree⟩ else db.record id e
  let modified : Registry Edition := {db with record := override}
  let bad ← (modified.atEdition (article100.key `cityLegislation) .amended2018).toOption
  return qualification100 s city100 (some true) == some .established &&
    qualification100 s city100 (some false) == some .negated &&
    qualification100 s city100 none == some .undetermined &&
    qualification100 s municipality100 (some true) == some .negated &&
    tree.index.text == s.record.tree.index.text && !validate s s.record.site wrong &&
    (qualification100 bad city100 (some true)).isNone).getD false

-- Caller-side test projection, using only actual selected named source
-- occurrences. Distinct filing and approval operations remain separate;
-- the test does not infer any enactment, approval or fulfillment facts.
private def localCongressAt100 {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (c : Cursor s) : Option ObjectRef := do
  let [term] := c.node.row.grammar.references.filterMap (fun r => match r with | .exported n => some n | _ => none) | none
  let linked ← (c.resolve term).toOption
  let head ← c.nominalHead.toOption
  guard (head.id == c.id && linked.targetKey == GeneralPrinciple.article2.key `powerOrgans && c.node.row.value.isNone)
  let atom ← linked.origin.binding
  atom.referent <|> atom.identity.map ObjectRef.object
private def provinceRowsFrom100 (registry : Option (Registry Edition)) (e : Edition) : Option (List ObjectId × List (ObjectRef ⊕ ObjectId) × ObjectId × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article100.key `provinceLegislation) e).toOption
  let areas ← loc s `provinceLegislation.areas
  let group ← areas.coordination
  let allowed ← group.members.mapM (categoryAt administrativeDivisionSystem)
  let congress ← loc s `provinceLegislation.congress
  let committee ← loc s `provinceLegislation.committee
  let body ← localCongressAt100 congress
  let board ← committee.objectId.toOption
  let recipient ← loc s `provinceLegislation.recipient
  let file ← loc s `provinceLegislation.file
  let [term] := recipient.node.row.grammar.references.filterMap (fun r => match r with | .exported n => some n | _ => none) | none
  let linked ← (recipient.resolve term).toOption
  let head ← recipient.nominalHead.toOption
  guard (head.id == recipient.id && linked.targetKey == CongressStatus.article57.key `standing && recipient.node.row.value.isNone)
  let atom ← linked.origin.binding
  let .object recipientId ← atom.referent <|> atom.identity.map ObjectRef.object | none
  return (allowed,[.inl body,.inr board],recipientId,← file.objectId.toOption)
-- Filing reads only these exact legal sources: Article100 (procedure), Article30
-- (area category), Article2 (congress), Article96 (local committee), Article57
-- (national recipient). Other registry records have no part in this query.
private def filingRegistry100 := (HistoricalCorpus.registryFor [GeneralPrinciple.article2,article30,CongressStatus.article57,
  LocalCongressStatus.article96,article100]).toOption
private def provinceRows100 (e : Edition) := provinceRowsFrom100 filingRegistry100 e
private def filing100 (e : Edition) (area : ObjectId) (actor : ObjectRef ⊕ ObjectId) : Option (ObjectId × ObjectId) := do
  let (areas,actors,recipient,file) ← provinceRows100 e
  if areas.contains area && actors.contains actor then some (recipient,file) else none
private def cityProcedure100 {db : Registry Edition} {k : ProvisionId} (s : Selected db k)
    (edition : Edition) (area : ObjectId) (district : Option Bool) (actor : ObjectRef ⊕ ObjectId) (parent : ObjectId) :
    Option (ObjectId × ObjectId × ObjectId × ObjectId) := do
  let original ← registry100
  let actual ← (original.atEdition (article100.key `cityLegislation) edition).toOption
  guard (s.record.site == actual.record.site && validate actual s.record.site s.record.tree.rows)
  guard (qualification100 s area district == some .established)
  let congress ← loc s `cityLegislation.congress
  let committee ← loc s `cityLegislation.committee
  let body ← localCongressAt100 congress
  let board ← committee.objectId.toOption
  let areas ← loc s `cityLegislation.receivingAreas
  let group ← areas.coordination
  let parents ← group.members.mapM (categoryAt administrativeDivisionSystem)
  guard (parents.contains parent && [Sum.inl body,Sum.inr board].contains actor)
  let modality ← loc s `cityLegislation.discretion
  guard (modality.modality == some .permission)
  let basis ← loc s `cityLegislation.basis
  let enact ← loc s `cityLegislation.enact
  let instrument ← loc s `cityLegislation.instrument
  let submit ← loc s `cityLegislation.submit
  let home ← loc s `cityLegislation.home
  let own ← loc s `cityLegislation.own
  let receivingBody ← loc s `cityLegislation.parentBody
  guard (localCongressAt100 receivingBody == some body)
  let recipient ← loc s `cityLegislation.recipient
  let approval ← loc s `cityLegislation.approval
  let after ← loc s `cityLegislation.after
  let implement ← loc s `cityLegislation.implement
  guard (basis.objectId.toOption == some ⟨"cn.legal.nationalLaw"⟩ &&
    enact.objectId.toOption == some ⟨"cn.action.enactLocalRegulation"⟩ &&
    instrument.objectId.toOption == some ⟨"cn.legal.localRegulation"⟩ &&
    submit.objectId.toOption == some ⟨"cn.action.submitLocalRegulation"⟩ && home.objectId.toOption == own.objectId.toOption &&
    submit.id < recipient.id && recipient.id < approval.id && approval.id < after.id && after.id < implement.id)
  return (← recipient.objectId.toOption,← approval.objectId.toOption,← after.objectId.toOption,← implement.objectId.toOption)
#guard (show Option Bool from do
  let db ← registry100
  let s ← (db.atEdition (article100.key `cityLegislation) .amended2018).toOption
  let p ← (db.atEdition (article100.key `provinceLegislation) .amended2018).toOption
  let body : ObjectRef ⊕ ObjectId := .inl (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩)
  let committee : ObjectId := ⟨"cn.organ.localCongress.standingCommittee"⟩
  let consent := fun flag actor parent => cityProcedure100 s .amended2018 city100 flag actor parent
  let target := some (committee,(⟨"cn.action.approve"⟩ : ObjectId),(⟨"relation.time.after"⟩ : ObjectId),(⟨"cn.action.bringIntoEffect"⟩ : ObjectId))
  let filing := filing100 .amended2018
  guard (HistoricalCorpus.supportedEditions.all (fun e => (provinceRows100 e).isSome &&
    provinceRows100 e == provinceRowsFrom100 registry100 e))
  return filing province100 body == some (⟨"cn-npcsc"⟩,⟨"cn.action.fileForRecord"⟩) &&
    filing municipality100 (.inr committee) == filing province100 body && filing autonomous100 body == none &&
    consent (some true) (.inr committee) province100 == target && consent (some true) body autonomous100 == target &&
    consent none body province100 == none && consent (some false) body province100 == none &&
    consent (some true) body municipality100 == none && consent (some true) (.inr ⟨"cn-npcsc"⟩) province100 == none &&
    (cityProcedure100 s .amended2018 municipality100 (some true) body province100).isNone &&
    (cityProcedure100 s .enacted1982 city100 (some true) body province100).isNone &&
    (cityProcedure100 p .amended2018 city100 (some true) body province100).isNone).getD false

-- The selected standards and explicitly bounded local standard are read
-- from their actual source nodes. The common dated relation evidence API,
-- not an independently authored callback, answers the case question.
private def conflictGeometry100 {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (owner : Lean.Name) : Option (ObjectId × List ObjectId × Option (ObjectId × ObjectId × List ObjectId)) := do
  let standards ← loc s (owner ++ `standards)
  let group ← standards.coordination
  let negate ← loc s (owner ++ `negate)
  let conflict ← loc s (owner ++ `conflict)
  let verb ← conflict.parent?
  guard (verb.node.start ≤ standards.node.start && standards.id ≤ verb.id &&
    verb.node.start ≤ negate.id && negate.id ≤ verb.id && negate.operation.toOption == some .booleanComplement)
  let relation ← conflict.objectId.toOption
  let mut broad := []
  let mut regional := none
  for member in group.members do
    if owner == `cityLegislation then
      let localStandard ← loc s `cityLegislation.superiorLaw
      if member.node.start ≤ localStandard.id && localStandard.id ≤ member.id then
        let scope ← loc s `cityLegislation.own
        let tuple ← loc s `cityLegislation.superiors
        let classes ← tuple.coordination
        guard (member.node.start ≤ scope.id && scope.id ≤ member.id && member.node.start ≤ tuple.node.start && tuple.id ≤ member.id)
        let categoryIds ← classes.members.mapM (categoryAt administrativeDivisionSystem)
        regional := some (← localStandard.objectId.toOption,← scope.objectId.toOption,categoryIds)
        continue
    broad := broad ++ [← member.objectId.toOption]
  guard (broad.length == 3 && (regional.isSome == (owner == `cityLegislation)))
  return (relation,broad,regional)
private def answerGeometry100
    (geometry : ObjectId × List ObjectId × Option (ObjectId × ObjectId × List ObjectId)) (facts : RelationClaims.EvidenceAt Nat)
    (actor place draft standard : ObjectId) (superior : Option (ObjectId × ObjectId)) : Option Bool := do
  let (relation,broad,regional) := geometry
  let roles : List (ObjectId × ObjectId) := [(⟨"role.author"⟩,actor),(⟨"role.place"⟩,place),(⟨"role.draft"⟩,draft),(⟨"role.standard"⟩,standard)]
  match superior with
  | none =>
    if broad.contains standard then (facts.answer relation roles).map not else none
  | some (kind,region) => do
    let some (localStandard,scope,classes) := regional | none
    if standard == localStandard && classes.contains kind then
      (facts.answer relation (roles ++ [(scope,region),(⟨"role.regionKind"⟩,kind)])).map not
    else none
private def conflictAnswer100 {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (owner : Lean.Name) (facts : RelationClaims.EvidenceAt Nat)
    (actor place draft standard : ObjectId) (superior : Option (ObjectId × ObjectId)) : Option Bool := do
  let geometry ← conflictGeometry100 s owner
  answerGeometry100 geometry facts actor place draft standard superior
#guard (show Option Bool from do
  let db ← registry100
  let s ← (db.atEdition (article100.key `cityLegislation) .amended2018).toOption
  let actor : ObjectId := ⟨"test.local"⟩
  let city : ObjectId := ⟨"test.city"⟩
  let regionId : ObjectId := ⟨"test.region"⟩
  let draft : ObjectId := ⟨"test.draft"⟩
  let law : ObjectId := ⟨"cn.legal.localRegulation"⟩
  let pred : ObjectId := ⟨"cn.constitution.art5.constitutionalConflict"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.author"⟩, actor), (⟨"role.place"⟩, city),
    (⟨"role.draft"⟩, draft), (⟨"role.standard"⟩, law),
    (⟨"cn.scope.ownProvinceOrRegion"⟩, regionId), (⟨"role.regionKind"⟩, province100)]
  let reading := stated s
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,⟨draft, [], [⟨draft, pred, false, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let evidence : RelationClaims.EvidenceAt Nat := ⟨20201201, [⟨pred, [reading], []⟩], [row], fun _ _ => true⟩
  let query := conflictAnswer100 s `cityLegislation evidence actor city
  return query draft law (some (province100, regionId)) == some true && query draft law none == none &&
    query draft law (some (province100, city)) == none && query draft law (some (autonomous100, regionId)) == none &&
    query city law (some (province100, regionId)) == none).getD false

-- The two original rfl proofs exposed named generated operations through the
-- sentence model. The new checks expose the same actual named source data
-- through selected geometry, not equality of obsolete generated closures.
private def provinceConflictFrom100 (registry : Option (Registry Edition)) (e : Edition) :
    Option (ObjectId × List ObjectId × Option (ObjectId × ObjectId × List ObjectId)) := do
  let db ← registry
  let s ← (db.atEdition (article100.key `provinceLegislation) e).toOption
  conflictGeometry100 s `provinceLegislation

-- Resolve the actual Article5 standards and its Preamble definition. Other
-- institutions do not supply any of the selected conflict fields.
private def conflictRegistry100 := (HistoricalCorpus.registryFor
  [Preamble.Paragraph13.preamble,RuleOfLaw.article5,article100]).toOption
private def provinceConflict100 := provinceConflictFrom100 conflictRegistry100 .amended2018
#guard HistoricalCorpus.supportedEditions.all fun e =>
  (provinceConflictFrom100 conflictRegistry100 e).isSome &&
  provinceConflictFrom100 conflictRegistry100 e == provinceConflictFrom100 registry100 e
private def originalStandards100 : List ObjectId := [⟨"cn.constitution"⟩,
  ⟨"cn.legal.nationalLaw"⟩,⟨"cn.legal.administrativeRegulation"⟩]
private def originalActors100 : List (ObjectRef ⊕ ObjectId) := [
  .inl (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩),
  .inr ⟨"cn.organ.localCongress.standingCommittee"⟩]
private theorem provinceConflictExact100 : provinceConflict100 =
    some (⟨"cn.constitution.art5.constitutionalConflict"⟩,originalStandards100,none) := by decide +kernel
private theorem provinceProcedureExact100 : provinceRows100 .amended2018 =
    some ([province100,municipality100],originalActors100,⟨"cn-npcsc"⟩,⟨"cn.action.fileForRecord"⟩) := by decide +kernel
-- Arbitrary evidence and arbitrary role-bound arguments, not a finite
-- example. Reuse the common evidence reader after one checked geometry.
example (facts : RelationClaims.EvidenceAt Nat) (actor place draft standard : ObjectId) :
    provinceConflict100.bind (fun geometry => answerGeometry100 geometry facts actor place draft standard none) =
      (if originalStandards100.contains standard then
        (facts.answer ⟨"cn.constitution.art5.constitutionalConflict"⟩
          [(⟨"role.author"⟩,actor),(⟨"role.place"⟩,place),(⟨"role.draft"⟩,draft),(⟨"role.standard"⟩,standard)]).map not
        else none) := by
  rw [provinceConflictExact100]
  rfl
example (area : ObjectId) (actor : ObjectRef ⊕ ObjectId) :
    filing100 .amended2018 area actor =
      if [province100,municipality100].contains area && originalActors100.contains actor then
        some (⟨"cn-npcsc"⟩,⟨"cn.action.fileForRecord"⟩) else none := by
  unfold filing100
  rw [provinceProcedureExact100]
  rfl
#guard (show Option Bool from do
  let db ← registry100
  let s ← (db.atEdition (article100.key `cityLegislation) .amended2018).toOption
  let n ← loc s `cityLegislation.eligibleCity
  let head ← n.nominalHead.toOption
  let c ← loc s `cityLegislation.city
  let data ← conflictGeometry100 s `cityLegislation
  let root ← loc s `cityLegislation
  return root.id == s.record.tree.index.nodes.size - 1 && head.id == c.id && data.2.2.isSome &&
    categoryAt administrativeDivisionSystem head == some city100).getD false

-- Preserve the complete old province procedure, not only its filing suffix.
private def provinceOperationsFrom100 (registry : Option (Registry Edition)) (e : Edition) :
    Option (NKind × ObjectId × ObjectId × ObjectId × ObjectId × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article100.key `provinceLegislation) e).toOption
  let discretion ← loc s `provinceLegislation.discretion
  let modal ← discretion.modality
  let enact ← loc s `provinceLegislation.enact
  let instrument ← loc s `provinceLegislation.instrument
  let submit ← loc s `provinceLegislation.submit
  let recipient ← loc s `provinceLegislation.recipient
  let file ← loc s `provinceLegislation.file
  guard (discretion.id < enact.id && enact.id < instrument.id && instrument.id < submit.id && submit.id < recipient.id && recipient.id < file.id)
  return (modal,← enact.objectId.toOption,← instrument.objectId.toOption,← submit.objectId.toOption,← recipient.objectId.toOption,← file.objectId.toOption)
-- The operation sequence reads the actual local-regulation term and the
-- Article57 registered filing recipient, rather than unrelated legal sources.
private def operationRegistry100 := (HistoricalCorpus.registryFor
  [RuleOfLaw.article5,CongressStatus.article57,article100]).toOption
private def provinceOperations100 := provinceOperationsFrom100 operationRegistry100 .amended2018
#guard HistoricalCorpus.supportedEditions.all fun e =>
  (provinceOperationsFrom100 operationRegistry100 e).isSome &&
  provinceOperationsFrom100 operationRegistry100 e == provinceOperationsFrom100 registry100 e
private def expectedOperations100 : NKind × ObjectId × ObjectId × ObjectId × ObjectId × ObjectId :=
  (.permission,⟨"cn.action.enactLocalRegulation"⟩,⟨"cn.legal.localRegulation"⟩,⟨"cn.action.submitLocalRegulation"⟩,⟨"cn-npcsc"⟩,⟨"cn.action.fileForRecord"⟩)
private theorem provinceOperationsExact100 : provinceOperations100 = some expectedOperations100 := by decide +kernel
private def procedure100 (area : ObjectId) (actor : ObjectRef ⊕ ObjectId) := do
  let _ ← filing100 .amended2018 area actor
  provinceOperations100
example (area : ObjectId) (actor : ObjectRef ⊕ ObjectId) : procedure100 area actor =
    if [province100,municipality100].contains area && originalActors100.contains actor then some expectedOperations100 else none := by
  unfold procedure100 filing100
  rw [provinceProcedureExact100,provinceOperationsExact100]
  -- Keep the actual Bool test unreduced; avoid simp's contains-to-membership conversion.
  change (if [province100,municipality100].contains area && originalActors100.contains actor then
      some ((⟨"cn-npcsc"⟩ : ObjectId),(⟨"cn.action.fileForRecord"⟩ : ObjectId)) else none).bind (fun _ => some expectedOperations100) = _
  split <;> rfl
CNLAW-END-TESTS -/
