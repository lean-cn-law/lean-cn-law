import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment
import CnLaw.Kernel.OrganizationIdentity
import CnLaw.Semantics.Shared.OpenEnumeration
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 地方国家机关及自治组织的类别（第95、96、103、105、109、111、112条）

具体地方机关的身份须由已核定的行政区域、机关档案和适用法源确定；
本文件统一法律规定的机关类别，不为全国每个地方预造机关实例。
各级人民代表大会、人民政府及常委会是不同组织，民族自治地方的自治机关
是其中人大、政府在特定地域依法履职的身份，不额外创设第三个机关。
居民委员会、村民委员会是基层群众性自治组织，不是地方人民政府。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw CnLaw.Organization

/-! ## 第96条：地方各级人民代表大会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def localCongressType : OrgType := ⟨"prc.local_people_congress"⟩

@[legal_model] def localCongressClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 96 "1" "地方各级人民代表大会是地方国家权力机关。"
     methods := [.literal]
     conclusion := "地方各级人民代表大会为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, localCongressType⟩

@[legal_model, legal_organization] def localCongressNames : IdentityNames localCongressClass :=
  ⟨["地方各级人民代表大会"], by decide, by decide, by decide, true, []⟩

/-! ## 第105条：地方各级人民政府 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def localGovernmentType : OrgType := ⟨"prc.local_people_government"⟩

@[legal_model] def localGovernmentClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
     methods := [.literal]
     conclusion := "地方各级人民政府为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。"
     supporting := [⟨constitutionFamily.source .amended2018 91 "1" "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。",.relatedProvision,"审计条文对地方政府的称谓。 "⟩] }, localGovernmentType⟩

@[legal_model, legal_organization] def localGovernmentNames : IdentityNames localGovernmentClass :=
  ⟨["地方各级人民政府","地方各级政府"], by decide, by decide, by decide, true, []⟩

/-! ## 第103条：县级以上的地方各级人民代表大会常务委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def localStandingCommitteeType : OrgType := ⟨"prc.local_people_congress_standing_committee"⟩

@[legal_model] def localStandingCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 103 "1" "县级以上的地方各级人民代表大会常务委员会由主任、副主任若干人和委员若干人组成，对本级人民代表大会负责并报告工作。"
     methods := [.literal]
     conclusion := "县级以上的地方各级人民代表大会常务委员会为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, localStandingCommitteeType⟩

@[legal_model, legal_organization] def localStandingCommitteeNames : IdentityNames localStandingCommitteeClass :=
  ⟨["县级以上的地方各级人民代表大会常务委员会","地方各级人民代表大会常务委员会"], by decide, by decide, by decide, true, []⟩

/-! ## 第109条：地方各级审计机关 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def localAuditType : OrgType := ⟨"prc.local_audit_organ"⟩

@[legal_model] def localAuditClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 109 "1" "县级以上的地方各级人民政府设立审计机关。地方各级审计机关依照法律规定独立行使审计监督权，对本级人民政府和上一级审计机关负责。"
     methods := [.literal]
     conclusion := "地方各级审计机关为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, localAuditType⟩

@[legal_model, legal_organization] def localAuditNames : IdentityNames localAuditClass :=
  ⟨["地方各级审计机关"], by decide, by decide, by decide, false, []⟩

/-! ## 第111条：居民委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def residentCommitteeType : OrgType := ⟨"prc.residents_committee"⟩

@[legal_model] def residentCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "1" "城市和农村按居民居住地区设立的居民委员会或者村民委员会是基层群众性自治组织。居民委员会、村民委员会的主任、副主任和委员由居民选举。居民委员会、村民委员会同基层政权的相互关系由法律规定。"
     methods := [.literal]
     conclusion := "居民委员会为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, residentCommitteeType⟩

@[legal_model, legal_organization] def residentCommitteeNames : IdentityNames residentCommitteeClass :=
  ⟨["居民委员会"], by decide, by decide, by decide, false, []⟩

/-! ## 第111条：村民委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def villageCommitteeType : OrgType := ⟨"prc.villagers_committee"⟩

@[legal_model] def villageCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "1" "城市和农村按居民居住地区设立的居民委员会或者村民委员会是基层群众性自治组织。居民委员会、村民委员会的主任、副主任和委员由居民选举。居民委员会、村民委员会同基层政权的相互关系由法律规定。"
     methods := [.literal]
     conclusion := "村民委员会为本条明确的法定组织类别。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, villageCommitteeType⟩

@[legal_model, legal_organization] def villageCommitteeNames : IdentityNames villageCommitteeClass :=
  ⟨["村民委员会"], by decide, by decide, by decide, false, []⟩

/-! ## 第111条第一款：基层群众性自治组织 -/

/-- 这是可复用的上位法定组织类别，不是全国所有居民委员会、村民委员会
共同组成的一个具名机关，也不是基层国家政权。 -/
@[legal_model] def grassrootsAutonomyType : OrgType := ⟨"prc.grassroots_mass_autonomy"⟩

@[legal_model] def grassrootsAutonomyClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "1" "城市和农村按居民居住地区设立的居民委员会或者村民委员会是基层群众性自治组织。居民委员会、村民委员会的主任、副主任和委员由居民选举。居民委员会、村民委员会同基层政权的相互关系由法律规定。"
     methods := [.literal]
     conclusion := "基层群众性自治组织为居民委员会、村民委员会的明示共同类别。"
     scopeNote := "类别不等于实际机关身份或具体权限；不从此款推定其他组织必然属于或不属于该类别。" }, grassrootsAutonomyType⟩

@[legal_model, legal_organization] def grassrootsAutonomyNames : IdentityNames grassrootsAutonomyClass :=
  ⟨["基层群众性自治组织"], by decide, by decide, by decide, false, []⟩

/-- 明确两种委员会的归类。其他类别不是本款明确的肯定对象，
须另有法律依据，故保留未定；不能用这段原文作全体组织的封闭世界分类。 -/
@[legal_model] def grassrootsAutonomyMembership (kind parent : OrgType) : FactStatus :=
  if parent == grassrootsAutonomyType && (kind == residentCommitteeType || kind == villageCommitteeType) then .established
  else .undetermined

@[legal_versioned_model] def grassrootsAutonomyMembershipVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => grassrootsAutonomyMembership) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 111 "1" grassrootsAutonomyClass.quotation
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "各核引版的居民委员会或村民委员会属于基层群众性自治组织。"
                       scopeNote := "逐版核对正文；仅归类，不推断其他组织的地位、个案成员身份或行政权限。" }) ()
  ] (namedProjections := [(.amended2018,"grassrootsAutonomyMembershipBinding")])

example : grassrootsAutonomyMembership residentCommitteeType grassrootsAutonomyType = .established ∧
    grassrootsAutonomyMembership villageCommitteeType grassrootsAutonomyType = .established := by decide

example : grassrootsAutonomyMembership localGovernmentType grassrootsAutonomyType = .undetermined := by decide

/-- 归类对照独立检查定义记录的两个主体、被归入的法定类别及
按居民居住地区设立这一限定。另两条职务选举、组织关系记录不当成已核验内容。 -/
@[legal_model] def grassrootsSuperclasses : LegalModel (List OrgType) :=
  ⟨grassrootsAutonomyClass.reading,[grassrootsAutonomyType]⟩

@[legal_model] def grassrootsSuperclassesMapping : LegalModel.EnumerationMapping grassrootsSuperclasses :=
  ⟨[("基层群众性自治组织",[grassrootsAutonomyType])], by decide, by decide, by decide, by decide⟩

@[norm_projection] def grassrootsClassProjection : LegalModel.EnumerationProjection grassrootsSuperclasses :=
  { relation := .composition, paragraphRelations := [.composition,.procedure,.other]
    actor := "居民委员会、村民委员会"
    prerequisites := ["城市和农村按居民居住地区设立"]
    decode := fun text => (text.dropPrefix? "是").bind (fun term => grassrootsSuperclassesMapping.decode term.toString)
    variants := [(fun t => t.replace "基层群众性自治组织" "地方国家行政机关",none)]
    wrongActors := ["居民委员会"], auditModelOmissions := true }

/-! ## 第111条第一款：自治组织职务的选举与基层政权关系 -/

/-- 三种明列职务，不从职务名称推定人数、资格或具体选举程序。 -/
@[legal_model, legal_non_action] inductive GrassrootsSeat where
  | chair | deputyChair | member
  deriving DecidableEq, Repr

@[legal_model] def grassrootsSeats : LegalModel (List GrassrootsSeat) :=
  ⟨{ source := grassrootsAutonomyClass.reading.source
     methods := [.literal]
     conclusion := "居民委员会、村民委员会的主任、副主任和委员均由居民选举。"
     scopeNote := "本款不设人数、任期、选举程序或个案投票有效性；具体规则另依各组织法。" },
   [.chair,.deputyChair,.member]⟩

@[legal_model] def grassrootsSeatsMapping : LegalModel.EnumerationMapping grassrootsSeats :=
  ⟨[("主任",[.chair]),("副主任",[.deputyChair]),("委员",[.member])],
    by decide, by decide, by decide, by decide⟩

/-- 只评价本款明示的产生方式与主体资格，不替代具体选举法定条件。
实际是否为该居民共同体的居民，以及是否完成有效程序，须另行查证。 -/
@[legal_model] def grassrootsElectionByResidents (kind : OrgType) (seat : GrassrootsSeat)
    (resident : FactStatus) : FactStatus :=
  if (kind == residentCommitteeType || kind == villageCommitteeType) &&
      grassrootsSeats.expected.contains seat then resident else .undetermined

@[legal_versioned_model] def grassrootsElectionVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => grassrootsElectionByResidents) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 111 "1" grassrootsSeats.quotation
      (fun source => {grassrootsSeats.reading with source := source}) ()
  ] (namedProjections := [(.amended2018,"grassrootsElectionBinding")])

@[legal_model] def grassrootsElectionAction :
    LegalModel CnLaw.Semantics.Shared.ActionVocabulary.Action :=
  ⟨grassrootsSeats.reading, .elect⟩

@[legal_auxiliary "完整主体分句的已核定职务词项语法，未知词项不猜测"]
def decodeGrassrootsSeats (text : String) : Option (List GrassrootsSeat) := do
  let roles ← text.dropPrefix? "居民委员会、村民委员会的"
  LegalModel.decodeCoveredClauses "、" grassrootsSeatsMapping.decode
    (roles.toString.replace "和" "、")

@[norm_projection] def grassrootsSeatProjection : LegalModel.EnumerationProjection grassrootsSeats :=
  { relation := .procedure, paragraphRelations := [.composition,.procedure,.other]
    focus := .subject "由居民选举", prerequisites := [], decode := decodeGrassrootsSeats
    variants := [(fun t => t.replace "主任、副主任和委员" "主任和委员",some false),
                 (fun t => t.replace "主任、副主任和委员" "委员、副主任和主任",some true),
                 (fun t => t.replace "居民委员会、村民委员会" "人民调解委员会",none)]
    wrongStatements := ["由人民政府任命"], auditModelOmissions := true }

/-- 基层政权是本款同自治组织发生法定关系的组织类别/角色。
并不把居民委员会或村民委员会归作基层国家政权，也不据此判断具体上下级关系。 -/
@[legal_model] def grassrootsStatePowerType : OrgType := ⟨"prc.grassroots_state_power"⟩
@[legal_model] def grassrootsStatePowerClass : LegalModel OrgType :=
  ⟨{ source := grassrootsAutonomyClass.reading.source
     methods := [.literal,.systematic]
     conclusion := "本款区分基层群众性自治组织与基层政权，二者相互关系由法律规定。"
     scopeNote := "具体机关的地域层级、组织身份、职权及关系由适用组织法及实际档案确定。" }, grassrootsStatePowerType⟩
@[legal_model, legal_organization] def grassrootsStatePowerNames : IdentityNames grassrootsStatePowerClass :=
  ⟨["基层政权"], by decide, by decide, by decide, false, []⟩

/-- 表示本款明确的法源保留：相互关系由法律规定。不能从本款自动推断
领导、监督、委托、协助等具体关系或权力；那是配套法律的独立模型。 -/
@[legal_model] def grassrootsRelationRequiresLaw (organ counterpart : OrgType) : FactStatus :=
  if (organ == residentCommitteeType || organ == villageCommitteeType) &&
      counterpart == grassrootsStatePowerType then .established else .undetermined

@[legal_versioned_model] def grassrootsRelationVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => grassrootsRelationRequiresLaw) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 111 "1" grassrootsStatePowerClass.quotation
      (fun source => {grassrootsStatePowerClass.reading with source := source}) ()
  ] (namedProjections := [(.amended2018,"grassrootsRelationBinding")])

@[legal_model] def grassrootsRelationCounterparts : LegalModel (List OrgType) :=
  ⟨grassrootsStatePowerClass.reading, [grassrootsStatePowerType]⟩
@[legal_model] def grassrootsRelationMapping : LegalModel.EnumerationMapping grassrootsRelationCounterparts :=
  ⟨[("基层政权",[grassrootsStatePowerType])], by decide, by decide, by decide, by decide⟩

@[norm_projection] def grassrootsRelationProjection : LegalModel.EnumerationProjection grassrootsRelationCounterparts :=
  { relation := .other, paragraphRelations := [.composition,.procedure,.other]
    focus := .subject "相互关系由法律规定", prerequisites := []
    decode := fun text => (text.dropPrefix? "居民委员会、村民委员会同").bind
      (fun term => grassrootsRelationMapping.decode term.toString)
    variants := [(fun t => t.replace "基层政权" "人民调解委员会",none)]
    wrongStatements := ["由基层政权自行决定"], auditModelOmissions := true }

example : grassrootsElectionByResidents residentCommitteeType .chair .undetermined = .undetermined := by decide
example : grassrootsRelationRequiresLaw villageCommitteeType grassrootsStatePowerType = .established := by decide

/-! ## 第111条：人民调解委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def mediationCommitteeType : OrgType := ⟨"prc.people_mediation_committee"⟩

@[legal_model] def mediationCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "2" "居民委员会、村民委员会设人民调解、治安保卫、公共卫生等委员会，办理本居住地区的公共事务和公益事业，调解民间纠纷，协助维护社会治安，并且向人民政府反映群众的意见、要求和提出建议。"
     methods := [.literal]
     conclusion := "第111条中“人民调解”与并列项共用“委员会”后缀，解释为人民调解委员会。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, mediationCommitteeType⟩

@[legal_model, legal_organization] def mediationCommitteeNames : IdentityNames mediationCommitteeClass :=
  ⟨["人民调解委员会"], by decide, by decide, by decide, false, [("人民调解委员会",["人民调解","委员会"])]⟩

/-! ## 第111条：治安保卫委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def securityCommitteeType : OrgType := ⟨"prc.grassroots_security_committee"⟩

@[legal_model] def securityCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "2" "居民委员会、村民委员会设人民调解、治安保卫、公共卫生等委员会，办理本居住地区的公共事务和公益事业，调解民间纠纷，协助维护社会治安，并且向人民政府反映群众的意见、要求和提出建议。"
     methods := [.literal]
     conclusion := "第111条中“治安保卫”与并列项共用“委员会”后缀，解释为治安保卫委员会。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, securityCommitteeType⟩

@[legal_model, legal_organization] def securityCommitteeNames : IdentityNames securityCommitteeClass :=
  ⟨["治安保卫委员会"], by decide, by decide, by decide, false, [("治安保卫委员会",["治安保卫","委员会"])]⟩

/-! ## 第111条：公共卫生委员会 -/

/-- 机关或组织类别，不等同于任何地域的具体实际组织。 -/
@[legal_model] def healthCommitteeType : OrgType := ⟨"prc.grassroots_health_committee"⟩

@[legal_model] def healthCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "2" "居民委员会、村民委员会设人民调解、治安保卫、公共卫生等委员会，办理本居住地区的公共事务和公益事业，调解民间纠纷，协助维护社会治安，并且向人民政府反映群众的意见、要求和提出建议。"
     methods := [.literal]
     conclusion := "第111条中“公共卫生”与并列项共用“委员会”后缀，解释为公共卫生委员会。"
     scopeNote := "不预设现实组织存在、其他职权或地域归属。" }, healthCommitteeType⟩

@[legal_model, legal_organization] def healthCommitteeNames : IdentityNames healthCommitteeClass :=
  ⟨["公共卫生委员会"], by decide, by decide, by decide, false, [("公共卫生委员会",["公共卫生","委员会"])]⟩

/-! ## 第111条第二款：设立下属委员会以及自治组织的职责 -/

/-- 宪法明列的委员会类别与后续各项事务分别记录。原文的“等委员会”
是开放的设立范围，不是一个可运转的具体机关，也不自动授予无名机构职权。
后半款表述的是居民委员会和村民委员会的整体职责；具体由哪个下属委员会
承担，需结合组织法、专项法或依法确定的分工。 -/
@[legal_model, legal_non_action] inductive GrassrootsDuty where
  | establish (kind : OrgType)
  | otherCommittees
  | handlePublicAffairs | handlePublicWelfare | mediateDisputes
  | assistPublicOrder | conveyOpinions | conveyRequests | submitSuggestions
  deriving DecidableEq, Repr

@[legal_model] def grassrootsDuties : List GrassrootsDuty :=
  [.establish mediationCommitteeType, .establish securityCommitteeType,
   .establish healthCommitteeType, .otherCommittees, .handlePublicAffairs,
   .handlePublicWelfare, .mediateDisputes, .assistPublicOrder,
   .conveyOpinions, .conveyRequests, .submitSuggestions]

@[legal_model] def grassrootsDutiesBinding : LegalModel (List GrassrootsDuty) :=
  ⟨{ source := constitutionFamily.source .amended2018 111 "2" "居民委员会、村民委员会设人民调解、治安保卫、公共卫生等委员会，办理本居住地区的公共事务和公益事业，调解民间纠纷，协助维护社会治安，并且向人民政府反映群众的意见、要求和提出建议。"
     methods := [.literal,.systematic]
     conclusion := "居民委员会、村民委员会明列三类下属委员会及开放设立范围；公共事务、公益事业、民间纠纷、协助治安、反映意见、要求和提出建议均为整体职责。"
     scopeNote := "各项职责的具体实施主体和分工并非由本款逐一分配。公共事务和公益事业限本居住地区；向人民政府反映、建议并不意味着政府决定权。" }, grassrootsDuties⟩

@[legal_model] def grassrootsDutiesMapping : LegalModel.EnumerationMapping grassrootsDutiesBinding :=
  ⟨[("人民调解",[.establish mediationCommitteeType]),
     ("治安保卫",[.establish securityCommitteeType]),
     ("公共卫生",[.establish healthCommitteeType]),
     ("等委员会",[.otherCommittees]),
     ("办理本居住地区的公共事务和公益事业",[.handlePublicAffairs,.handlePublicWelfare]),
     ("调解民间纠纷",[.mediateDisputes]),
     ("协助维护社会治安",[.assistPublicOrder]),
     ("并且向人民政府反映群众的意见、要求和提出建议",[.conveyOpinions,.conveyRequests,.submitSuggestions])],
    by decide, by decide, by decide, by decide⟩

/-- 比较端只能从完整已审定的分句识别具体事项。非明列的委员会不由
自然语言自动构造；尚未核定的分句保留未知，漏掉整句则减少对应的模型值。 -/
@[legal_auxiliary "完整分句解码；不添加法律权限"]
def decodeGrassrootsDuties (text : String) : Option (List GrassrootsDuty) :=
  let form : LegalModel.EnumerationSyntax GrassrootsDuty :=
    ⟨"设","委员会","、","等",.otherCommittees⟩
  LegalModel.decodeCoveredClauses "，" (fun clause =>
    if clause.startsWith form.leading then form.decode grassrootsDutiesMapping.decode clause
    else grassrootsDutiesMapping.decode clause) text

@[norm_projection] def grassrootsDutiesProjection : LegalModel.EnumerationProjection grassrootsDutiesBinding :=
  { relation := .duty, paragraphRelations := [.duty], actor := "居民委员会、村民委员会"
    prerequisites := [], decode := decodeGrassrootsDuties
    variants := [(fun t => t.replace "等委员会" "委员会", some false),
                 (fun t => t.replace "，调解民间纠纷" "", some false),
                 (fun t => t.replace "人民调解、治安保卫" "治安保卫、人民调解", some true),
                 (fun t => t.replace "人民调解、治安保卫" "人民调解、人民调解", some false),
                 (fun t => t.replace "协助维护社会治安" "直接维护社会治安", none),
                 (fun t => t ++ "，未知事项", none)]
    wrongActors := ["人民调解委员会"], auditModelOmissions := true }

/-- 动作词使用共同的抽象词汇；具体法定对象、地域、接受者及实施分工
仍由本款及相关法律约束。协助并非独立的治安执法权。 -/
@[legal_model] def grassrootsActionConcepts : LegalModel (GrassrootsDuty → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨grassrootsDutiesBinding.reading, fun
    | .establish _ | .otherCommittees => [.establish]
    | .handlePublicAffairs | .handlePublicWelfare => [.conduct]
    | .mediateDisputes => [.mediate]
    | .assistPublicOrder => [.assist,.protect]
    | .conveyOpinions | .conveyRequests => [.convey]
    | .submitSuggestions => [.submit]⟩

/-- 开放列举的具体适用另须有依据。例如现行居民委员会组织法、村民委员会
组织法分别细化下设机构；仅本款不能确定陌生机构的设立与具体事项权限。
对其他类型的申请以外部经核实的依据为输入，不把未知记作否定。 -/
@[legal_model] def grassrootsCommitteeScope (kind : OrgType) (basis : Option FactStatus) : FactStatus :=
  let residual : CnLaw.Semantics.ComparisonConditions.Residual _root_.Unit :=
    .explicit (fun _ => basis.getD .undetermined)
  residual.assess (FactStatus.ofBool (grassrootsDuties.contains (.establish kind))) ()

@[legal_versioned_model] def grassrootsCommitteeScopeVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => grassrootsCommitteeScope) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 111 "2" grassrootsDutiesBinding.quotation
      (fun source => {grassrootsDutiesBinding.reading with source := source}) ()
  ] (namedProjections := [(.amended2018,"grassrootsCommitteeScopeBinding")])

/-- 1982以后各版两款的独立正文见证；五个非现行版不冒充已接入结构化 Norm。 -/
@[norm_projection] def grassrootsFirstParagraphHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels grassrootsElectionVersions.rules

@[norm_projection] def grassrootsSecondParagraphHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels grassrootsCommitteeScopeVersions.rules

example : grassrootsCommitteeScope securityCommitteeType none = .established := by decide
example : grassrootsCommitteeScope localGovernmentType none = .undetermined := by decide

/-! ## 第95、96条：复用设置关系中的机关类别 -/

/-- 自治机关是具体地域的法律角色，不独立创设一个新的机关类型。
需要取得实际地域的自治属性与机关档案，才能判断其是不是自治机关。 -/
@[legal_model] def classOfOrgan : Organ → Option OrgType
  | .congress => some localCongressType
  | .government => some localGovernmentType
  | .standingCommittee => some localStandingCommitteeType
  | .autonomousOrgan => none

@[legal_model] def classOfOrganBinding : LegalModel (Organ → Option OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 95 "2" "地方各级人民代表大会和地方各级人民政府的组织由法律规定。"
     methods := [.literal,.systematic]
     conclusion := "地方人大、政府、常委会分别使用统一的机关类别；自治机关不单独推定为第四类实体。"
     scopeNote := "实际设立及职权另行核对。"
     supporting := [⟨standingCommitteeReading.source,.relatedProvision,"县级以上地方人大设置常委会。 "⟩,
      ⟨constitutionFamily.source .amended2018 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"自治机关的组成。 "⟩,
      ⟨localCongressClass.reading.source,.relatedProvision,"地方人大类别。 "⟩,
      ⟨localGovernmentClass.reading.source,.relatedProvision,"地方政府类别。 "⟩,
      ⟨localStandingCommitteeClass.reading.source,.relatedProvision,"地方人大常委会类别。 "⟩] }, classOfOrgan⟩

/-! ## 第96条：地方国家权力机关性质与常委会设置对象

第一款的机关性质和第二款县级以上的设置义务分别核验；完整主体
词组保存限定层级和机关身份，不能将县级以下或其他机关纳入。
-/

@[legal_model] def localPowerRole : LegalModel (List Organ) :=
  ⟨localStatePowerModelBinding.reading,[organOfLocalStatePower]⟩

@[legal_model] def localPowerRoleMapping : LegalModel.EnumerationMapping localPowerRole :=
  ⟨[("是地方国家权力机关",[.congress])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def localPowerRoleProjection : LegalModel.EnumerationProjection localPowerRole :=
  { relation := .composition, paragraphRelations := [.composition], actor := "地方各级人民代表大会"
    prerequisites := [], decode := localPowerRoleMapping.decode }

@[legal_model] def standingScopeActors : LegalModel (List (Level × OrgType)) :=
  ⟨standingCommitteeReading,standingCommitteeScope.expected.map (fun level => (level,localCongressType))⟩

@[legal_model] def standingScopeActorsMapping : LegalModel.EnumerationMapping standingScopeActors :=
  ⟨[("县级以上的地方各级人民代表大会",[(.county,localCongressType),(.aboveCounty,localCongressType)])],
    by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def standingScopeActorRefs :
    OrganizationReferences standingScopeActorsMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def standingScopeActorsProjection : LegalModel.EnumerationProjection standingScopeActors :=
  { relation := .other, paragraphRelations := [.other], focus := .subject "设立常务委员会"
    prerequisites := [], decode := standingScopeActorsMapping.decode, auditModelOmissions := true }

@[legal_model] def standingEstablishment : LegalModel (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × OrgType)) :=
  ⟨standingCommitteeReading,[(.establish,localStandingCommitteeType)]⟩

@[legal_model] def standingEstablishmentMapping : LegalModel.EnumerationMapping standingEstablishment :=
  ⟨[("设立常务委员会",[(.establish,localStandingCommitteeType)])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def standingEstablishmentProjection : LegalModel.EnumerationProjection standingEstablishment :=
  { relation := .other, paragraphRelations := [.other], actor := "县级以上的地方各级人民代表大会"
    prerequisites := [], decode := standingEstablishmentMapping.decode }

/-! ## 第112条：民族自治地方的自治机关 -/

/-- 同一行政区划中的地方人大和政府在民族自治地方依法构成自治机关。
民族乡不是第30条第三款的民族自治地方。 -/
@[legal_model] def autonomousOrganTypes (unit : Unit) : List OrgType :=
  if ethnicAutonomousAreas.contains unit then [localCongressType,localGovernmentType] else []

@[legal_model] def autonomousOrganTypesBinding : LegalModel (Unit → List OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。"
     methods := [.literal,.systematic]
     conclusion := "自治区、自治州、自治县的自治机关就是其中人民代表大会和人民政府。"
     scopeNote := "组成类别相同不等于具体自治权相同；各地的具体法律及权限依第115条等另核。"
     supporting := [⟨ethnicAutonomousAreasBinding.reading.source,.relatedProvision,"第30条确认民族自治地方范围。 "⟩,
      ⟨localCongressClass.reading.source,.relatedProvision,"统一人大类别。 "⟩,
      ⟨localGovernmentClass.reading.source,.relatedProvision,"统一政府类别。 "⟩] }, autonomousOrganTypes⟩

/-- “自治机关”是本条赋予相应人大、政府的法定组织角色类别，
不是当地另行设立的第三个机关。具体角色成员由上面的函数生成。 -/
@[legal_model] def autonomousOrganRoleType : OrgType := ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩

@[legal_model] def autonomousOrganRole : LegalModel OrgType :=
  ⟨autonomousOrganTypesBinding.reading,autonomousOrganRoleType⟩

@[legal_model, legal_organization] def autonomousOrganRoleNames : IdentityNames autonomousOrganRole :=
  ⟨["民族自治地方的自治机关"],by decide,by decide,by decide,true,[]⟩

/-- 组成定义中的地域条件与机关类别分别形成独立投影。完整地域短语
包含定义关系及所属限制；三种地域共同纳入，不能凭一个类别名称代替。 -/
@[legal_model] def autonomousOrganAreas : LegalModel (List Unit) :=
  ⟨autonomousOrganTypesBinding.reading,ethnicAutonomousAreas⟩

@[legal_model] def autonomousOrganAreasMapping : LegalModel.EnumerationMapping autonomousOrganAreas :=
  ⟨[("是自治区、自治州、自治县的",[.autonomousRegion,.autonomousPrefecture,.autonomousCounty])],
    by decide,by decide,by decide,by decide⟩

@[norm_projection] def autonomousOrganAreasProjection : LegalModel.EnumerationProjection autonomousOrganAreas :=
  { relation := .composition, paragraphRelations := [.composition]
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fun text => do
      let scope ← text.dropSuffix? "人民代表大会和人民政府"
      autonomousOrganAreasMapping.decode scope.toString
    auditModelOmissions := true }

@[legal_model] def autonomousOrganMembers : LegalModel (List OrgType) :=
  ⟨autonomousOrganTypesBinding.reading,autonomousOrganTypes .autonomousRegion⟩

/-- “和”在这里要求两类机关都属于组成范围；不是二选一。
地域、主体与完整定义原文均已有独立对照，不将整段引文当作单个语义词。 -/
@[legal_model] def autonomousOrganMembersMapping : LegalModel.EnumerationMapping autonomousOrganMembers :=
  ⟨[("人民代表大会和人民政府",[localCongressType,localGovernmentType])],
    by decide,by decide,by decide,by decide⟩

@[legal_model, legal_organization_use] def autonomousOrganMemberRefs :
    OrganizationReferences autonomousOrganMembersMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def autonomousOrganMembersProjection : LegalModel.EnumerationProjection autonomousOrganMembers :=
  { relation := .composition, paragraphRelations := [.composition]
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fun text => do
      let members ← text.dropPrefix? "是自治区、自治州、自治县的"
      autonomousOrganMembersMapping.decode members.toString
    auditModelOmissions := true }

/-! ## 第30条与第96条：行政区划类别和人大常委会设置边界 -/

/-- 只用第30条明确的相对层级。市、区的具体层级另需有权行政区划证据，
不因名称中含有“市”或“区”而自动选定县级。 -/
@[legal_model] def constitutionalLevel? : Unit → Option Level
  | .province | .autonomousRegion | .municipality | .autonomousPrefecture => some .aboveCounty
  | .county | .autonomousCounty => some .county
  | .township | .ethnicTownship | .town => some .belowCounty
  | .city | .municipalDistrict | .specialAdministrativeRegion | .region | .peopleCommune => none

@[legal_model] def constitutionalLevelBinding : LegalModel (Unit → Option Level) :=
  ⟨{ source := countyChildrenBinding.reading.source
     methods := [.literal,.systematic]
     conclusion := "由行政区划明文的相对划分推得明确层级；不能据市名或区名推定具体层级。"
     scopeNote := "相对分类非现实行政区划登记；尚未确定的情形须另核。"
     supporting := [⟨firstLevelBinding.reading.source,.relatedProvision,"全国直接划分。 "⟩,
      ⟨provincialChildrenBinding.reading.source,.relatedProvision,"省级与自治州、县级相对划分。 "⟩,
      ⟨prefectureChildrenBinding.reading.source,.relatedProvision,"自治州下辖县、自治县、市。 "⟩,
      ⟨specialRegion.reading.source,.relatedProvision,"特别行政区制度另行规定。 "⟩,
      ⟨standingCommitteeReading.source,.relatedProvision,"县级门槛。 "⟩] }, constitutionalLevel?⟩

/-- 复用第96条设立条件，不另硬编码一个县级门槛。 -/
@[legal_model] def standingRequiredAt (unit : Unit) : FactStatus :=
  requiresStandingCommittee .congress (constitutionalLevel? unit)

@[legal_model] def standingRequiredAtBinding : LegalModel (Unit → FactStatus) :=
  ⟨{ source := standingCommitteeReading.source
     methods := [.systematic]
     conclusion := "用已知行政区划层级代入第96条县级以上的要求；未知层级仍待定。"
     scopeNote := "不由设立要求推出现实机关已经成立。"
     supporting := [⟨constitutionalLevelBinding.reading.source,.relatedProvision,"县级与下级乡镇。 "⟩,
      ⟨firstLevelBinding.reading.source,.relatedProvision,"全国直接划分。 "⟩,
      ⟨provincialChildrenBinding.reading.source,.relatedProvision,"省级与自治州、县级相对划分。 "⟩,
      ⟨prefectureChildrenBinding.reading.source,.relatedProvision,"自治州下辖单位。 "⟩] }, standingRequiredAt⟩

/-! ## 地方机关设置类别与实际行政区划身份的独立对照 -/

/-- 仅合并第95、96、109、112条对地方机关明示的设置要求。
未有本批法源的司法、监察机关具体设立层级不推定。 -/
@[legal_model] def requiredLocalClass (unit : Unit) (category : OrgType) : FactStatus :=
  if [.specialAdministrativeRegion,.region,.peopleCommune].contains unit then .undetermined
  else if category == localCongressType then
    FactStatus.ofBool (requiredByArt95 unit .congress || (autonomousOrganTypes unit).contains category)
  else if category == localGovernmentType then
    FactStatus.ofBool (requiredByArt95 unit .government || (autonomousOrganTypes unit).contains category)
  else if category == localStandingCommitteeType then standingRequiredAt unit
  else if category == localAuditType then
    (constitutionalLevel? unit).map (fun level => FactStatus.ofBool (level != .belowCounty)) |>.getD .undetermined
  else .undetermined

@[legal_model] def requiredLocalClassBinding : LegalModel (Unit → OrgType → FactStatus) :=
  ⟨{ source := localEstablishmentReading.source
     methods := [.systematic]
     conclusion := "一般及自治地方的人大和政府、县级以上的常委会及审计机关依各条明示条件设置。"
     scopeNote := "设置义务不证明实际机关已经存在。监察、法院、检察机关的具体层级另依组织法律。"
     supporting := [⟨standingCommitteeReading.source,.relatedProvision,"常委会。 "⟩,
       ⟨localAuditClass.reading.source,.relatedProvision,"审计机关。 "⟩,
       ⟨autonomousOrganTypesBinding.reading.source,.relatedProvision,"民族自治地方。 "⟩,
       ⟨specialRegion.reading.source,.relatedProvision,"特别行政区制度另行规定。 "⟩,
       ⟨countyChildrenBinding.reading.source,.relatedProvision,"行政区划层级。 "⟩,
       ⟨firstLevelBinding.reading.source,.relatedProvision,"直接划分。 "⟩,
       ⟨prefectureChildrenBinding.reading.source,.relatedProvision,"自治州。 "⟩] }, requiredLocalClass⟩

/-- 核验实际机关记录与地域记录在同一天的存在、行政区划和机关类别。
同名机关不视为同一机关，未知或冲突档案不推定建立。
输入分类应由适用行政区划法源核定，而不是根据名称猜测。 -/
@[legal_model] def matchesRequiredLocalOrgan
    (orgs : List OrgRecord) (areas : List TerritoryRecord) (day : CnLaw.TemporalValidity.Day)
    (identity : OrgId) (area : TerritoryId) (classification : Option Unit) (category : OrgType) : FactStatus :=
  match resolveOrgAt orgs identity day, resolveTerritoryAt areas area day with
  | .active organ, .active region =>
      (FactStatus.ofBool (organ.territory == region.territory && organ.orgType == category)).and
        ((classification.map (fun unit => requiredLocalClass unit category)).getD .undetermined)
  | .ended .., _ | .notYetEstablished, _ | _, .ended .. | _, .notYetEstablished => .negated
  | _, _ => .undetermined

@[legal_model] def matchesRequiredLocalOrganBinding : LegalModel
    (List OrgRecord → List TerritoryRecord → CnLaw.TemporalValidity.Day → OrgId → TerritoryId → Option Unit → OrgType → FactStatus) :=
  ⟨{ source := localEstablishmentReading.source
     methods := [.systematic]
     conclusion := "地方机关设置要求与实际同一地域、同一时间和同一机关档案分别核验。"
     scopeNote := "不能把法定类型或行政区划阈值当作个案机关存在。"
     externalFacts := ["已核定的行政区划类别、机关身份、机关档案及地域档案。"]
     supporting := [⟨standingCommitteeReading.source,.relatedProvision,"常委会设置。 "⟩,
       ⟨localAuditClass.reading.source,.relatedProvision,"审计机关设置。 "⟩,
       ⟨autonomousOrganTypesBinding.reading.source,.relatedProvision,"自治机关设置。 "⟩] }, matchesRequiredLocalOrgan⟩

example : localCongressType ≠ localGovernmentType := by decide
example : residentCommitteeType ≠ localGovernmentType := by decide
example : autonomousOrganTypes .autonomousCounty = [localCongressType,localGovernmentType] := by decide
example : autonomousOrganTypes .ethnicTownship = [] := by decide
example : standingRequiredAt .county = .established := by decide
example : standingRequiredAt .township = .negated := by decide
example : standingRequiredAt .city = .undetermined := by decide

/-! 合成档案只检验身份和地域匹配，不冒充任何现实地方机关。 -/
example : True := by
  let areaA : TerritoryId := ⟨"fixture-area-a"⟩
  let areaB : TerritoryId := ⟨"fixture-area-b"⟩
  let organId : OrgId := ⟨"fixture-local-organ"⟩
  let areaRecord (id : TerritoryId) : TerritoryRecord :=
    { territory := id, name := "同名合成地区", kind := "fixture", parent := none,
      boundary := ⟨"fixture-boundary"⟩, begins := 20200101, ending := none, basisRef := "synthetic" }
  let org : OrgRecord :=
    { org := organId, name := "同名合成地方机关", orgType := localStandingCommitteeType, superior := none,
      territory := areaA, functions := [], begins := 20200101, ending := none, basisRef := "synthetic" }
  have : matchesRequiredLocalOrgan [org] [areaRecord areaA,areaRecord areaB] 20210101 organId areaA (some .county) localStandingCommitteeType = .established := by decide
  have : matchesRequiredLocalOrgan [org] [areaRecord areaA,areaRecord areaB] 20210101 organId areaB (some .county) localStandingCommitteeType = .negated := by decide
  have : matchesRequiredLocalOrgan [org] [areaRecord areaA] 20210101 organId areaA none localStandingCommitteeType = .undetermined := by decide
  have : matchesRequiredLocalOrgan [] [areaRecord areaA] 20210101 organId areaA (some .county) localStandingCommitteeType = .undetermined := by decide
  trivial

end CnLaw.Semantics.Constitution.LocalOrgans
