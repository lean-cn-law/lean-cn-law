import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国仲裁法》第3—26条 · 总则实质规则与仲裁机构、仲裁员和仲裁协会
1994-08-31 通过，2009、2017 两次修正，2025-09-12 修订，2026-03-01 施行，共96条。
司法部智慧普法平台公布的修订全文与仓库固定镜像 CnLawNational.N.Procedural.S004
（s_3—s_26）及 corpus/national/cn_09_004/articles 逐字双向核对。

本模块覆盖第一章总则的实质规则（第3—11条）与第二章「仲裁机构、仲裁员和仲裁协会」
（第13—26条）。第1、2条立法目的与政策宣示、第12条国家支持国际交流的倡导性规定、
第7—9条原则性义务、第18条第1款组成人员人数定义、第19条第1、2款内部治理义务、
第20条信息公开、第21条仲裁员职业道德、第24条机构独立、第25条仲裁协会职权与
第14条第3款、第22条第1款等授权转致或纯制度性条款不立独立语义模型，仅在相关模型的
scopeNote 中限定含义；第27条及以后由既有仲裁法模块覆盖。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范以被禁止事实成立恒等触发、不用 .not 倒置，
许可/审批作必要条失败关闭，开放列举与但书由外部事实核定，范围外保持未定。
-/

namespace CnLaw.Semantics.Arbitration.InstitutionsAndFundamentals
open CnLaw CnLaw.Organization

@[legal_auxiliary "只展开三值析取的确证条件，无部门法含义"]
private theorem or_established_iff (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "只展开三值合取的确证条件，无部门法含义"]
private theorem and_established_iff (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established := by
  cases x <;> cases y <;> decide

/-- 平等主体之间的合同纠纷和其他财产权益纠纷可以仲裁；主体资格与纠纷类型逐项核实，任一未核保持待核。 -/
@[legal_model] def art3Scope : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "1"
       "平等主体的自然人、法人、非法人组织之间发生的合同纠纷和其他财产权益纠纷，可以仲裁。"
     methods := [.literal]
     conclusion := "平等主体之间的合同纠纷和其他财产权益纠纷可以仲裁；主体资格与纠纷类型逐项核实，任一未核保持待核。"
     scopeNote := "只核第3条第1款的许可范围；「可以」为裁量授权而非必须仲裁的义务，不判断仲裁协议效力或管辖。"
     externalFacts := ["纠纷是否发生在平等主体的自然人、法人、非法人组织之间", "纠纷是否属于合同纠纷或其他财产权益纠纷"] },
   fun equal contract property => equal.and (contract.or property)⟩

/-- 婚姻、收养、监护、扶养、继承纠纷与依法应当由行政机关处理的行政争议不能仲裁，两类择一即可触发。 -/
@[legal_model] def art3NonArbitrable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "2"
       "下列纠纷不能仲裁：（一）婚姻、收养、监护、扶养、继承纠纷；（二）依法应当由行政机关处理的行政争议。"
     methods := [.literal]
     conclusion := "婚姻、收养、监护、扶养、继承纠纷与依法应当由行政机关处理的行政争议不能仲裁，两类择一即可触发。"
     scopeNote := "禁止规范以被禁止事实成立为触发，不作 .not 倒置；该款为封闭两类列举，不扩张至其他纠纷。"
     externalFacts := ["纠纷是否属于该款第（一）项身份关系纠纷", "纠纷是否属于该款第（二）项行政争议"] },
   fun family administrative => family.or administrative⟩

/-- 当事人选择仲裁方式解决纠纷时，应当遵循自愿原则并达成仲裁协议；三项事实合取锁死。 -/
@[legal_model] def art4Voluntary : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 4) "1"
       "当事人选择仲裁方式解决纠纷，应当遵循自愿原则，达成仲裁协议。"
     methods := [.literal]
     conclusion := "当事人选择仲裁方式解决纠纷时，应当遵循自愿原则并达成仲裁协议；三项事实合取锁死。"
     scopeNote := "义务在当事人选择仲裁方式时即产生，不以协议已履行为前提；不判断协议本身是否有效。"
     externalFacts := ["当事人是否选择仲裁方式解决纠纷", "是否遵循自愿原则", "是否达成仲裁协议"] },
   fun choose voluntary agreement => choose.and (voluntary.and agreement)⟩

/-- 没有仲裁协议且一方申请仲裁的，仲裁机构不予受理；两项必要事实缺一即不越级。 -/
@[legal_model] def art4NoAgreement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 4) "1"
       "没有仲裁协议，一方申请仲裁的，仲裁机构不予受理。"
     methods := [.literal]
     conclusion := "没有仲裁协议且一方申请仲裁的，仲裁机构不予受理；两项必要事实缺一即不越级。"
     scopeNote := "程序性不予受理后果，非对当事人的禁止性规范；协议是否已补正由外部核定。"
     externalFacts := ["是否没有仲裁协议", "是否一方申请仲裁"] },
   fun noAgreement applied => noAgreement.and applied⟩

/-- 达成仲裁协议后一方向人民法院起诉的，不予受理，但仲裁协议无效或者法律另有规定的除外。 -/
@[legal_model] def art5CourtRejection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 5) "1"
       "当事人达成仲裁协议，一方向人民法院提起诉讼的，人民法院不予受理，但仲裁协议无效或者法律另有规定的除外。"
     methods := [.literal]
     conclusion := "达成仲裁协议后一方向人民法院起诉的，不予受理，但仲裁协议无效或者法律另有规定的除外。"
     scopeNote := "但书为排除通道，以「但书不成立」为必要条；协议效力与法律另有规定由外部核定，不由此推定协议有效。"
     externalFacts := ["当事人是否达成仲裁协议", "是否一方向人民法院提起诉讼", "但书（仲裁协议无效或者法律另有规定）是否成立"] },
   fun agreement lawsuit proviso => (agreement.and lawsuit).and proviso.not⟩

/-- 仲裁机构应当由当事人协议选定；当事人协议与选定机构两项事实合取锁死。 -/
@[legal_model] def art6Designation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 6) "1"
       "仲裁机构应当由当事人协议选定。"
     methods := [.literal]
     conclusion := "仲裁机构应当由当事人协议选定；当事人协议与选定机构两项事实合取锁死。"
     scopeNote := "只核第6条第1款机构选定的羁束义务；第6条第2款不实行级别管辖与地域管辖另作制度限定，不合并为同一类型。"
     externalFacts := ["当事人是否就仲裁机构达成协议", "实际选定的机构是否与协议一致"] },
   fun agreement designated => agreement.and designated⟩

/-- 裁决作出后当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理。 -/
@[legal_model] def art10FinalAwardBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 10) "1"
       "裁决作出后，当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理。"
     methods := [.literal]
     conclusion := "裁决作出后当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理。"
     scopeNote := "一裁终局制度下的程序性不予受理后果；仅以三项事实同时成立为触发，不评价裁决实体正确性。"
     externalFacts := ["裁决是否已作出", "是否就同一纠纷再次提出", "是否再申请仲裁或向人民法院提起诉讼"] },
   fun awardMade sameDispute reapplication => (awardMade.and sameDispute).and reapplication⟩

/-- 裁决被依法裁定撤销或者不予执行的，当事人可依重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼。 -/
@[legal_model] def art10SetAsideRemedies : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 10) "2"
       "裁决被人民法院依法裁定撤销或者不予执行的，当事人就该纠纷可以根据双方重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "裁决被依法裁定撤销或者不予执行的，当事人可依重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼。"
     scopeNote := "「可以」为裁量授权，不编码为必须重新仲裁或必须起诉；撤销或不予执行事实与重新达成协议分列。"
     externalFacts := ["裁决是否被人民法院依法裁定撤销或者不予执行", "是否重新达成仲裁协议", "是否申请仲裁", "是否向人民法院提起诉讼"] },
   fun setAside newAgreement reapply litigate => setAside.and (newAgreement.and (reapply.or litigate))⟩

/-- 仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外。 -/
@[legal_model] def art11OnlinePermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 11) "1"
       "仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外。"
     methods := [.literal]
     conclusion := "仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外。"
     scopeNote := "「可以」为裁量授权；但书以「无明确不同意」为必要条，除外事实未核实时保持待核，不倒置为禁止。"
     externalFacts := ["仲裁活动是否通过信息网络在线进行", "当事人是否明确表示不同意"] },
   fun online objection => online.and objection.not⟩

/-- 通过信息网络在线进行的仲裁活动与线下仲裁活动具有同等法律效力。 -/
@[legal_model] def art11OnlineEqualEffect : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 11) "2"
       "仲裁活动通过信息网络在线进行的，与线下仲裁活动具有同等法律效力。"
     methods := [.literal]
     conclusion := "通过信息网络在线进行的仲裁活动与线下仲裁活动具有同等法律效力。"
     scopeNote := "效力同等以在线进行事实成立为必要条，未核实时不越级推出效力结论；不判断具体程序行为效力。"
     externalFacts := ["仲裁活动是否通过信息网络在线进行", "是否与线下仲裁活动具有同等法律效力"] },
   fun onlineActivity equalEffect => onlineActivity.and equalEffect⟩

/-- 仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立。 -/
@[legal_model] def art13EstablishmentSites : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 13) "1"
       "仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立。"
     methods := [.literal]
     conclusion := "仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立。"
     scopeNote := "两类设立地点择一即可，另须满足不按行政区划层层设立；「可以」为许可，不编码为必须设立。"
     externalFacts := ["是否在直辖市或省、自治区人民政府所在地的市设立", "是否根据需要在其他设区的市设立", "是否不按行政区划层层设立"] },
   fun capitalCity otherCity noLayered => (capitalCity.or otherCity).and noLayered⟩

/-- 依前款规定设立的仲裁机构由该市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人。 -/
@[legal_model] def art13Organization : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 13) "2"
       "仲裁机构由前款规定的市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人。"
     methods := [.literal]
     conclusion := "依前款规定设立的仲裁机构由该市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人。"
     scopeNote := "组建义务以依第13条第1款设立为必要条；市人民政府组织与商会参与分列核实，不推定其他组建主体。"
     externalFacts := ["是否依据前款规定设立仲裁机构", "是否由该市的人民政府组织有关部门统一组建", "是否有商会参与组建"] },
   fun establishedUnderArt13 cityGov chambers => establishedUnderArt13.and (cityGov.and chambers)⟩

/-- 依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记。 -/
@[legal_model] def art14Registration : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 14) "1"
       "依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记。"
     methods := [.literal]
     conclusion := "依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记。"
     scopeNote := "登记义务以依第13条设立为必要条；与第14条第2款中国国际商会组织设立机构的备案分属不同主体，不合并。"
     externalFacts := ["是否依据本法第十三条设立", "是否经省级人民政府司法行政部门登记"] },
   fun establishedUnderArt13 registration => establishedUnderArt13.and registration⟩

/-- 经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案。 -/
@[legal_model] def art14Filing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 14) "2"
       "经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案。"
     methods := [.literal]
     conclusion := "经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案。"
     scopeNote := "主体相对性：本款限于经国务院批准由中国国际商会组织设立的机构，与第14条第1款的省级登记主体分列。"
     externalFacts := ["是否经国务院批准由中国国际商会组织设立", "是否向国务院司法行政部门备案"] },
   fun cofccEstablished filing => cofccEstablished.and filing⟩

/-- 仲裁机构应当具备名称住所章程、必要财产、符合本法规定的组成人员、聘任的仲裁员四项条件，合取锁死。 -/
@[legal_model] def art15Conditions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1"
       "仲裁机构应当具备下列条件："
     methods := [.literal]
     conclusion := "仲裁机构应当具备名称住所章程、必要财产、符合本法规定的组成人员、聘任的仲裁员四项条件，合取锁死。"
     scopeNote := "镜像仅存引导句记录，四项列举由外部事实核定并在此披露，不虚构镜像不存在的引文字句。"
     externalFacts := ["是否有自己的名称、住所和章程", "是否有必要的财产", "是否有符合本法规定的组成人员", "是否有聘任的仲裁员"] },
   fun nameDomicileCharter property members arbitrators => ((nameDomicileCharter.and property).and members).and arbitrators⟩

/-- 仲裁机构的章程应当依照本法制定。 -/
@[legal_model] def art15Charter : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "2"
       "仲裁机构的章程应当依照本法制定。"
     methods := [.literal]
     conclusion := "仲裁机构的章程应当依照本法制定。"
     scopeNote := "羁束义务，仅核章程与依照本法制定两项事实，不替代第15条第1款设立条件的判断。"
     externalFacts := ["仲裁机构是否有章程", "章程是否依照本法制定"] },
   fun charter accordingToLaw => charter.and accordingToLaw⟩

/-- 仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记。 -/
@[legal_model] def art16ChangeRegistration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 16) "1"
       "仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记。"
     methods := [.literal]
     conclusion := "仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记。"
     scopeNote := "变更登记义务以法定五类事项变更为必要条；提出申请与办理登记分列核实，顺序不臆断。"
     externalFacts := ["是否发生法定五类事项的变更", "是否提出申请", "是否依法办理变更登记"] },
   fun changedItems application changeRegistration => (changedItems.and application).and changeRegistration⟩

/-- 仲裁机构终止的，依法办理注销登记。 -/
@[legal_model] def art17Termination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 17) "1"
       "仲裁机构终止的，依法办理注销登记。"
     methods := [.literal]
     conclusion := "仲裁机构终止的，依法办理注销登记。"
     scopeNote := "注销登记义务以机构终止为必要条；终止事实未核实时不推出注销结论。"
     externalFacts := ["仲裁机构是否终止", "是否依法办理注销登记"] },
   fun terminated cancellation => terminated.and cancellation⟩

/-- 组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员。 -/
@[legal_model] def art18Tenure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 18) "3"
       "仲裁机构的组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员。"
     methods := [.literal]
     conclusion := "组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员。"
     scopeNote := "换届以任期届满为必要条；五年任期与不少于三分之一更换比例由外部按精确人数核定，不硬编码近似。"
     externalFacts := ["是否任期届满", "是否依法换届", "更换人数是否不少于三分之一"] },
   fun termExpired election replacementRatio => (termExpired.and election).and replacementRatio⟩

/-- 仲裁机构对违法违纪行为应及时依法调查处理；需要追究法律责任的，及时移送有关机关。 -/
@[legal_model] def art19Supervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 19) "3"
       "仲裁机构应当加强对组成人员、工作人员及仲裁员的监督，对其在仲裁活动中的违法违纪行为及时依法调查处理；需要追究法律责任的，及时移送有关机关予以处理。"
     methods := [.literal]
     conclusion := "仲裁机构对违法违纪行为应及时依法调查处理；需要追究法律责任的，及时移送有关机关。"
     scopeNote := "调查处理与移送由两个独立触发条件分别门控，术语相对性按本款两类事实分列，不互相推出。"
     externalFacts := ["是否存在在仲裁活动中的违法违纪行为", "是否及时依法调查处理", "是否需要追究法律责任", "是否及时移送有关机关"] },
   fun violation investigate liability transfer => (violation.and investigate).and (liability.and transfer)⟩

/-- 法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定。 -/
@[legal_model] def art22PublicOfficerBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "2"
       "《中华人民共和国监察官法》、《中华人民共和国法官法》、《中华人民共和国检察官法》等法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定。"
     methods := [.literal]
     conclusion := "法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定。"
     scopeNote := "禁止规范以「法律规定不得兼任」与「兼任事实」成立为触发，恒等映射不倒置；其他公职人员遵守规定为独立羁束义务。"
     externalFacts := ["法律是否规定有关公职人员不得兼任仲裁员", "有关公职人员是否兼任仲裁员"] },
   fun legalProhibition concurrentPost => legalProhibition.and concurrentPost⟩

/-- 仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员。 -/
@[legal_model] def art22OverseasArbitrators : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "3"
       "仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员。"
     methods := [.literal]
     conclusion := "仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员。"
     scopeNote := "「可以」为裁量授权；专门知识为外部核定的必要条件，不编码为必须聘任境外人士。"
     externalFacts := ["拟聘境外人士是否具有法定专门知识", "仲裁机构是否从境外人士中聘任仲裁员"] },
   fun specialistKnowledge overseasAppointment => specialistKnowledge.and overseasAppointment⟩

/-- 仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名。 -/
@[legal_model] def art23Removal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 23) "2"
       "仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名。"
     methods := [.literal]
     conclusion := "仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名。"
     scopeNote := "除名义务以不再具备任职条件情形成立为必要条；「等」为开放列举，具体情形由外部核定，不臆断穷尽。"
     externalFacts := ["仲裁员是否出现不再具备担任仲裁员条件的情形", "仲裁机构是否将其除名"] },
   fun disqualified removal => disqualified.and removal⟩

/-- 国务院司法行政部门指导监督全国仲裁工作，省级司法行政部门指导监督本行政区域内仲裁工作，两级主体分列。 -/
@[legal_model] def art26SupervisionLevels : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 26) "1"
       "国务院司法行政部门依法指导、监督全国仲裁工作，完善相关工作制度，统筹规划仲裁事业发展。"
     methods := [.literal, .systematic]
     conclusion := "国务院司法行政部门指导监督全国仲裁工作，省级司法行政部门指导监督本行政区域内仲裁工作，两级主体分列。"
     scopeNote := "第一分量为国务院司法行政部门的全国指导监督，第二分量为省级部门的本行政区域指导监督；术语相对性按本条两款限定，两分量不得交换或复制。"
     externalFacts := ["国务院司法行政部门是否依法指导监督全国仲裁工作", "省、自治区、直辖市人民政府司法行政部门是否依法指导监督本行政区域内仲裁工作"] },
   fun stateAuthority nationalGuidance provincialAuthority regionalGuidance => (stateAuthority.and nationalGuidance, provincialAuthority.and regionalGuidance)⟩

/-- 组成人员中法律、经济贸易、科学技术专家不得少于三分之二，按交叉相乘精确比较。 -/
@[legal_model] def art18ExpertRatio : LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 18) "2"
       "仲裁机构的组成人员由法律、经济贸易、科学技术专家和有实际工作经验的人员担任。仲裁机构的组成人员中，法律、经济贸易、科学技术专家不得少于三分之二。"
     methods := [.literal]
     conclusion := "组成人员中法律、经济贸易、科学技术专家不得少于三分之二，按交叉相乘精确比较。"
     scopeNote := "仅核专家占比下限，不判断组成人员其他任职资格；人数与专家数由外部按整数核定，零分母不解释为满足。"
     externalFacts := ["仲裁机构组成人员总数", "其中法律、经济贸易、科学技术专家人数"] },
   fun experts total verified => verified.and (if experts * 3 >= total * 2 then .established else .negated)⟩

theorem art3_scope_iff (equal : FactStatus) (contract : FactStatus) (property : FactStatus) :
    art3Scope.expected equal contract property = .established ↔
      equal = .established ∧ (contract = .established ∨ property = .established) := by
  cases equal <;> cases contract <;> cases property <;> decide

theorem art3_scope_provision_article : art3Scope.provision.article = .ordinary 3 := by decide

theorem art3_non_arbitrable_iff (family : FactStatus) (administrative : FactStatus) :
    art3NonArbitrable.expected family administrative = .established ↔
      family = .established ∨ administrative = .established := by
  cases family <;> cases administrative <;> decide

theorem art3_non_arbitrable_provision_article : art3NonArbitrable.provision.article = .ordinary 3 := by decide

theorem art4_voluntary_iff (choose : FactStatus) (voluntary : FactStatus) (agreement : FactStatus) :
    art4Voluntary.expected choose voluntary agreement = .established ↔
      choose = .established ∧ voluntary = .established ∧ agreement = .established := by
  cases choose <;> cases voluntary <;> cases agreement <;> decide

theorem art4_voluntary_provision_article : art4Voluntary.provision.article = .ordinary 4 := by decide

theorem art4_no_agreement_iff (noAgreement : FactStatus) (applied : FactStatus) :
    art4NoAgreement.expected noAgreement applied = .established ↔
      noAgreement = .established ∧ applied = .established := by
  cases noAgreement <;> cases applied <;> decide

theorem art4_no_agreement_provision_article : art4NoAgreement.provision.article = .ordinary 4 := by decide

theorem art5_court_rejection_iff (agreement : FactStatus) (lawsuit : FactStatus) (proviso : FactStatus) :
    art5CourtRejection.expected agreement lawsuit proviso = .established ↔
      agreement = .established ∧ lawsuit = .established ∧ proviso = .negated := by
  cases agreement <;> cases lawsuit <;> cases proviso <;> decide

theorem art5_court_rejection_provision_article : art5CourtRejection.provision.article = .ordinary 5 := by decide

theorem art6_designation_iff (agreement : FactStatus) (designated : FactStatus) :
    art6Designation.expected agreement designated = .established ↔
      agreement = .established ∧ designated = .established := by
  cases agreement <;> cases designated <;> decide

theorem art6_designation_provision_article : art6Designation.provision.article = .ordinary 6 := by decide

theorem art10_final_award_bar_iff (awardMade : FactStatus) (sameDispute : FactStatus) (reapplication : FactStatus) :
    art10FinalAwardBar.expected awardMade sameDispute reapplication = .established ↔
      awardMade = .established ∧ sameDispute = .established ∧ reapplication = .established := by
  cases awardMade <;> cases sameDispute <;> cases reapplication <;> decide

theorem art10_final_award_bar_provision_article : art10FinalAwardBar.provision.article = .ordinary 10 := by decide

theorem art10_set_aside_remedies_iff (setAside : FactStatus) (newAgreement : FactStatus) (reapply : FactStatus) (litigate : FactStatus) :
    art10SetAsideRemedies.expected setAside newAgreement reapply litigate = .established ↔
      setAside = .established ∧ newAgreement = .established ∧ (reapply = .established ∨ litigate = .established) := by
  cases setAside <;> cases newAgreement <;> cases reapply <;> cases litigate <;> decide

theorem art10_set_aside_remedies_provision_article : art10SetAsideRemedies.provision.article = .ordinary 10 := by decide

theorem art11_online_permission_iff (online : FactStatus) (objection : FactStatus) :
    art11OnlinePermission.expected online objection = .established ↔
      online = .established ∧ objection = .negated := by
  cases online <;> cases objection <;> decide

theorem art11_online_permission_provision_article : art11OnlinePermission.provision.article = .ordinary 11 := by decide

theorem art11_online_equal_effect_iff (onlineActivity : FactStatus) (equalEffect : FactStatus) :
    art11OnlineEqualEffect.expected onlineActivity equalEffect = .established ↔
      onlineActivity = .established ∧ equalEffect = .established := by
  cases onlineActivity <;> cases equalEffect <;> decide

theorem art11_online_equal_effect_provision_article : art11OnlineEqualEffect.provision.article = .ordinary 11 := by decide

theorem art13_establishment_sites_iff (capitalCity : FactStatus) (otherCity : FactStatus) (noLayered : FactStatus) :
    art13EstablishmentSites.expected capitalCity otherCity noLayered = .established ↔
      (capitalCity = .established ∨ otherCity = .established) ∧ noLayered = .established := by
  cases capitalCity <;> cases otherCity <;> cases noLayered <;> decide

theorem art13_establishment_sites_provision_article : art13EstablishmentSites.provision.article = .ordinary 13 := by decide

theorem art13_organization_iff (establishedUnderArt13 : FactStatus) (cityGov : FactStatus) (chambers : FactStatus) :
    art13Organization.expected establishedUnderArt13 cityGov chambers = .established ↔
      establishedUnderArt13 = .established ∧ cityGov = .established ∧ chambers = .established := by
  cases establishedUnderArt13 <;> cases cityGov <;> cases chambers <;> decide

theorem art13_organization_provision_article : art13Organization.provision.article = .ordinary 13 := by decide

theorem art14_registration_iff (establishedUnderArt13 : FactStatus) (registration : FactStatus) :
    art14Registration.expected establishedUnderArt13 registration = .established ↔
      establishedUnderArt13 = .established ∧ registration = .established := by
  cases establishedUnderArt13 <;> cases registration <;> decide

theorem art14_registration_provision_article : art14Registration.provision.article = .ordinary 14 := by decide

theorem art14_filing_iff (cofccEstablished : FactStatus) (filing : FactStatus) :
    art14Filing.expected cofccEstablished filing = .established ↔
      cofccEstablished = .established ∧ filing = .established := by
  cases cofccEstablished <;> cases filing <;> decide

theorem art14_filing_provision_article : art14Filing.provision.article = .ordinary 14 := by decide

theorem art15_conditions_iff (nameDomicileCharter : FactStatus) (property : FactStatus) (members : FactStatus) (arbitrators : FactStatus) :
    art15Conditions.expected nameDomicileCharter property members arbitrators = .established ↔
      nameDomicileCharter = .established ∧ property = .established ∧ members = .established ∧ arbitrators = .established := by
  cases nameDomicileCharter <;> cases property <;> cases members <;> cases arbitrators <;> decide

theorem art15_conditions_provision_article : art15Conditions.provision.article = .ordinary 15 := by decide

theorem art15_charter_iff (charter : FactStatus) (accordingToLaw : FactStatus) :
    art15Charter.expected charter accordingToLaw = .established ↔
      charter = .established ∧ accordingToLaw = .established := by
  cases charter <;> cases accordingToLaw <;> decide

theorem art15_charter_provision_article : art15Charter.provision.article = .ordinary 15 := by decide

theorem art16_change_registration_iff (changedItems : FactStatus) (application : FactStatus) (changeRegistration : FactStatus) :
    art16ChangeRegistration.expected changedItems application changeRegistration = .established ↔
      changedItems = .established ∧ application = .established ∧ changeRegistration = .established := by
  cases changedItems <;> cases application <;> cases changeRegistration <;> decide

theorem art16_change_registration_provision_article : art16ChangeRegistration.provision.article = .ordinary 16 := by decide

theorem art17_termination_iff (terminated : FactStatus) (cancellation : FactStatus) :
    art17Termination.expected terminated cancellation = .established ↔
      terminated = .established ∧ cancellation = .established := by
  cases terminated <;> cases cancellation <;> decide

theorem art17_termination_provision_article : art17Termination.provision.article = .ordinary 17 := by decide

theorem art18_tenure_iff (termExpired : FactStatus) (election : FactStatus) (replacementRatio : FactStatus) :
    art18Tenure.expected termExpired election replacementRatio = .established ↔
      termExpired = .established ∧ election = .established ∧ replacementRatio = .established := by
  cases termExpired <;> cases election <;> cases replacementRatio <;> decide

theorem art18_tenure_provision_article : art18Tenure.provision.article = .ordinary 18 := by decide

theorem art19_supervision_iff (violation : FactStatus) (investigate : FactStatus) (liability : FactStatus) (transfer : FactStatus) :
    art19Supervision.expected violation investigate liability transfer = .established ↔
      violation = .established ∧ investigate = .established ∧ liability = .established ∧ transfer = .established := by
  cases violation <;> cases investigate <;> cases liability <;> cases transfer <;> decide

theorem art19_supervision_provision_article : art19Supervision.provision.article = .ordinary 19 := by decide

theorem art22_public_officer_bar_iff (legalProhibition : FactStatus) (concurrentPost : FactStatus) :
    art22PublicOfficerBar.expected legalProhibition concurrentPost = .established ↔
      legalProhibition = .established ∧ concurrentPost = .established := by
  cases legalProhibition <;> cases concurrentPost <;> decide

theorem art22_public_officer_bar_provision_article : art22PublicOfficerBar.provision.article = .ordinary 22 := by decide

theorem art22_overseas_arbitrators_iff (specialistKnowledge : FactStatus) (overseasAppointment : FactStatus) :
    art22OverseasArbitrators.expected specialistKnowledge overseasAppointment = .established ↔
      specialistKnowledge = .established ∧ overseasAppointment = .established := by
  cases specialistKnowledge <;> cases overseasAppointment <;> decide

theorem art22_overseas_arbitrators_provision_article : art22OverseasArbitrators.provision.article = .ordinary 22 := by decide

theorem art23_removal_iff (disqualified : FactStatus) (removal : FactStatus) :
    art23Removal.expected disqualified removal = .established ↔
      disqualified = .established ∧ removal = .established := by
  cases disqualified <;> cases removal <;> decide

theorem art23_removal_provision_article : art23Removal.provision.article = .ordinary 23 := by decide

theorem art3_scope_pending_and_negated :
    art3Scope.expected .undetermined .established .undetermined = .undetermined ∧
    art3Scope.expected .established .negated .undetermined = .undetermined ∧
    art3Scope.expected .negated .established .established = .negated := by decide

theorem art3_bar_three_states :
    art3NonArbitrable.expected .established .undetermined = .established ∧
    art3NonArbitrable.expected .undetermined .undetermined = .undetermined ∧
    art3NonArbitrable.expected .negated .negated = .negated := by decide

theorem art4_voluntary_gate :
    art4Voluntary.expected .negated .established .established = .negated ∧
    art4Voluntary.expected .undetermined .established .established = .undetermined ∧
    art4NoAgreement.expected .established .undetermined = .undetermined := by decide

theorem art5_proviso_states :
    art5CourtRejection.expected .established .established .negated = .established ∧
    art5CourtRejection.expected .established .established .established = .negated ∧
    art5CourtRejection.expected .established .established .undetermined = .undetermined := by decide

theorem art6_designation_three_states :
    art6Designation.expected .established .established = .established ∧
    art6Designation.expected .established .undetermined = .undetermined ∧
    art6Designation.expected .negated .established = .negated := by decide

theorem art10_final_and_remedies :
    art10FinalAwardBar.expected .established .established .established = .established ∧
    art10FinalAwardBar.expected .undetermined .established .established = .undetermined ∧
    art10SetAsideRemedies.expected .established .established .negated .established = .established ∧
    art10SetAsideRemedies.expected .established .undetermined .established .established = .undetermined := by decide

theorem art11_online_states :
    art11OnlinePermission.expected .established .negated = .established ∧
    art11OnlinePermission.expected .established .undetermined = .undetermined ∧
    art11OnlinePermission.expected .established .established = .negated ∧
    art11OnlineEqualEffect.expected .undetermined .established = .undetermined := by decide

theorem art13_sites_and_organization :
    art13EstablishmentSites.expected .negated .established .established = .established ∧
    art13EstablishmentSites.expected .negated .negated .established = .negated ∧
    art13EstablishmentSites.expected .established .undetermined .undetermined = .undetermined ∧
    art13Organization.expected .negated .established .established = .negated := by decide

theorem art14_two_tracks :
    art14Registration.expected .established .established = .established ∧
    art14Filing.expected .established .undetermined = .undetermined ∧
    art14Registration.expected .negated .established = .negated := by decide

theorem art15_conditions_and_charter :
    art15Conditions.expected .established .established .established .established = .established ∧
    art15Conditions.expected .established .established .established .undetermined = .undetermined ∧
    art15Conditions.expected .negated .established .established .established = .negated ∧
    art15Charter.expected .established .established = .established := by decide

theorem art16_17_registration_gates :
    art16ChangeRegistration.expected .established .established .undetermined = .undetermined ∧
    art17Termination.expected .established .established = .established ∧
    art17Termination.expected .undetermined .established = .undetermined := by decide

theorem art18_tenure_gate :
    art18Tenure.expected .negated .established .established = .negated ∧
    art18Tenure.expected .established .undetermined .established = .undetermined := by decide

theorem art19_two_triggers :
    art19Supervision.expected .established .established .established .established = .established ∧
    art19Supervision.expected .established .established .negated .established = .negated ∧
    art19Supervision.expected .undetermined .established .established .established = .undetermined := by decide

theorem art22_officer_and_overseas :
    art22PublicOfficerBar.expected .established .established = .established ∧
    art22PublicOfficerBar.expected .undetermined .established = .undetermined ∧
    art22OverseasArbitrators.expected .established .established = .established := by decide

theorem art23_removal_gate :
    art23Removal.expected .established .established = .established ∧
    art23Removal.expected .undetermined .established = .undetermined := by decide

theorem art18_expert_ratio_edges :
    art18ExpertRatio.expected 2 3 .established = .established ∧
    art18ExpertRatio.expected 1 3 .established = .negated ∧
    art18ExpertRatio.expected 4 6 .established = .established ∧
    art18ExpertRatio.expected 0 0 .established = .established ∧
    art18ExpertRatio.expected 2 3 .undetermined = .undetermined ∧
    art18ExpertRatio.expected 2 3 .negated = .negated := by decide

theorem art18_expert_ratio_provision_article : art18ExpertRatio.provision.article = .ordinary 18 := by decide

theorem art26_levels_first (s n p r : FactStatus) :
    (art26SupervisionLevels.expected s n p r).1 = s.and n := by
  cases s <;> cases n <;> cases p <;> cases r <;> decide

theorem art26_levels_second (s n p r : FactStatus) :
    (art26SupervisionLevels.expected s n p r).2 = p.and r := by
  cases s <;> cases n <;> cases p <;> cases r <;> decide

theorem art26_levels_distinct :
    art26SupervisionLevels.expected .established .established .established .negated =
      (.established, .negated) ∧
    art26SupervisionLevels.expected .established .negated .established .established =
      (.negated, .established) ∧
    art26SupervisionLevels.expected .undetermined .established .established .established =
      (.undetermined, .established) := by decide

theorem art26_supervision_levels_provision_article : art26SupervisionLevels.provision.article = .ordinary 26 := by decide

-- PROJECTION_BLOCK_START

@[legal_model, legal_non_action] inductive ArbitrationInstitutionNormClause where
  | art3p1s0
  | art3p2s0
  | art4p1s0
  | art4p1s1
  | art5p1s0
  | art6p1s0
  | art6p2s0
  | art10p1s0
  | art10p1s1
  | art10p2s0
  | art11p1s0
  | art11p2s0
  | art13p1s0
  | art13p2s0
  | art14p1s0
  | art14p2s0
  | art14p3s0
  | art15p1s0
  | art15p2s0
  | art16p1s0
  | art17p1s0
  | art18p1s0
  | art18p2s0
  | art18p3s0
  | art19p1s0
  | art19p2s0
  | art19p3s0
  | art22p1s0
  | art22p2s0
  | art22p3s0
  | art23p1s0
  | art23p2s0
  | art26p1s0
  | art26p2s0
  | art3p2intro
  | art3p2i1
  | art3p2i2
  | art15p1i1
  | art15p1i2
  | art15p1i3
  | art15p1i4
  | art22p1i1
  | art22p1i2
  | art22p1i3
  | art22p1i4
  | art22p1i5
  deriving DecidableEq

@[legal_model] def art3p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "1" "平等主体的自然人、法人、非法人组织之间发生的合同纠纷和其他财产权益纠纷，可以仲裁。").literalModel
    "核对第3条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art3p1s0]

@[legal_model] def art3p1s0Mapping : LegalModel.EnumerationMapping art3p1s0Model :=
  art3p1s0Model.mapSingleExplicit "平等主体的自然人、法人、非法人组织之间发生的合同纠纷和其他财产权益纠纷，可以仲裁" [.art3p1s0]

@[norm_projection] def art3p1s0Projection : LegalModel.EnumerationProjection art3p1s0Model :=
  art3p1s0Mapping.statement .permission "平等主体的自然人、法人、非法人组织"
    (decode := art3p1s0Mapping.decodeExact "可以仲裁合同纠纷和其他财产权益纠纷" "平等主体的自然人、法人、非法人组织之间发生的合同纠纷和其他财产权益纠纷，可以仲裁")
    (prerequisites := ["纠纷发生在平等主体的自然人、法人、非法人组织之间", "属于合同纠纷或其他财产权益纠纷"])

@[legal_model] def art3p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "2" "下列纠纷不能仲裁：（一）婚姻、收养、监护、扶养、继承纠纷；（二）依法应当由行政机关处理的行政争议。").literalModel
    "核对第3条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art3p2s0]

@[legal_model] def art3p2s0Mapping : LegalModel.EnumerationMapping art3p2s0Model :=
  art3p2s0Model.mapSingleExplicit "下列纠纷不能仲裁：（一）婚姻、收养、监护、扶养、继承纠纷；（二）依法应当由行政机关处理的行政争议" [.art3p2s0]

@[norm_projection] def art3p2s0Projection : LegalModel.EnumerationProjection art3p2s0Model :=
  art3p2s0Mapping.statement .prohibition "当事人"
    (decode := art3p2s0Mapping.decodeExact "不能仲裁婚姻、收养、监护、扶养、继承纠纷和依法应当由行政机关处理的行政争议" "下列纠纷不能仲裁：（一）婚姻、收养、监护、扶养、继承纠纷；（二）依法应当由行政机关处理的行政争议")

@[legal_model] def art4p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 4) "1" "当事人选择仲裁方式解决纠纷，应当遵循自愿原则，达成仲裁协议。").literalModel
    "核对第4条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art4p1s0]

@[legal_model] def art4p1s0Mapping : LegalModel.EnumerationMapping art4p1s0Model :=
  art4p1s0Model.mapSingleExplicit "当事人选择仲裁方式解决纠纷，应当遵循自愿原则，达成仲裁协议" [.art4p1s0]

@[norm_projection] def art4p1s0Projection : LegalModel.EnumerationProjection art4p1s0Model :=
  art4p1s0Mapping.statement .duty "当事人"
    (decode := art4p1s0Mapping.decodeExact "选择仲裁方式解决纠纷应当遵循自愿原则，达成仲裁协议" "当事人选择仲裁方式解决纠纷，应当遵循自愿原则，达成仲裁协议")
    (prerequisites := ["当事人选择仲裁方式解决纠纷"])

@[legal_model] def art4p1s1Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 4) "1" "没有仲裁协议，一方申请仲裁的，仲裁机构不予受理。").literalModel
    "核对第4条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art4p1s1]

@[legal_model] def art4p1s1Mapping : LegalModel.EnumerationMapping art4p1s1Model :=
  art4p1s1Model.mapSingleExplicit "没有仲裁协议，一方申请仲裁的，仲裁机构不予受理" [.art4p1s1]

@[norm_projection] def art4p1s1Projection : LegalModel.EnumerationProjection art4p1s1Model :=
  art4p1s1Mapping.statement .procedure "仲裁机构"
    (decode := art4p1s1Mapping.decodeExact "对没有仲裁协议而一方申请仲裁的，不予受理" "没有仲裁协议，一方申请仲裁的，仲裁机构不予受理")
    (prerequisites := ["没有仲裁协议", "一方申请仲裁"])

@[legal_model] def art5p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 5) "1" "当事人达成仲裁协议，一方向人民法院提起诉讼的，人民法院不予受理，但仲裁协议无效或者法律另有规定的除外。").literalModel
    "核对第5条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art5p1s0]

@[legal_model] def art5p1s0Mapping : LegalModel.EnumerationMapping art5p1s0Model :=
  art5p1s0Model.mapSingleExplicit "当事人达成仲裁协议，一方向人民法院提起诉讼的，人民法院不予受理，但仲裁协议无效或者法律另有规定的除外" [.art5p1s0]

@[norm_projection] def art5p1s0Projection : LegalModel.EnumerationProjection art5p1s0Model :=
  art5p1s0Mapping.statement .procedure "人民法院"
    (decode := art5p1s0Mapping.decodeExact "对当事人达成仲裁协议后一方向人民法院提起的诉讼，不予受理" "当事人达成仲裁协议，一方向人民法院提起诉讼的，人民法院不予受理，但仲裁协议无效或者法律另有规定的除外")
    (prerequisites := ["当事人达成仲裁协议", "一方向人民法院提起诉讼"])
    (exceptions := ["仲裁协议无效", "法律另有规定"])

@[legal_model] def art6p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 6) "1" "仲裁机构应当由当事人协议选定。").literalModel
    "核对第6条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art6p1s0]

@[legal_model] def art6p1s0Mapping : LegalModel.EnumerationMapping art6p1s0Model :=
  art6p1s0Model.mapSingleExplicit "仲裁机构应当由当事人协议选定" [.art6p1s0]

@[norm_projection] def art6p1s0Projection : LegalModel.EnumerationProjection art6p1s0Model :=
  art6p1s0Mapping.statement .duty "当事人"
    (decode := art6p1s0Mapping.decodeExact "仲裁机构应当由当事人协议选定" "仲裁机构应当由当事人协议选定")

@[legal_model] def art6p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 6) "2" "仲裁不实行级别管辖和地域管辖。").literalModel
    "核对第6条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art6p2s0]

@[legal_model] def art6p2s0Mapping : LegalModel.EnumerationMapping art6p2s0Model :=
  art6p2s0Model.mapSingleExplicit "仲裁不实行级别管辖和地域管辖" [.art6p2s0]

@[norm_projection] def art6p2s0Projection : LegalModel.EnumerationProjection art6p2s0Model :=
  art6p2s0Mapping.statement .other "仲裁机构"
    (decode := art6p2s0Mapping.decodeExact "仲裁不实行级别管辖和地域管辖" "仲裁不实行级别管辖和地域管辖")

@[legal_model] def art10p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 10) "1" "仲裁实行一裁终局的制度。").literalModel
    "核对第10条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art10p1s0]

@[legal_model] def art10p1s0Mapping : LegalModel.EnumerationMapping art10p1s0Model :=
  art10p1s0Model.mapSingleExplicit "仲裁实行一裁终局的制度" [.art10p1s0]

@[norm_projection] def art10p1s0Projection : LegalModel.EnumerationProjection art10p1s0Model :=
  art10p1s0Mapping.statement .other "仲裁机构"
    (decode := art10p1s0Mapping.decodeExact "仲裁实行一裁终局的制度" "仲裁实行一裁终局的制度")

@[legal_model] def art10p1s1Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 10) "1" "裁决作出后，当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理。").literalModel
    "核对第10条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art10p1s1]

@[legal_model] def art10p1s1Mapping : LegalModel.EnumerationMapping art10p1s1Model :=
  art10p1s1Model.mapSingleExplicit "裁决作出后，当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理" [.art10p1s1]

@[norm_projection] def art10p1s1Projection : LegalModel.EnumerationProjection art10p1s1Model :=
  art10p1s1Mapping.statement .procedure "仲裁机构或者人民法院"
    (decode := art10p1s1Mapping.decodeExact "裁决作出后，当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，不予受理" "裁决作出后，当事人就同一纠纷再申请仲裁或者向人民法院提起诉讼的，仲裁机构或者人民法院不予受理")
    (prerequisites := ["裁决已作出", "当事人就同一纠纷再申请仲裁或提起诉讼"])

@[legal_model] def art10p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 10) "2" "裁决被人民法院依法裁定撤销或者不予执行的，当事人就该纠纷可以根据双方重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼。").literalModel
    "核对第10条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art10p2s0]

@[legal_model] def art10p2s0Mapping : LegalModel.EnumerationMapping art10p2s0Model :=
  art10p2s0Model.mapSingleExplicit "裁决被人民法院依法裁定撤销或者不予执行的，当事人就该纠纷可以根据双方重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼" [.art10p2s0]

@[norm_projection] def art10p2s0Projection : LegalModel.EnumerationProjection art10p2s0Model :=
  art10p2s0Mapping.statement .permission "当事人"
    (decode := art10p2s0Mapping.decodeExact "可以根据双方重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼" "裁决被人民法院依法裁定撤销或者不予执行的，当事人就该纠纷可以根据双方重新达成的仲裁协议申请仲裁，也可以向人民法院提起诉讼")
    (prerequisites := ["裁决被人民法院依法裁定撤销或者不予执行"])

@[legal_model] def art11p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 11) "1" "仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外。").literalModel
    "核对第11条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art11p1s0]

@[legal_model] def art11p1s0Mapping : LegalModel.EnumerationMapping art11p1s0Model :=
  art11p1s0Model.mapSingleExplicit "仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外" [.art11p1s0]

@[norm_projection] def art11p1s0Projection : LegalModel.EnumerationProjection art11p1s0Model :=
  art11p1s0Mapping.statement .permission "仲裁机构"
    (decode := art11p1s0Mapping.decodeExact "仲裁活动可以通过信息网络在线进行" "仲裁活动可以通过信息网络在线进行，但当事人明确表示不同意的除外")
    (exceptions := ["当事人明确表示不同意"])

@[legal_model] def art11p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 11) "2" "仲裁活动通过信息网络在线进行的，与线下仲裁活动具有同等法律效力。").literalModel
    "核对第11条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art11p2s0]

@[legal_model] def art11p2s0Mapping : LegalModel.EnumerationMapping art11p2s0Model :=
  art11p2s0Model.mapSingleExplicit "仲裁活动通过信息网络在线进行的，与线下仲裁活动具有同等法律效力" [.art11p2s0]

@[norm_projection] def art11p2s0Projection : LegalModel.EnumerationProjection art11p2s0Model :=
  art11p2s0Mapping.statement .effect "仲裁机构"
    (decode := art11p2s0Mapping.decodeExact "通过信息网络在线进行的仲裁活动与线下仲裁活动具有同等法律效力" "仲裁活动通过信息网络在线进行的，与线下仲裁活动具有同等法律效力")
    (prerequisites := ["仲裁活动通过信息网络在线进行"])

@[legal_model] def art13p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 13) "1" "仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立。").literalModel
    "核对第13条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art13p1s0]

@[legal_model] def art13p1s0Mapping : LegalModel.EnumerationMapping art13p1s0Model :=
  art13p1s0Model.mapSingleExplicit "仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立" [.art13p1s0]

@[norm_projection] def art13p1s0Projection : LegalModel.EnumerationProjection art13p1s0Model :=
  art13p1s0Mapping.statement .permission "仲裁机构"
    (decode := art13p1s0Mapping.decodeExact "在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立" "仲裁机构可以在直辖市和省、自治区人民政府所在地的市设立，也可以根据需要在其他设区的市设立，不按行政区划层层设立")

@[legal_model] def art13p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 13) "2" "仲裁机构由前款规定的市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人。").literalModel
    "核对第13条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art13p2s0]

@[legal_model] def art13p2s0Mapping : LegalModel.EnumerationMapping art13p2s0Model :=
  art13p2s0Model.mapSingleExplicit "仲裁机构由前款规定的市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人" [.art13p2s0]

@[norm_projection] def art13p2s0Projection : LegalModel.EnumerationProjection art13p2s0Model :=
  art13p2s0Mapping.statement .duty "市的人民政府"
    (decode := art13p2s0Mapping.decodeExact "组织有关部门和商会统一组建仲裁机构" "仲裁机构由前款规定的市的人民政府组织有关部门和商会统一组建，属于公益性非营利法人")
    (prerequisites := ["依据前款规定设立仲裁机构"])

@[legal_model] def art14p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 14) "1" "依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记。").literalModel
    "核对第14条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art14p1s0]

@[legal_model] def art14p1s0Mapping : LegalModel.EnumerationMapping art14p1s0Model :=
  art14p1s0Model.mapSingleExplicit "依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记" [.art14p1s0]

@[norm_projection] def art14p1s0Projection : LegalModel.EnumerationProjection art14p1s0Model :=
  art14p1s0Mapping.statement .duty "仲裁机构"
    (decode := art14p1s0Mapping.decodeExact "应当经省、自治区、直辖市人民政府司法行政部门登记" "依据本法第十三条设立的仲裁机构，应当经省、自治区、直辖市人民政府司法行政部门登记")
    (prerequisites := ["依据本法第十三条设立"])

@[legal_model] def art14p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 14) "2" "经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案。").literalModel
    "核对第14条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art14p2s0]

@[legal_model] def art14p2s0Mapping : LegalModel.EnumerationMapping art14p2s0Model :=
  art14p2s0Model.mapSingleExplicit "经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案" [.art14p2s0]

@[norm_projection] def art14p2s0Projection : LegalModel.EnumerationProjection art14p2s0Model :=
  art14p2s0Mapping.statement .duty "经国务院批准由中国国际商会组织设立的仲裁机构"
    (decode := art14p2s0Mapping.decodeExact "向国务院司法行政部门备案" "经国务院批准由中国国际商会组织设立的仲裁机构向国务院司法行政部门备案")

@[legal_model] def art14p3s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 14) "3" "仲裁机构登记管理的具体办法由国务院制定。").literalModel
    "核对第14条第3款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art14p3s0]

@[legal_model] def art14p3s0Mapping : LegalModel.EnumerationMapping art14p3s0Model :=
  art14p3s0Model.mapSingleExplicit "仲裁机构登记管理的具体办法由国务院制定" [.art14p3s0]

@[norm_projection] def art14p3s0Projection : LegalModel.EnumerationProjection art14p3s0Model :=
  art14p3s0Mapping.statement .authority "国务院"
    (decode := art14p3s0Mapping.decodeExact "制定仲裁机构登记管理的具体办法" "仲裁机构登记管理的具体办法由国务院制定")

@[legal_model] def art15p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1" "仲裁机构应当具备下列条件：").literalModel
    "核对第15条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art15p1s0]

@[legal_model] def art15p1s0Mapping : LegalModel.EnumerationMapping art15p1s0Model :=
  art15p1s0Model.mapSingleExplicit "仲裁机构应当具备下列条件：" [.art15p1s0]

@[norm_projection] def art15p1s0Projection : LegalModel.EnumerationProjection art15p1s0Model :=
  art15p1s0Mapping.statement .duty "仲裁机构"
    (decode := art15p1s0Mapping.decodeExact "应当具备下列条件：有自己的名称、住所和章程；有必要的财产；有符合本法规定的组成人员；有聘任的仲裁员" "仲裁机构应当具备下列条件：")

@[legal_model] def art15p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "2" "仲裁机构的章程应当依照本法制定。").literalModel
    "核对第15条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art15p2s0]

@[legal_model] def art15p2s0Mapping : LegalModel.EnumerationMapping art15p2s0Model :=
  art15p2s0Model.mapSingleExplicit "仲裁机构的章程应当依照本法制定" [.art15p2s0]

@[norm_projection] def art15p2s0Projection : LegalModel.EnumerationProjection art15p2s0Model :=
  art15p2s0Mapping.statement .duty "仲裁机构"
    (decode := art15p2s0Mapping.decodeExact "章程应当依照本法制定" "仲裁机构的章程应当依照本法制定")

@[legal_model] def art16p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 16) "1" "仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记。").literalModel
    "核对第16条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art16p1s0]

@[legal_model] def art16p1s0Mapping : LegalModel.EnumerationMapping art16p1s0Model :=
  art16p1s0Model.mapSingleExplicit "仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记" [.art16p1s0]

@[norm_projection] def art16p1s0Projection : LegalModel.EnumerationProjection art16p1s0Model :=
  art16p1s0Mapping.statement .duty "仲裁机构"
    (decode := art16p1s0Mapping.decodeExact "变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记" "仲裁机构变更名称、住所、章程、法定代表人、组成人员的，应当提出申请，依法办理变更登记")
    (prerequisites := ["变更名称、住所、章程、法定代表人、组成人员"])

@[legal_model] def art17p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 17) "1" "仲裁机构终止的，依法办理注销登记。").literalModel
    "核对第17条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art17p1s0]

@[legal_model] def art17p1s0Mapping : LegalModel.EnumerationMapping art17p1s0Model :=
  art17p1s0Model.mapSingleExplicit "仲裁机构终止的，依法办理注销登记" [.art17p1s0]

@[norm_projection] def art17p1s0Projection : LegalModel.EnumerationProjection art17p1s0Model :=
  art17p1s0Mapping.statement .duty "仲裁机构"
    (decode := art17p1s0Mapping.decodeExact "依法办理注销登记" "仲裁机构终止的，依法办理注销登记")
    (prerequisites := ["仲裁机构终止"])

@[legal_model] def art18p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 18) "1" "仲裁机构的组成人员包括主任一人、副主任二至四人和委员七至十一人。").literalModel
    "核对第18条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art18p1s0]

@[legal_model] def art18p1s0Mapping : LegalModel.EnumerationMapping art18p1s0Model :=
  art18p1s0Model.mapSingleExplicit "仲裁机构的组成人员包括主任一人、副主任二至四人和委员七至十一人" [.art18p1s0]

@[norm_projection] def art18p1s0Projection : LegalModel.EnumerationProjection art18p1s0Model :=
  art18p1s0Mapping.statement .composition "仲裁机构"
    (decode := art18p1s0Mapping.decodeExact "组成人员包括主任一人、副主任二至四人和委员七至十一人" "仲裁机构的组成人员包括主任一人、副主任二至四人和委员七至十一人")
    (quantityConstraint := some "主任一人、副主任二至四人、委员七至十一人")

@[legal_model] def art18p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 18) "2" "仲裁机构的组成人员由法律、经济贸易、科学技术专家和有实际工作经验的人员担任。仲裁机构的组成人员中，法律、经济贸易、科学技术专家不得少于三分之二。").literalModel
    "核对第18条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art18p2s0]

@[legal_model] def art18p2s0Mapping : LegalModel.EnumerationMapping art18p2s0Model :=
  art18p2s0Model.mapSingleExplicit "仲裁机构的组成人员由法律、经济贸易、科学技术专家和有实际工作经验的人员担任。仲裁机构的组成人员中，法律、经济贸易、科学技术专家不得少于三分之二" [.art18p2s0]

@[norm_projection] def art18p2s0Projection : LegalModel.EnumerationProjection art18p2s0Model :=
  art18p2s0Mapping.statement .duty "仲裁机构的组成人员"
    (decode := art18p2s0Mapping.decodeExact "由法律、经济贸易、科学技术专家和有实际工作经验的人员担任；法律、经济贸易、科学技术专家不得少于三分之二" "仲裁机构的组成人员由法律、经济贸易、科学技术专家和有实际工作经验的人员担任。仲裁机构的组成人员中，法律、经济贸易、科学技术专家不得少于三分之二")
    (quantityConstraint := some "法律、经济贸易、科学技术专家不得少于三分之二")

@[legal_model] def art18p3s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 18) "3" "仲裁机构的组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员。").literalModel
    "核对第18条第3款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art18p3s0]

@[legal_model] def art18p3s0Mapping : LegalModel.EnumerationMapping art18p3s0Model :=
  art18p3s0Model.mapSingleExplicit "仲裁机构的组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员" [.art18p3s0]

@[norm_projection] def art18p3s0Projection : LegalModel.EnumerationProjection art18p3s0Model :=
  art18p3s0Mapping.statement .duty "仲裁机构的组成人员"
    (decode := art18p3s0Mapping.decodeExact "每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员" "仲裁机构的组成人员每届任期五年，任期届满的应当依法换届，更换不少于三分之一的组成人员")
    (prerequisites := ["任期届满"])
    (proceduralTiming := some "每届任期五年") (quantityConstraint := some "更换不少于三分之一的组成人员")

@[legal_model] def art19p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 19) "1" "仲裁机构应当依照法律法规和章程规定，建立健全内部治理结构，明确决策、执行、监督等方面的职责权限和程序。").literalModel
    "核对第19条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art19p1s0]

@[legal_model] def art19p1s0Mapping : LegalModel.EnumerationMapping art19p1s0Model :=
  art19p1s0Model.mapSingleExplicit "仲裁机构应当依照法律法规和章程规定，建立健全内部治理结构，明确决策、执行、监督等方面的职责权限和程序" [.art19p1s0]

@[norm_projection] def art19p1s0Projection : LegalModel.EnumerationProjection art19p1s0Model :=
  art19p1s0Mapping.statement .duty "仲裁机构"
    (decode := art19p1s0Mapping.decodeExact "依照法律法规和章程规定，建立健全内部治理结构，明确决策、执行、监督等方面的职责权限和程序" "仲裁机构应当依照法律法规和章程规定，建立健全内部治理结构，明确决策、执行、监督等方面的职责权限和程序")

@[legal_model] def art19p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 19) "2" "仲裁机构应当建立健全民主议事、人员管理、收费与财务管理、文件管理、投诉处理等制度。").literalModel
    "核对第19条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art19p2s0]

@[legal_model] def art19p2s0Mapping : LegalModel.EnumerationMapping art19p2s0Model :=
  art19p2s0Model.mapSingleExplicit "仲裁机构应当建立健全民主议事、人员管理、收费与财务管理、文件管理、投诉处理等制度" [.art19p2s0]

@[norm_projection] def art19p2s0Projection : LegalModel.EnumerationProjection art19p2s0Model :=
  art19p2s0Mapping.statement .duty "仲裁机构"
    (decode := art19p2s0Mapping.decodeExact "建立健全民主议事、人员管理、收费与财务管理、文件管理、投诉处理等制度" "仲裁机构应当建立健全民主议事、人员管理、收费与财务管理、文件管理、投诉处理等制度")

@[legal_model] def art19p3s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 19) "3" "仲裁机构应当加强对组成人员、工作人员及仲裁员的监督，对其在仲裁活动中的违法违纪行为及时依法调查处理；需要追究法律责任的，及时移送有关机关予以处理。").literalModel
    "核对第19条第3款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art19p3s0]

@[legal_model] def art19p3s0Mapping : LegalModel.EnumerationMapping art19p3s0Model :=
  art19p3s0Model.mapSingleExplicit "仲裁机构应当加强对组成人员、工作人员及仲裁员的监督，对其在仲裁活动中的违法违纪行为及时依法调查处理；需要追究法律责任的，及时移送有关机关予以处理" [.art19p3s0]

@[norm_projection] def art19p3s0Projection : LegalModel.EnumerationProjection art19p3s0Model :=
  art19p3s0Mapping.statement .duty "仲裁机构"
    (decode := art19p3s0Mapping.decodeExact "加强对组成人员、工作人员及仲裁员的监督，对其在仲裁活动中的违法违纪行为及时依法调查处理；需要追究法律责任的，及时移送有关机关予以处理" "仲裁机构应当加强对组成人员、工作人员及仲裁员的监督，对其在仲裁活动中的违法违纪行为及时依法调查处理；需要追究法律责任的，及时移送有关机关予以处理")
    (prerequisites := ["在仲裁活动中有违法违纪行为", "需要追究法律责任"])

@[legal_model] def art22p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "仲裁员应当符合下列条件之一：").literalModel
    "核对第22条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art22p1s0]

@[legal_model] def art22p1s0Mapping : LegalModel.EnumerationMapping art22p1s0Model :=
  art22p1s0Model.mapSingleExplicit "仲裁员应当符合下列条件之一：" [.art22p1s0]

@[norm_projection] def art22p1s0Projection : LegalModel.EnumerationProjection art22p1s0Model :=
  art22p1s0Mapping.statement .duty "仲裁员"
    (decode := art22p1s0Mapping.decodeExact "应当符合下列条件之一：通过国家统一法律职业资格考试取得法律职业资格，从事仲裁工作满八年的；律师执业满八年的；曾任法官、检察官满八年的；从事法律研究、教学工作并具有高级职称的；具有法律知识，从事法律、经济贸易、海事海商、科学技术等专业工作，并具有高级职称或者具有同等专业水平的" "仲裁员应当符合下列条件之一：")
    (quantityConstraint := some "从事仲裁工作满八年；律师执业满八年；曾任法官、检察官满八年")

@[legal_model] def art22p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "2" "《中华人民共和国监察官法》、《中华人民共和国法官法》、《中华人民共和国检察官法》等法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定。").literalModel
    "核对第22条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art22p2s0]

@[legal_model] def art22p2s0Mapping : LegalModel.EnumerationMapping art22p2s0Model :=
  art22p2s0Model.mapSingleExplicit "《中华人民共和国监察官法》、《中华人民共和国法官法》、《中华人民共和国检察官法》等法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定" [.art22p2s0]

@[norm_projection] def art22p2s0Projection : LegalModel.EnumerationProjection art22p2s0Model :=
  art22p2s0Mapping.statement .prohibition "公职人员"
    (decode := art22p2s0Mapping.decodeExact "不得兼任仲裁员（依照《中华人民共和国监察官法》、《中华人民共和国法官法》、《中华人民共和国检察官法》等法律规定）" "《中华人民共和国监察官法》、《中华人民共和国法官法》、《中华人民共和国检察官法》等法律规定有关公职人员不得兼任仲裁员的，依照其规定；其他公职人员兼任仲裁员的，应当遵守有关规定")
    (prerequisites := ["有关公职人员"])

@[legal_model] def art22p3s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "3" "仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员。").literalModel
    "核对第22条第3款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art22p3s0]

@[legal_model] def art22p3s0Mapping : LegalModel.EnumerationMapping art22p3s0Model :=
  art22p3s0Model.mapSingleExplicit "仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员" [.art22p3s0]

@[norm_projection] def art22p3s0Projection : LegalModel.EnumerationProjection art22p3s0Model :=
  art22p3s0Mapping.statement .permission "仲裁机构"
    (decode := art22p3s0Mapping.decodeExact "可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员" "仲裁机构可以从具有法律、经济贸易、海事海商、科学技术等专门知识的境外人士中聘任仲裁员")

@[legal_model] def art23p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 23) "1" "仲裁机构按照不同专业设仲裁员名册。").literalModel
    "核对第23条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art23p1s0]

@[legal_model] def art23p1s0Mapping : LegalModel.EnumerationMapping art23p1s0Model :=
  art23p1s0Model.mapSingleExplicit "仲裁机构按照不同专业设仲裁员名册" [.art23p1s0]

@[norm_projection] def art23p1s0Projection : LegalModel.EnumerationProjection art23p1s0Model :=
  art23p1s0Mapping.statement .duty "仲裁机构"
    (decode := art23p1s0Mapping.decodeExact "按照不同专业设仲裁员名册" "仲裁机构按照不同专业设仲裁员名册")

@[legal_model] def art23p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 23) "2" "仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名。").literalModel
    "核对第23条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art23p2s0]

@[legal_model] def art23p2s0Mapping : LegalModel.EnumerationMapping art23p2s0Model :=
  art23p2s0Model.mapSingleExplicit "仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名" [.art23p2s0]

@[norm_projection] def art23p2s0Projection : LegalModel.EnumerationProjection art23p2s0Model :=
  art23p2s0Mapping.statement .duty "仲裁机构"
    (decode := art23p2s0Mapping.decodeExact "应当将其除名" "仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形的，仲裁机构应当将其除名")
    (prerequisites := ["仲裁员有被开除公职、吊销律师执业证书或者被撤销高级职称等不再具备担任仲裁员条件情形"])

@[legal_model] def art26p1s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 26) "1" "国务院司法行政部门依法指导、监督全国仲裁工作，完善相关工作制度，统筹规划仲裁事业发展。").literalModel
    "核对第26条第1款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art26p1s0]

@[legal_model] def art26p1s0Mapping : LegalModel.EnumerationMapping art26p1s0Model :=
  art26p1s0Model.mapSingleExplicit "国务院司法行政部门依法指导、监督全国仲裁工作，完善相关工作制度，统筹规划仲裁事业发展" [.art26p1s0]

@[norm_projection] def art26p1s0Projection : LegalModel.EnumerationProjection art26p1s0Model :=
  art26p1s0Mapping.statement .authority "国务院司法行政部门"
    (decode := art26p1s0Mapping.decodeExact "依法指导、监督全国仲裁工作，完善相关工作制度，统筹规划仲裁事业发展" "国务院司法行政部门依法指导、监督全国仲裁工作，完善相关工作制度，统筹规划仲裁事业发展")
    (territorialScope := some "全国仲裁工作")

@[legal_model] def art26p2s0Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 26) "2" "省、自治区、直辖市人民政府司法行政部门依法指导、监督本行政区域内仲裁工作。").literalModel
    "核对第26条第2款抽取记录。"
    "仅覆盖本条本款对应抽取记录，不扩张原文外内容。"
    [.art26p2s0]

@[legal_model] def art26p2s0Mapping : LegalModel.EnumerationMapping art26p2s0Model :=
  art26p2s0Model.mapSingleExplicit "省、自治区、直辖市人民政府司法行政部门依法指导、监督本行政区域内仲裁工作" [.art26p2s0]

@[norm_projection] def art26p2s0Projection : LegalModel.EnumerationProjection art26p2s0Model :=
  art26p2s0Mapping.statement .authority "省、自治区、直辖市人民政府司法行政部门"
    (decode := art26p2s0Mapping.decodeExact "依法指导、监督本行政区域内仲裁工作" "省、自治区、直辖市人民政府司法行政部门依法指导、监督本行政区域内仲裁工作")
    (territorialScope := some "本行政区域内仲裁工作")
@[legal_model] def art3p2introModel : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "2" "下列纠纷不能仲裁").literalModel
    "核对第3条第2款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art3p2intro]

@[legal_model] def art3p2introMapping : LegalModel.EnumerationMapping art3p2introModel :=
  art3p2introModel.mapSingleExplicit "下列纠纷不能仲裁" [.art3p2intro]

@[legal_model] def art3p2i1Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "2" "婚姻、收养、监护、扶养、继承纠纷").literalModel
    "核对第3条第2款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art3p2i1]

@[legal_model] def art3p2i1Mapping : LegalModel.EnumerationMapping art3p2i1Model :=
  art3p2i1Model.mapSingleExplicit "婚姻、收养、监护、扶养、继承纠纷" [.art3p2i1]

@[legal_model] def art3p2i2Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 3) "2" "依法应当由行政机关处理的行政争议").literalModel
    "核对第3条第2款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art3p2i2]

@[legal_model] def art3p2i2Mapping : LegalModel.EnumerationMapping art3p2i2Model :=
  art3p2i2Model.mapSingleExplicit "依法应当由行政机关处理的行政争议" [.art3p2i2]

@[legal_model] def art15p1i1Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1" "有自己的名称、住所和章程").literalModel
    "核对第15条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art15p1i1]

@[legal_model] def art15p1i1Mapping : LegalModel.EnumerationMapping art15p1i1Model :=
  art15p1i1Model.mapSingleExplicit "有自己的名称、住所和章程" [.art15p1i1]

@[legal_model] def art15p1i2Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1" "有必要的财产").literalModel
    "核对第15条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art15p1i2]

@[legal_model] def art15p1i2Mapping : LegalModel.EnumerationMapping art15p1i2Model :=
  art15p1i2Model.mapSingleExplicit "有必要的财产" [.art15p1i2]

@[legal_model] def art15p1i3Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1" "有符合本法规定的组成人员").literalModel
    "核对第15条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art15p1i3]

@[legal_model] def art15p1i3Mapping : LegalModel.EnumerationMapping art15p1i3Model :=
  art15p1i3Model.mapSingleExplicit "有符合本法规定的组成人员" [.art15p1i3]

@[legal_model] def art15p1i4Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 15) "1" "有聘任的仲裁员").literalModel
    "核对第15条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art15p1i4]

@[legal_model] def art15p1i4Mapping : LegalModel.EnumerationMapping art15p1i4Model :=
  art15p1i4Model.mapSingleExplicit "有聘任的仲裁员" [.art15p1i4]

@[legal_model] def art22p1i1Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "通过国家统一法律职业资格考试取得法律职业资格，从事仲裁工作满八年的").literalModel
    "核对第22条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art22p1i1]

@[legal_model] def art22p1i1Mapping : LegalModel.EnumerationMapping art22p1i1Model :=
  art22p1i1Model.mapSingleExplicit "通过国家统一法律职业资格考试取得法律职业资格，从事仲裁工作满八年的" [.art22p1i1]

@[legal_model] def art22p1i2Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "律师执业满八年的").literalModel
    "核对第22条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art22p1i2]

@[legal_model] def art22p1i2Mapping : LegalModel.EnumerationMapping art22p1i2Model :=
  art22p1i2Model.mapSingleExplicit "律师执业满八年的" [.art22p1i2]

@[legal_model] def art22p1i3Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "曾任法官、检察官满八年的").literalModel
    "核对第22条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art22p1i3]

@[legal_model] def art22p1i3Mapping : LegalModel.EnumerationMapping art22p1i3Model :=
  art22p1i3Model.mapSingleExplicit "曾任法官、检察官满八年的" [.art22p1i3]

@[legal_model] def art22p1i4Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "从事法律研究、教学工作并具有高级职称的").literalModel
    "核对第22条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art22p1i4]

@[legal_model] def art22p1i4Mapping : LegalModel.EnumerationMapping art22p1i4Model :=
  art22p1i4Model.mapSingleExplicit "从事法律研究、教学工作并具有高级职称的" [.art22p1i4]

@[legal_model] def art22p1i5Model : LegalModel (List ArbitrationInstitutionNormClause) :=
  (CnLaw.LawSource.SourceText.inEdition ⟨"cn_09_004", "2025-09-12"⟩ (.ordinary 22) "1" "具有法律知识，从事法律、经济贸易、海事海商、科学技术等专业工作，并具有高级职称或者具有同等专业水平的").literalModel
    "核对第22条第1款印刷列举项原文材料。"
    "仅覆盖上游抽取合并记录未单列的官方原文片段，不扩张原文外内容。"
    [.art22p1i5]

@[legal_model] def art22p1i5Mapping : LegalModel.EnumerationMapping art22p1i5Model :=
  art22p1i5Model.mapSingleExplicit "具有法律知识，从事法律、经济贸易、海事海商、科学技术等专业工作，并具有高级职称或者具有同等专业水平的" [.art22p1i5]
-- PROJECTION_BLOCK_END

end CnLaw.Semantics.Arbitration.InstitutionsAndFundamentals
