import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 土地经营权的设立、流转、合同、登记与融资担保

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第二章第五节。

## 覆盖条号

- 建模：第 36、37、38、39、40、41、43、44、45、47 条（10 条）。
- 第 42 条（承包方单方解除的例外）与第 46 条（受让方再流转）已在
  `TransferRemedies.lean` 建模，本模块不重复。

## 建模口径

- 第 36 条：承包方可以自主决定依法采取出租（转包）、入股或者其他方式向他人流转土地经营权，
  并向发包方备案；自主决定、依法与流转方式三者共同构成流转权限，备案义务单独判断，未备案不
  回溯否定流转权限。
- 第 37 条：土地经营权人有权在合同约定期限内占有农村土地、自主开展农业生产经营并取得收益；
  权利成立以土地经营权人身份与在合同约定期限内为要件，占有、自主经营、取得收益为权利内容，
  不是权利成立的前提。
- 第 38 条：流转五项原则——依法、自愿、有偿且不得强迫或阻碍；不得改变土地所有权性质和
  农业用途、不得破坏农业综合生产能力和农业生态环境；流转期限不得超过承包期剩余期限（期限
  数值比较）；受让方须有农业经营能力或者资质；同等条件下本集体经济组织成员享有优先权。
- 第 39 条：流转价款由双方协商确定；流转收益归承包方所有，任何组织和个人不得擅自截留、扣缴。
- 第 40 条：流转应签订书面流转合同；合同一般包括八项条款；承包方将土地交由他人代耕不超过
  一年的，可以不签订书面合同。
- 第 41 条：流转期限五年以上的可以申请土地经营权登记；未登记不得对抗善意第三人。
- 第 43 条：经承包方同意，受让方可以依法投资改良土壤，建设农业生产附属、配套设施；
  并按照合同约定对其投资部分获得合理补偿。
- 第 44 条：承包方流转土地经营权的，其与发包方的承包关系不变。
- 第 45 条：县级以上地方人民政府应当建立工商企业等社会资本流转取得土地经营权的资格审查、
  项目审核和风险防范制度；本集体经济组织可以收取适量管理费用；具体办法由国务院主管部门规定。
  主体为授权条款，本模块只把制度要件与收费权限纳入判断，具体办法不建模。
- 第 47 条：承包方以承包地的土地经营权向金融机构融资担保的，向发包方备案；受让方以流转
  取得的土地经营权向金融机构融资担保的，须经承包方书面同意并向发包方备案；担保物权自融资担保合同
  生效时设立，可申请登记，未登记不得对抗善意第三人；实现担保物权时担保物权人就土地经营权
  优先受偿；具体办法由国务院有关部门规定。

## 规范空白（interpretiveGap，非立法缺陷）

- 第 38 条第（四）项"农业经营能力或者资质"的认定标准未由本条明确。
- 第 38 条第（五）项"同等条件"的比较项目与优先权行使程序未由本条明确。
- 第 39 条"协商确定"价款僵局的处理未由本条明确。
- 第 40 条第（一）项"住所"等条款的形式、第（八）项"违约责任"的内容属示范性条款。
- 第 41 条登记机构的登记程序、第 43 条"合理补偿"的计算标准未由本条明确。
- 第 45 条"适量管理费用"无量化标准，第 47 条融资担保的具体办法授权国务院有关部门规定。
- 第 45 条具体办法、第 47 条融资担保办法属 delegation 与混合授权，不列为立法缺陷。

第 45 条的制度建立义务与收费权限属制度化授权，第 43 条合理补偿属示范性安排，均不作
立法缺陷登记；全模块未登记 legislativeDefect，未发现条文自相矛盾意义上的缺陷。
零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.ManagementRight

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art36Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 36, "1"⟩
  quotation := "承包方可以自主决定依法采取出租（转包）、入股或者其他方式向他人流转土地经营权，并向发包方备案。"

@[legal_source] def art37Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 37, "1"⟩
  quotation := "土地经营权人有权在合同约定的期限内占有农村土地，自主开展农业生产经营并取得收益。"

@[legal_source] def art38Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 38, "1"⟩
  quotation := "土地经营权流转应当遵循以下原则：\n（一）依法、自愿、有偿，任何组织和个人不得强迫或者阻碍土地经营权流转；\n（二）不得改变土地所有权的性质和土地的农业用途，不得破坏农业综合生产能力和农业生态环境；\n（三）流转期限不得超过承包期的剩余期限；\n（四）受让方须有农业经营能力或者资质；\n（五）在同等条件下，本集体经济组织成员享有优先权。"

@[legal_source] def art39Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 39, "1"⟩
  quotation := "土地经营权流转的价款，应当由当事人双方协商确定。流转的收益归承包方所有，任何组织和个人不得擅自截留、扣缴。"

@[legal_source] def art40p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 40, "1"⟩
  quotation := "土地经营权流转，当事人双方应当签订书面流转合同。"

@[legal_source] def art40p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 40, "2"⟩
  quotation := "土地经营权流转合同一般包括以下条款：\n（一）双方当事人的姓名、住所；\n（二）流转土地的名称、坐落、面积、质量等级；\n（三）流转期限和起止日期；\n（四）流转土地的用途；\n（五）双方当事人的权利和义务；\n（六）流转价款及支付方式；\n（七）土地被依法征收、征用、占用时有关补偿费的归属；\n（八）违约责任。"

@[legal_source] def art40p3Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 40, "3"⟩
  quotation := "承包方将土地交由他人代耕不超过一年的，可以不签订书面合同。"

@[legal_source] def art41Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 41, "1"⟩
  quotation := "土地经营权流转期限为五年以上的，当事人可以向登记机构申请土地经营权登记。未经登记，不得对抗善意第三人。"

@[legal_source] def art43Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 43, "1"⟩
  quotation := "经承包方同意，受让方可以依法投资改良土壤，建设农业生产附属、配套设施，并按照合同约定对其投资部分获得合理补偿。"

@[legal_source] def art44Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 44, "1"⟩
  quotation := "承包方流转土地经营权的，其与发包方的承包关系不变。"

@[legal_source] def art45p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 45, "1"⟩
  quotation := "县级以上地方人民政府应当建立工商企业等社会资本通过流转取得土地经营权的资格审查、项目审核和风险防范制度。"

@[legal_source] def art45p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 45, "2"⟩
  quotation := "工商企业等社会资本通过流转取得土地经营权的，本集体经济组织可以收取适量管理费用。"

@[legal_source] def art45p3Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 45, "3"⟩
  quotation := "具体办法由国务院农业农村、林业和草原主管部门规定。"

@[legal_source] def art47p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 47, "1"⟩
  quotation := "承包方可以用承包地的土地经营权向金融机构融资担保，并向发包方备案。受让方通过流转取得的土地经营权，经承包方书面同意并向发包方备案，可以向金融机构融资担保。"

@[legal_source] def art47p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 47, "2"⟩
  quotation := "担保物权自融资担保合同生效时设立。当事人可以向登记机构申请登记；未经登记，不得对抗善意第三人。"

@[legal_source] def art47p3Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 47, "3"⟩
  quotation := "实现担保物权时，担保物权人有权就土地经营权优先受偿。"

@[legal_source] def art47p4Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 47, "4"⟩
  quotation := "土地经营权融资担保办法由国务院有关部门规定。"

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_not_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助常量化简，不对应独立规范判断"]
private theorem fs_not_established : FactStatus.not .established = .negated := rfl

@[legal_auxiliary "三值逻辑强 Kleene 合取左否定元的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_left_negated (a : FactStatus) :
    FactStatus.and .negated a = .negated := rfl

@[legal_auxiliary "三值逻辑强 Kleene 合取右否定元的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_right_negated (a : FactStatus) :
    FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑强 Kleene 析取与成立的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_or_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 全称合取含否定元素时的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_all_eq_negated_of_mem : ∀ {xs : List FactStatus} {x : FactStatus},
    x ∈ xs → x = .negated → FactStatus.all xs = .negated
  | [], _, hx, _ => by cases hx
  | a :: as, x, hx, h => by
    rcases List.mem_cons.1 hx with rfl | hmem
    · rw [h]
      rfl
    · have ih := fs_all_eq_negated_of_mem (x := x) hmem h
      show FactStatus.and a (FactStatus.all as) = .negated
      rw [ih]
      cases a <;> rfl

/-! ## 第 36 条 承包方自主流转土地经营权与备案 -/

/-- 第三十六条：承包方自主决定、依法并以出租（转包）、入股或者其他方式向他人流转土地经营权。
三项同时成立时落入本条允许的流转。备案为独立义务，见 `art36FilingMet`。 -/
@[legal_model] def art36TransferPermitted
    (contractorDecides lawful permittedMode : FactStatus) : FactStatus :=
  contractorDecides.and (lawful.and permittedMode)

@[legal_model] def art36Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art36Text, methods := [.literal]
     conclusion := "承包方可以自主决定依法采取出租（转包）、入股或者其他方式向他人流转土地经营权，并向发包方备案；承包方自主决定、依法、流转方式属于法定方式三项同时成立时，流转权限成立。"
     scopeNote := "只判流转权限的三项要件；流转方式以'出租（转包）、入股或者其他方式'的概括列举为限（其他方式为开放式列举，由外部核定），'自主决定'不要求发包方同意；备案义务独立判断，未备案不回溯否定流转权限。受让方资格与合同形式另由第三十八条、第四十条判断。"
     externalFacts := ["承包方是否自主决定流转", "流转是否依法进行", "流转方式是否属于出租（转包）、入股或者其他方式"] },
   art36TransferPermitted⟩

/-- 第三十六条备案义务：承包方流转土地经营权，应当向发包方备案；已流转且已备案时为
备案义务已履行，已流转但未备案时为未履行。 -/
@[legal_model] def art36FilingMet (transferOccurred filed : FactStatus) : FactStatus :=
  transferOccurred.and filed

@[legal_model] def art36FilingBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art36Text, methods := [.literal]
     conclusion := "承包方向他人流转土地经营权的，应当向发包方备案；已发生流转且已向发包方备案的，备案义务已履行。"
     scopeNote := "只判备案义务是否已履行；备案并非流转的生效要件，未备案的后果由其他规范调整。发包方是否为法定的备案接收主体依第十三条确定。"
     externalFacts := ["是否已发生土地经营权流转", "是否已向发包方备案"] },
   art36FilingMet⟩

theorem art36TransferPermitted_iff (contractorDecides lawful permittedMode : FactStatus) :
    art36TransferPermitted contractorDecides lawful permittedMode = .established ↔
      contractorDecides = .established ∧ lawful = .established ∧ permittedMode = .established := by
  simp [art36TransferPermitted, FactStatus.and_eq_established_iff]

/-- 承包方未自主决定（被强迫、被阻碍）的，不落入第三十六条允许的流转。 -/
theorem art36_transfer_without_autonomy (lawful permittedMode : FactStatus) :
    art36TransferPermitted .negated lawful permittedMode = .negated := rfl

/-- 流转方式不属于法定方式的，不落入第三十六条允许的流转。 -/
theorem art36_transfer_requires_permitted_mode (contractorDecides lawful : FactStatus) :
    art36TransferPermitted contractorDecides lawful .negated = .negated := by
  cases contractorDecides <;> cases lawful <;> rfl

theorem art36FilingMet_iff (transferOccurred filed : FactStatus) :
    art36FilingMet transferOccurred filed = .established ↔
      transferOccurred = .established ∧ filed = .established := by
  simp [art36FilingMet, FactStatus.and_eq_established_iff]

/-- 已发生流转而未备案的，备案义务未履行。 -/
theorem art36_filing_required : art36FilingMet .established .negated = .negated := by decide

/-- 备案义务与流转权限分列判断：未备案不回溯否定第三十六条的流转权限。 -/
theorem art36_filing_separate_from_permission :
    art36TransferPermitted .established .established .established = .established ∧
      art36FilingMet .established .negated = .negated := by decide

/-! ## 第 37 条 土地经营权人的权利内容 -/

/-- 第三十七条的三项法定权利内容：占有农村土地、自主开展农业生产经营、取得收益。 -/
@[legal_auxiliary "第三十七条三项法定权利内容（占有、自主经营、取得收益）的分类标签"]
inductive Art37Content where
  | possession
  | autonomousFarming
  | income
  deriving DecidableEq, Repr

/-- 第三十七条：权利成立仅以土地经营权人身份与在合同约定期限内为要件。占有农村土地、
自主开展农业生产经营并取得收益是权利的内容（权能），不是权利成立的前提；受灾零收益或者
占有受第三人阻挠不消灭权利本身。 -/
@[legal_model] def art37Rights (holder withinAgreedTerm : FactStatus) : FactStatus :=
  holder.and withinAgreedTerm

/-- 第三十七条各项权利内容是否受法律保护：权利成立时，占有、自主经营、取得收益三项权能
均受保护；各项权能实际能否实现（是否实际占有、是否取得收益）不影响权能本身的享有。 -/
@[legal_model] def art37ContentProtected
    (holder withinAgreedTerm : FactStatus) : Art37Content → FactStatus
  | .possession => art37Rights holder withinAgreedTerm
  | .autonomousFarming => art37Rights holder withinAgreedTerm
  | .income => art37Rights holder withinAgreedTerm

@[legal_model] def art37Binding :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art37Text, methods := [.literal]
     conclusion := "土地经营权人有权在合同约定的期限内占有农村土地，自主开展农业生产经营并取得收益；权利成立以土地经营权人身份与在合同约定期限内为要件，占有、自主经营、取得收益为权利内容，不是权利成立的前提。"
     scopeNote := "只判第三十七条权利本身的成立：主体为土地经营权人且在合同约定期限内。'合同约定的期限'由流转合同确定并由外部核定；占有、自主经营、取得收益是权利的三项内容，其实际实现状态（如受灾减产零收益、果树未挂果、占有被无权占有人阻挠）不否定权利或权能本身，仅关系权能实现与侵权救济，救济另由其他规范调整。土地经营权人对土地所有权的限制、登记对抗与融资担保另由其他条文判断。"
     externalFacts := ["是否为土地经营权人", "是否在合同约定的期限内"] },
   art37Rights⟩

theorem art37Rights_iff (holder withinAgreedTerm : FactStatus) :
    art37Rights holder withinAgreedTerm = .established ↔
      holder = .established ∧ withinAgreedTerm = .established := by
  simp [art37Rights, FactStatus.and_eq_established_iff]

/-- 合同约定期限届满的，土地经营权人不再享有第三十七条的权利。 -/
theorem art37_rights_require_term (holder : FactStatus) :
    art37Rights holder .negated = .negated := by
  cases holder <;> rfl

/-- 非土地经营权人的，不享有第三十七条的权利。 -/
theorem art37_rights_require_holder (withinAgreedTerm : FactStatus) :
    art37Rights .negated withinAgreedTerm = .negated := rfl

theorem art37ContentProtected_iff
    (holder withinAgreedTerm : FactStatus) (content : Art37Content) :
    art37ContentProtected holder withinAgreedTerm content = .established ↔
      holder = .established ∧ withinAgreedTerm = .established := by
  cases content <;> simp [art37ContentProtected, art37Rights, FactStatus.and_eq_established_iff]

/-- 在约定期限内的土地经营权人，即使因灾零收益（取得收益未实现），仍享有第三十七条的权利，
取得收益的权能本身也仍受保护。 -/
theorem art37_rights_persist_without_income :
    art37Rights .established .established = .established ∧
      art37ContentProtected .established .established .income = .established := by decide

/-- 在约定期限内的土地经营权人，即使占有被无权占有人阻挠，仍享有第三十七条的权利，
占有的权能本身也仍受保护。 -/
theorem art37_rights_persist_under_obstruction :
    art37Rights .established .established = .established ∧
      art37ContentProtected .established .established .possession = .established := by decide

/-- 全称定理：只要在合同约定期限内持有土地经营权，对任意实际占有、经营与收益实现状态，
权利本身与三项权能均成立；实现受阻不转而否定权利。 -/
theorem art37_rights_independent_of_enjoyment
    (holder withinAgreedTerm : FactStatus) (_enjoyed : Art37Content → FactStatus)
    (hHolder : holder = .established) (hTerm : withinAgreedTerm = .established) :
    art37Rights holder withinAgreedTerm = .established ∧
      ∀ content, art37ContentProtected holder withinAgreedTerm content = .established := by
  rw [hHolder, hTerm]
  exact ⟨rfl, fun content => by cases content <;> rfl⟩

/-! ## 第 38 条 土地经营权流转五项原则 -/

/-- 第三十八条第（一）项：依法、自愿、有偿，任何组织和个人不得强迫或者阻碍流转。 -/
@[legal_model] def art38p1
    (lawful voluntary compensated forced obstructed : FactStatus) : FactStatus :=
  lawful.and (voluntary.and (compensated.and (forced.not.and obstructed.not)))

@[legal_model] def art38p1Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "土地经营权流转应当遵循依法、自愿、有偿原则，任何组织和个人不得强迫或者阻碍土地经营权流转；依法、自愿、有偿、未受强迫、未受阻碍五项同时成立时符合本项。"
     scopeNote := "只判第（一）项的五项条件；'强迫''阻碍'的行为主体为任何组织和个人，是否构成强迫或阻碍由外部事实核定。违反本项的法律后果由其他条文与法律调整。"
     externalFacts := ["流转是否依法", "是否自愿", "是否有偿", "是否受到强迫", "是否受到阻碍"] },
   art38p1⟩

/-- 第三十八条第（二）项：不得改变土地所有权性质和农业用途，不得破坏农业综合生产能力和
农业生态环境。四个参数均为“是否发生相应改变或破坏”的违法事实；对四项违法事实取否定后
合取，四项均未发生的才合规。 -/
@[legal_model] def art38p2
    (ownershipNature agriUse capacity ecology : FactStatus) : FactStatus :=
  ownershipNature.not.and (agriUse.not.and (capacity.not.and ecology.not))

@[legal_model] def art38p2Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "土地经营权流转不得改变土地所有权的性质和土地的农业用途，不得破坏农业综合生产能力和农业生态环境；四项改变或破坏事实均未发生的，符合本项；任一项发生的，不符合本项。"
     scopeNote := "只判四项禁止性效果是否发生；四个输入事实均为正向的违法事实（是否改变土地所有权性质、是否改变土地农业用途、是否破坏农业综合生产能力、是否破坏农业生态环境），对其取否定后再合取：四项均被否定为合规，任一项成立即违规，无一项成立但存在待定时为待定。土地所有权性质、农业用途、农业综合生产能力与农业生态环境的认定由外部核定。本项与第十一条'未经依法批准不得用于非农建设'分属不同条文。"
     externalFacts := ["是否改变土地所有权性质", "是否改变土地农业用途", "是否破坏农业综合生产能力", "是否破坏农业生态环境"] },
   art38p2⟩

/-- 第三十八条第（三）项：流转期限不得超过承包期的剩余期限；按年数直比，恰好等于
剩余期限为不超过。 -/
@[legal_model] def art38TermWithin (term remaining : Nat) : Bool :=
  decide (term ≤ remaining)

@[legal_model] def art38p3Binding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "土地经营权流转期限不得超过承包期的剩余期限；流转期限年数不超过剩余期限年数时符合本项。"
     scopeNote := "只判期限数值是否超过剩余期限；期限起算日、届满日与剩余期限的精确计算由流转合同与承包合同核定，年数取整口径由外部事实确定。"
     externalFacts := ["流转期限的年数", "承包期剩余期限的年数"] },
   art38TermWithin⟩

/-- 第三十八条第（四）项：受让方须有农业经营能力或者资质。 -/
@[legal_model] def art38p4 (ability qualification : FactStatus) : FactStatus :=
  ability.or qualification

@[legal_model] def art38p4Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "土地经营权流转的受让方须有农业经营能力或者资质；具备经营能力或者具备资质之一即满足本项。"
     scopeNote := "'农业经营能力或者资质'的具体认定标准未由本条明确，属解释空白（interpretiveGap），本判断以外部核定的事实输入，不自行制定认定标准；能力与资质为或的关系。"
     externalFacts := ["受让方是否具有农业经营能力", "受让方是否具有农业经营资质"] },
   art38p4⟩

/-- 第三十八条第（五）项：同等条件下本集体经济组织成员享有优先权。 -/
@[legal_model] def art38p5 (sameConditions member : FactStatus) : FactStatus :=
  sameConditions.and member

@[legal_model] def art38p5Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art38Text, methods := [.literal]
     conclusion := "土地经营权流转在同等条件下，本集体经济组织成员享有优先权；同等条件与本集体经济组织成员身份同时成立时优先权成立。"
     scopeNote := "只判优先权成立的两项条件；'同等条件'的比较项目、优先权的行使程序与行使期限未由本条明确，属解释空白（interpretiveGap）。本条优先权限于家庭承包的土地经营权流转，与第五十一条其他方式承包的优先承包分列。"
     externalFacts := ["是否为同等条件", "是否为该集体经济组织成员"] },
   art38p5⟩

theorem art38p1_iff (lawful voluntary compensated forced obstructed : FactStatus) :
    art38p1 lawful voluntary compensated forced obstructed = .established ↔
      lawful = .established ∧ voluntary = .established ∧ compensated = .established ∧
        forced = .negated ∧ obstructed = .negated := by
  simp [art38p1, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 流转受到强迫的，不符合第三十八条第（一）项。 -/
theorem art38p1_forced_prohibited (lawful voluntary compensated obstructed : FactStatus) :
    art38p1 lawful voluntary compensated .established obstructed = .negated := by
  simp [art38p1, fs_not_established, fs_and_left_negated, fs_and_right_negated]

theorem art38p2_iff (ownershipNature agriUse capacity ecology : FactStatus) :
    art38p2 ownershipNature agriUse capacity ecology = .established ↔
      ownershipNature = .negated ∧ agriUse = .negated ∧
        capacity = .negated ∧ ecology = .negated := by
  simp [art38p2, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 四项改变或破坏事实均未发生的，符合第三十八条第（二）项（合规流转的正面边界）。 -/
theorem art38p2_all_compliant :
    art38p2 .negated .negated .negated .negated = .established := by decide

/-- 四项改变或破坏事实全部发生的，不符合第三十八条第（二）项（四项全违规的反面边界）。 -/
theorem art38p2_all_violations :
    art38p2 .established .established .established .established = .negated := by decide

/-- 全称定理：四项违法事实中任一项成立的，第三十八条第（二）项即不成立。 -/
theorem art38p2_negated_of_any_violation
    (ownershipNature agriUse capacity ecology : FactStatus)
    (h : ownershipNature = .established ∨ agriUse = .established ∨
      capacity = .established ∨ ecology = .established) :
    art38p2 ownershipNature agriUse capacity ecology = .negated := by
  rcases h with h | h | h | h <;> rw [h] <;>
    simp [art38p2, fs_not_established, fs_and_left_negated, fs_and_right_negated]

/-- 全称定理：无一项违法事实成立、但至少有一项待定的，是否合规同样待定。 -/
theorem art38p2_undetermined_iff
    (ownershipNature agriUse capacity ecology : FactStatus) :
    art38p2 ownershipNature agriUse capacity ecology = .undetermined ↔
      ownershipNature ≠ .established ∧ agriUse ≠ .established ∧
        capacity ≠ .established ∧ ecology ≠ .established ∧
        (ownershipNature = .undetermined ∨ agriUse = .undetermined ∨
          capacity = .undetermined ∨ ecology = .undetermined) := by
  cases ownershipNature <;> cases agriUse <;> cases capacity <;> cases ecology <;> decide

/-- 无一项违法事实成立、仅一项待定且其余均被否定的，是否合规待定（边界例）。 -/
theorem art38p2_pending_boundary :
    art38p2 .negated .undetermined .negated .negated = .undetermined := by decide

/-- 改变农业用途的（第二项违法事实成立），不符合第三十八条第（二）项。 -/
theorem art38p2_agri_use_change_not_allowed (ownershipNature capacity ecology : FactStatus) :
    art38p2 ownershipNature .established capacity ecology = .negated := by
  cases ownershipNature <;> cases capacity <;> cases ecology <;> decide

theorem art38TermWithin_iff (term remaining : Nat) :
    art38TermWithin term remaining = true ↔ term ≤ remaining := by
  simp [art38TermWithin]

/-- 流转期限恰好等于承包期剩余期限的，符合第（三）项。 -/
theorem art38_term_at_boundary : art38TermWithin 5 5 = true := by decide

/-- 流转期限超过承包期剩余期限的，不符合第（三）项。 -/
theorem art38_term_exceeds : art38TermWithin 6 5 = false := by decide

theorem art38p4_iff (ability qualification : FactStatus) :
    art38p4 ability qualification = .established ↔
      ability = .established ∨ qualification = .established := by
  simp [art38p4, fs_or_established_iff]

/-- 仅有农业经营能力而无资质的，仍满足第（四）项。 -/
theorem art38p4_ability_only : art38p4 .established .negated = .established := by decide

theorem art38p5_iff (sameConditions member : FactStatus) :
    art38p5 sameConditions member = .established ↔
      sameConditions = .established ∧ member = .established := by
  simp [art38p5, FactStatus.and_eq_established_iff]

/-- 非同等条件下的本集体经济组织成员，不享有第（五）项的优先权。 -/
theorem art38p5_member_without_equal_conditions (member : FactStatus) :
    art38p5 .negated member = .negated := rfl

/-! ## 第 39 条 流转价款、收益归属与截留扣缴的禁止 -/

/-- 第三十九条第一款：流转价款由当事人双方协商确定。 -/
@[legal_model] def art39PriceAgreed (consulted agreed : FactStatus) : FactStatus :=
  consulted.and agreed

@[legal_model] def art39PriceBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art39Text, methods := [.literal]
     conclusion := "土地经营权流转的价款应当由当事人双方协商确定；双方协商且达成一致的，价款确定方式符合本条。"
     scopeNote := "只判价款是否经双方协商确定；协商不成的处理方式与价款的具体数额未由本条明确，属解释空白（interpretiveGap），由其他规范与外部事实确定。"
     externalFacts := ["双方是否协商", "双方是否就价款达成一致"] },
   art39PriceAgreed⟩

/-- 第三十九条第二句：流转收益归承包方所有，任何组织和个人不得擅自截留、扣缴。 -/
@[legal_model] def art39Proceeds
    (proceedsToContractor intercepted : FactStatus) : FactStatus :=
  proceedsToContractor.and intercepted.not

@[legal_model] def art39ProceedsBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art39Text, methods := [.literal]
     conclusion := "土地经营权流转的收益归承包方所有，任何组织和个人不得擅自截留、扣缴；收益归承包方且未被擅自截留、扣缴的，符合本条。"
     scopeNote := "只判收益归属与是否被擅自截留、扣缴；'擅自'的认定与返还、赔偿责任由其他规范调整。"
     externalFacts := ["流转收益是否归承包方所有", "是否被擅自截留、扣缴"] },
   art39Proceeds⟩

theorem art39PriceAgreed_iff (consulted agreed : FactStatus) :
    art39PriceAgreed consulted agreed = .established ↔
      consulted = .established ∧ agreed = .established := by
  simp [art39PriceAgreed, FactStatus.and_eq_established_iff]

theorem art39Proceeds_iff (proceedsToContractor intercepted : FactStatus) :
    art39Proceeds proceedsToContractor intercepted = .established ↔
      proceedsToContractor = .established ∧ intercepted = .negated := by
  simp [art39Proceeds, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 收益被擅自截留、扣缴的，不符合第三十九条。 -/
theorem art39_interception_prohibited (proceedsToContractor : FactStatus) :
    art39Proceeds proceedsToContractor .established = .negated := by
  cases proceedsToContractor <;> rfl

/-! ## 第 40 条 书面流转合同、八项条款与代耕例外 -/

/-- 第四十条第一款流转合同的形式：书面或者口头。 -/
@[legal_auxiliary "第四十条第一款流转合同形式的分类标签"]
inductive TransferForm where
  | written
  | oral
  deriving DecidableEq, Repr

/-- 书面形式满足第四十条第一款；口头形式不满足。 -/
@[legal_model] def writtenTransferFormOk : TransferForm → Bool
  | .written => true
  | .oral => false

@[legal_model] def art40p1Binding : LegalModel (TransferForm → Bool) :=
  ⟨{ source := art40p1Text, methods := [.literal]
     conclusion := "土地经营权流转，当事人双方应当签订书面流转合同；采用书面形式的满足，口头形式的不满足（但第三款代耕不超过一年的另有例外）。"
     scopeNote := "只判合同形式；未采用书面形式的其他法律后果不在本判断内，第三款代耕不超过一年的例外由 `art40WritingRequired` 单独判断。"
     externalFacts := ["流转合同是否采用书面形式"] },
   writtenTransferFormOk⟩

/-- 第四十条第二款"一般包括"的八项流转合同条款。 -/
@[legal_auxiliary "第四十条第二款八项流转合同条款的分类标签，仅作文本分类"]
inductive TransferClause where
  | parties
  | landDescription
  | termAndDates
  | landUse
  | rightsAndObligations
  | priceAndPayment
  | expropriationCompensation
  | breachLiability
  deriving DecidableEq, Repr

/-- 第四十条第二款的八项条款清单，顺序与原文一致。 -/
@[legal_model] def transferClauses : List TransferClause :=
  [.parties, .landDescription, .termAndDates, .landUse, .rightsAndObligations,
   .priceAndPayment, .expropriationCompensation, .breachLiability]

/-- 八项一般条款是否全部具备；缺项不成立，"一般包括"不另作效力判断。 -/
@[legal_model] def transferClausesSatisfied (present : TransferClause → FactStatus) : FactStatus :=
  FactStatus.all (transferClauses.map present)

@[legal_model] def art40p2Binding : LegalModel ((TransferClause → FactStatus) → FactStatus) :=
  ⟨{ source := art40p2Text, methods := [.literal]
     conclusion := "土地经营权流转合同一般包括双方当事人的姓名、住所；流转土地的名称、坐落、面积、质量等级；流转期限和起止日期；流转土地的用途；双方当事人的权利和义务；流转价款及支付方式；土地被依法征收、征用、占用时有关补偿费的归属；违约责任八项条款。"
     scopeNote := "'一般包括'表明八项为示范性内容，本判断只核对八项是否具备，不把缺项直接判为合同无效或有效；缺失后的补充与效力后果由其他规范调整。"
     externalFacts := ["合同是否载明八项条款中的每一项"] },
   transferClausesSatisfied⟩

/-- 第四十条第三款：承包方将土地交由他人代耕不超过一年的，可以不签订书面合同。
其余流转仍须书面合同。 -/
@[legal_model] def art40WritingRequired (proxyFarming : Bool) (years : Nat) : Bool :=
  !proxyFarming || decide (1 < years)

@[legal_model] def art40p3Binding : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := art40p3Text, methods := [.literal]
     conclusion := "承包方将土地交由他人代耕不超过一年的，可以不签订书面合同；代耕超过一年或者非代耕流转的，仍须签订书面合同。"
     scopeNote := "只判书面合同是否为例外豁免；'代耕'的认定与'不超过一年'的起止计算由外部事实核定。"
     externalFacts := ["流转是否属于代耕", "代耕期限的年数"] },
   art40WritingRequired⟩

theorem transferClauses_length : transferClauses.length = 8 := rfl

/-- 八项条款彼此互异，无重复。 -/
theorem transferClauses_nodup : transferClauses.Nodup := by decide

theorem transferClausesSatisfied_iff (present : TransferClause → FactStatus) :
    transferClausesSatisfied present = .established ↔
      ∀ c ∈ transferClauses, present c = .established := by
  rw [transferClausesSatisfied, FactStatus.all_eq_established_iff]
  simp only [List.mem_map]
  constructor
  · intro h c hc
    exact h (present c) ⟨c, hc, rfl⟩
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact h c hc

/-- 八项条款中有一项被否定的，八项齐备不成立。 -/
theorem transferClausesSatisfied_missing (present : TransferClause → FactStatus)
    (c : TransferClause) (hc : present c = .negated) (hmem : c ∈ transferClauses) :
    transferClausesSatisfied present = .negated := by
  rw [transferClausesSatisfied]
  exact fs_all_eq_negated_of_mem (List.mem_map.2 ⟨c, hmem, rfl⟩) hc

theorem writtenTransferFormOk_iff (f : TransferForm) :
    writtenTransferFormOk f = true ↔ f = .written := by
  cases f <;> decide

/-- 书面形式的流转合同满足第四十条第一款。 -/
theorem written_form_ok : writtenTransferFormOk .written = true := by decide

/-- 口头形式不满足第四十条第一款的书面要求。 -/
theorem oral_form_not_written : writtenTransferFormOk .oral = false := by decide

theorem art40WritingRequired_iff (proxyFarming : Bool) (years : Nat) :
    art40WritingRequired proxyFarming years = true ↔
      proxyFarming = false ∨ 1 < years := by
  cases proxyFarming <;> simp [art40WritingRequired]

/-- 代耕一年的，可以不签订书面合同。 -/
theorem art40_proxy_one_year_exempt : art40WritingRequired true 1 = false := by decide

/-- 代耕两年的，仍须签订书面合同。 -/
theorem art40_proxy_two_years_required : art40WritingRequired true 2 = true := by decide

/-- 非代耕的土地经营权流转，无论期限长短均须签订书面合同。 -/
theorem art40_non_proxy_always_required (years : Nat) :
    art40WritingRequired false years = true := by
  simp [art40WritingRequired]

/-! ## 第 41 条 流转期限五年以上的登记与对抗规则 -/

/-- 第四十一条：土地经营权流转期限为五年以上的，当事人可以向登记机构申请土地经营权
登记；未登记不得对抗善意第三人。 -/
@[legal_model] def art41RegistrationAvailable (years : Nat) : Bool :=
  decide (5 ≤ years)

@[legal_model] def art41Binding : LegalModel (Nat → Bool) :=
  ⟨{ source := art41Text, methods := [.literal]
     conclusion := "土地经营权流转期限为五年以上的，当事人可以向登记机构申请土地经营权登记；期限年数达到五年即满足申请条件。"
     scopeNote := "只判流转期限是否达到五年这一申请登记的门槛；登记机构、登记程序与五年以上的起止计算由其他规范与外部事实确定。'可以申请'为授权性规定，登记不是流转的生效要件。"
     externalFacts := ["土地经营权流转期限的年数"] },
   art41RegistrationAvailable⟩

/-- 第四十一条未登记不得对抗善意第三人：已登记的可以对抗；未登记且第三人为善意的，
不得对抗；未登记但第三人非善意的，不受本条限制。 -/
@[legal_model] def art41Opposable
    (registered goodFaithThirdParty : FactStatus) : FactStatus :=
  registered.or goodFaithThirdParty.not

@[legal_model] def art41OpposableBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art41Text, methods := [.literal, .systematic]
     conclusion := "土地经营权流转期限五年以上并办理登记的，可以对抗善意第三人；未登记且第三人为善意的，不得对抗该第三人；未登记但第三人非善意的，不受本条对抗限制。"
     scopeNote := "只判登记事实与第三人善意状态对对抗力的影响；第三人是否存在、是否善意由外部核定。本条与第三十五条互换、转让的登记对抗结构相同但适用对象不同（土地经营权流转期限五年以上）。"
     externalFacts := ["土地经营权是否已办理登记", "第三人是否为善意第三人"] },
   art41Opposable⟩

theorem art41RegistrationAvailable_iff (years : Nat) :
    art41RegistrationAvailable years = true ↔ 5 ≤ years := by
  simp [art41RegistrationAvailable]

/-- 流转期限四年的，未达到五年门槛，不满足登记申请条件。 -/
theorem art41_four_years_no_registration_application :
    art41RegistrationAvailable 4 = false := by decide

/-- 流转期限恰好五年的，满足登记申请条件。 -/
theorem art41_five_years_eligible : art41RegistrationAvailable 5 = true := by decide

theorem art41Opposable_iff (registered goodFaithThirdParty : FactStatus) :
    art41Opposable registered goodFaithThirdParty = .established ↔
      registered = .established ∨ goodFaithThirdParty = .negated := by
  simp [art41Opposable, fs_or_established_iff, fs_not_established_iff]

/-- 未登记且第三人为善意的，不得对抗该善意第三人。 -/
theorem art41_unregistered_good_faith_not_opposable :
    art41Opposable .negated .established = .negated := by decide

/-! ## 第 43 条 受让方投资改良与合理补偿 -/

/-- 第四十三条：经承包方同意，受让方可以依法投资改良土壤，建设农业生产附属、配套设施。 -/
@[legal_model] def art43InvestmentPermitted (consent lawful : FactStatus) : FactStatus :=
  consent.and lawful

@[legal_model] def art43Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art43Text, methods := [.literal]
     conclusion := "经承包方同意，受让方可以依法投资改良土壤，建设农业生产附属、配套设施。承包方同意且依法进行的，投资改良为条文允许。"
     scopeNote := "只判投资改良的两项条件（经承包方同意、依法进行）；具体投资工程是否属于农业生产附属配套设施、是否符合规划与用地管制由外部核定。"
     externalFacts := ["是否经承包方同意", "投资是否依法进行"] },
   art43InvestmentPermitted⟩

/-- 第四十三条：按照合同约定对其投资部分获得合理补偿。 -/
@[legal_model] def art43Compensation
    (consent invested perContract : FactStatus) : FactStatus :=
  consent.and (invested.and perContract)

@[legal_model] def art43CompensationBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art43Text, methods := [.literal]
     conclusion := "经承包方同意投资改良土壤、建设农业生产附属、配套设施，并按照合同约定对其投资部分获得合理补偿；同意、已投资、按合同约定三项同时成立时补偿请求权成立。"
     scopeNote := "'合理补偿'的计算标准与方式未由本条明确，属解释空白（interpretiveGap），由合同约定与外部评估确定；本判断只判补偿请求权要件是否成立，不计算补偿数额。"
     externalFacts := ["是否经承包方同意", "是否已投资改良或建设附属设施", "是否按照合同约定"] },
   art43Compensation⟩

theorem art43InvestmentPermitted_iff (consent lawful : FactStatus) :
    art43InvestmentPermitted consent lawful = .established ↔
      consent = .established ∧ lawful = .established := by
  simp [art43InvestmentPermitted, FactStatus.and_eq_established_iff]

theorem art43Compensation_iff (consent invested perContract : FactStatus) :
    art43Compensation consent invested perContract = .established ↔
      consent = .established ∧ invested = .established ∧ perContract = .established := by
  simp [art43Compensation, FactStatus.and_eq_established_iff]

/-- 未经承包方同意的，投资补偿请求权不成立。 -/
theorem art43_investment_compensable (invested perContract : FactStatus) :
    art43Compensation .established invested perContract = .established ↔
      invested = .established ∧ perContract = .established := by
  simp [art43Compensation, FactStatus.and_eq_established_iff]

/-- 虽有投资但未按照合同约定的，补偿请求权不成立。 -/
theorem art43_no_contract_no_compensation (consent invested : FactStatus) :
    art43Compensation consent invested .negated = .negated := by
  cases consent <;> cases invested <;> rfl

/-! ## 第 44 条 流转土地经营权不改变承包关系 -/

/-- 第四十四条：承包方流转土地经营权的，其与发包方的承包关系不变。 -/
@[legal_model] def art44RelationUnchanged
    (transferOccurred relationPreserved : FactStatus) : FactStatus :=
  transferOccurred.and relationPreserved

@[legal_model] def art44Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44Text, methods := [.literal, .systematic]
     conclusion := "承包方流转土地经营权的，其与发包方的承包关系不变；流转发生且承包关系保持不变的，符合本条。"
     scopeNote := "只判流转是否发生与承包关系是否保持不变；承包关系本身的设立、变更与终止依承包合同与第二章其他条文确定，本判断不因流转而推定承包关系终止。"
     externalFacts := ["承包方是否流转土地经营权", "承包方与发包方的承包关系是否保持不变"] },
   art44RelationUnchanged⟩

theorem art44RelationUnchanged_iff (transferOccurred relationPreserved : FactStatus) :
    art44RelationUnchanged transferOccurred relationPreserved = .established ↔
      transferOccurred = .established ∧ relationPreserved = .established := by
  simp [art44RelationUnchanged, FactStatus.and_eq_established_iff]

/-! ## 第 45 条 社会资本流转的审查制度与管理费用 -/

/-- 第四十五条第一款：县级以上地方人民政府应当建立工商企业等社会资本流转取得土地
经营权的资格审查、项目审核和风险防范制度。 -/
@[legal_model] def art45SystemEstablished
    (qualificationReview projectReview riskPrevention : FactStatus) : FactStatus :=
  qualificationReview.and (projectReview.and riskPrevention)

@[legal_model] def art45Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art45p1Text, methods := [.literal]
     conclusion := "县级以上地方人民政府应当建立工商企业等社会资本通过流转取得土地经营权的资格审查、项目审核和风险防范制度；三项制度同时建立的，制度义务已履行。"
     scopeNote := "只判三项制度是否建立；建立主体为县级以上地方人民政府，具体办法由国务院农业农村、林业和草原主管部门规定（第三款，delegation），本判断不涉及具体办法内容。未建立制度的行政责任由其他规范调整。"
     externalFacts := ["资格审查制度是否建立", "项目审核制度是否建立", "风险防范制度是否建立"] },
   art45SystemEstablished⟩

/-- 第四十五条第二款：工商企业等社会资本通过流转取得土地经营权的，本集体经济组织
可以收取适量管理费用。 -/
@[legal_model] def art45ManagementFee
    (socialCapitalAcquired feeAssessed : FactStatus) : FactStatus :=
  socialCapitalAcquired.and feeAssessed

@[legal_model] def art45FeeBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art45p2Text, methods := [.literal]
     conclusion := "工商企业等社会资本通过流转取得土地经营权的，本集体经济组织可以收取适量管理费用；社会资本已通过流转取得土地经营权且费用经核定为适量的，收费权限成立。"
     scopeNote := "'适量管理费用'无量化标准，属解释空白（interpretiveGap），由外部核定；本判断只判收费权限的触发要件，不计算费用数额，也不判断收取主体是否为发包方以外的其他组织。"
     externalFacts := ["工商企业等社会资本是否通过流转取得土地经营权", "管理费用是否经核定为适量"] },
   art45ManagementFee⟩

theorem art45SystemEstablished_iff
    (qualificationReview projectReview riskPrevention : FactStatus) :
    art45SystemEstablished qualificationReview projectReview riskPrevention = .established ↔
      qualificationReview = .established ∧ projectReview = .established ∧
        riskPrevention = .established := by
  simp [art45SystemEstablished, FactStatus.and_eq_established_iff]

/-- 项目审核制度未建立的，第四十五条第一款的制度义务未完成。 -/
theorem art45_review_incomplete (qualificationReview riskPrevention : FactStatus) :
    art45SystemEstablished qualificationReview .negated riskPrevention = .negated := by
  cases qualificationReview <;> cases riskPrevention <;> rfl

theorem art45ManagementFee_iff (socialCapitalAcquired feeAssessed : FactStatus) :
    art45ManagementFee socialCapitalAcquired feeAssessed = .established ↔
      socialCapitalAcquired = .established ∧ feeAssessed = .established := by
  simp [art45ManagementFee, FactStatus.and_eq_established_iff]

/-- 社会资本未通过流转取得土地经营权的，本集体经济组织不得依本款收取管理费用。 -/
theorem art45_fee_without_acquisition_not_permitted (feeAssessed : FactStatus) :
    art45ManagementFee .negated feeAssessed = .negated := rfl

/-! ## 第 47 条 土地经营权融资担保 -/

/-- 第四十七条第一款前段：承包方以承包地的土地经营权向金融机构融资担保，并向发包方备案。
承包方、承包地的土地经营权、向金融机构融资担保、已向发包方备案四项同时成立时，落入本条
允许的融资担保路径。 -/
@[legal_model] def art47ContractorFinancing
    (contractor contractorLand toFinancialInstitution filed : FactStatus) : FactStatus :=
  contractor.and (contractorLand.and (toFinancialInstitution.and filed))

@[legal_model] def art47ContractorBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art47p1Text, methods := [.literal]
     conclusion := "承包方可以用承包地的土地经营权向金融机构融资担保，并向发包方备案；承包方、承包地的土地经营权、向金融机构融资担保、已向发包方备案四项同时成立时，承包方融资担保路径成立。"
     scopeNote := "只判承包方向金融机构融资担保的法定路径：相对方须为金融机构，向非金融机构（如民间出借人）融资担保不落入本条允许路径；承包方以该路径融资担保无须承包方以外的书面同意（其为土地经营权人），但须向发包方备案。备案与其余要件在本判断中合取核对，不作分列；未备案的后果由其他规范调整。金融机构的审查义务由金融规范与第四十五条第一款审查制度调整。"
     externalFacts := ["是否为承包方", "标的是否为承包地的土地经营权", "是否向金融机构融资担保", "是否已向发包方备案"] },
   art47ContractorFinancing⟩

/-- 第四十七条第一款后段：受让方以通过流转取得的土地经营权向金融机构融资担保的，须经承包方
书面同意并向发包方备案。通过流转取得、承包方书面同意、向金融机构融资担保、已向发包方备案
四项同时成立时，落入本条允许的融资担保路径。 -/
@[legal_model] def art47TransfereeFinancing
    (acquiredByTransfer writtenConsent toFinancialInstitution filed : FactStatus) : FactStatus :=
  acquiredByTransfer.and (writtenConsent.and (toFinancialInstitution.and filed))

@[legal_model] def art47TransfereeBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art47p1Text, methods := [.literal]
     conclusion := "受让方通过流转取得的土地经营权，经承包方书面同意并向发包方备案，可以向金融机构融资担保；通过流转取得、承包方书面同意、向金融机构融资担保、已向发包方备案四项同时成立时，受让方融资担保路径成立。"
     scopeNote := "只判受让方向金融机构融资担保的法定路径：相对方须为金融机构，向非金融机构融资担保不落入本条允许路径；'书面同意'区别于第三十六条承包方的自主决定，受让方为土地经营权人，其向金融机构融资担保须经承包方书面同意并向发包方备案。四项要件在本判断中合取核对，不作分列；未取得书面同意或未备案的后果由其他规范调整。"
     externalFacts := ["是否通过流转取得土地经营权", "是否取得承包方书面同意", "是否向金融机构融资担保", "是否已向发包方备案"] },
   art47TransfereeFinancing⟩

/-- 第四十七条第二款：担保物权自融资担保合同生效时设立；当事人可以申请登记；
未经登记不得对抗善意第三人。 -/
@[legal_model] def art47SecurityEstablished (contractEffective : FactStatus) : FactStatus :=
  contractEffective

@[legal_model] def art47SecurityBinding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art47p2Text, methods := [.literal]
     conclusion := "担保物权自融资担保合同生效时设立；融资担保合同生效的，担保物权设立。"
     scopeNote := "采合同生效设立主义，登记不是担保物权的设立要件；可以申请登记，未登记不得对抗善意第三人（另见 `art47Opposable`）。登记程序由其他规范调整。"
     externalFacts := ["融资担保合同是否生效"] },
   art47SecurityEstablished⟩

@[legal_model] def art47Opposable
    (registered goodFaithThirdParty : FactStatus) : FactStatus :=
  registered.or goodFaithThirdParty.not

@[legal_model] def art47OpposableBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art47p2Text, methods := [.literal, .systematic]
     conclusion := "土地经营权融资担保的担保物权，当事人可以申请登记；已登记的可以对抗善意第三人，未登记且第三人为善意的，不得对抗该第三人，未登记但第三人非善意的，不受本条限制。"
     scopeNote := "只判登记事实与第三人善意状态对担保物权对抗力的影响；登记的担保物权是否已设立依合同生效判断，与第二款前段的设立规则分列。"
     externalFacts := ["担保物权是否已办理登记", "第三人是否为善意第三人"] },
   art47Opposable⟩

/-- 第四十七条第三款：实现担保物权时，担保物权人有权就土地经营权优先受偿。 -/
@[legal_model] def art47PriorityPayment
    (securityRealized securityEstablished : FactStatus) : FactStatus :=
  securityRealized.and securityEstablished

@[legal_model] def art47PriorityBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art47p3Text, methods := [.literal]
     conclusion := "实现担保物权时，担保物权人有权就土地经营权优先受偿；担保物权实现且担保物权已设立的，优先受偿权成立。"
     scopeNote := "只判优先受偿的要件；优先受偿的范围、顺序与实现程序由担保规范与执行规范调整。"
     externalFacts := ["是否实现担保物权", "担保物权是否已设立"] },
   art47PriorityPayment⟩

theorem art47ContractorFinancing_iff
    (contractor contractorLand toFinancialInstitution filed : FactStatus) :
    art47ContractorFinancing contractor contractorLand toFinancialInstitution filed = .established ↔
      contractor = .established ∧ contractorLand = .established ∧
        toFinancialInstitution = .established ∧ filed = .established := by
  simp [art47ContractorFinancing, FactStatus.and_eq_established_iff]

/-- 承包方融资担保须向发包方备案：未备案的不落入本款允许路径。 -/
theorem art47_contractor_financing_requires_filing
    (contractor contractorLand toFinancialInstitution : FactStatus) :
    art47ContractorFinancing contractor contractorLand toFinancialInstitution .negated = .negated := by
  cases contractor <;> cases contractorLand <;> cases toFinancialInstitution <;> rfl

/-- 承包方向非金融机构融资担保的，不落入第四十七条第一款的允许路径。 -/
theorem art47_contractor_financing_requires_financial_institution
    (contractor contractorLand filed : FactStatus) :
    art47ContractorFinancing contractor contractorLand .negated filed = .negated := by
  cases contractor <;> cases contractorLand <;> cases filed <;> rfl

/-- 承包方以承包地的土地经营权向金融机构融资担保并已备案的，融资担保路径成立。 -/
theorem art47_contractor_financing_lawful :
    art47ContractorFinancing .established .established .established .established = .established := by
  decide

theorem art47TransfereeFinancing_iff
    (acquiredByTransfer writtenConsent toFinancialInstitution filed : FactStatus) :
    art47TransfereeFinancing acquiredByTransfer writtenConsent toFinancialInstitution filed =
        .established ↔
      acquiredByTransfer = .established ∧ writtenConsent = .established ∧
        toFinancialInstitution = .established ∧ filed = .established := by
  simp [art47TransfereeFinancing, FactStatus.and_eq_established_iff]

/-- 受让方融资担保未经承包方书面同意的，不落入本款允许路径。 -/
theorem art47_transferee_financing_requires_written_consent
    (acquiredByTransfer toFinancialInstitution filed : FactStatus) :
    art47TransfereeFinancing acquiredByTransfer .negated toFinancialInstitution filed = .negated := by
  cases acquiredByTransfer <;> cases toFinancialInstitution <;> cases filed <;> rfl

/-- 受让方向非金融机构融资担保的，不落入第四十七条第一款的允许路径。 -/
theorem art47_transferee_financing_requires_financial_institution
    (acquiredByTransfer writtenConsent filed : FactStatus) :
    art47TransfereeFinancing acquiredByTransfer writtenConsent .negated filed = .negated := by
  cases acquiredByTransfer <;> cases writtenConsent <;> cases filed <;> rfl

/-- 受让方须向发包方备案：未备案的不落入本款允许路径。 -/
theorem art47_transferee_financing_requires_filing
    (acquiredByTransfer writtenConsent toFinancialInstitution : FactStatus) :
    art47TransfereeFinancing acquiredByTransfer writtenConsent toFinancialInstitution .negated =
      .negated := by
  cases acquiredByTransfer <;> cases writtenConsent <;> cases toFinancialInstitution <;> rfl

/-- 承包方与受让方的融资担保要件不同：承包方只需向金融机构担保并备案，受让方还须承包方
书面同意；两者向非金融机构担保均不落入本款允许路径。 -/
theorem art47_contractor_vs_transferee_consent :
    art47ContractorFinancing .established .established .established .established = .established ∧
      art47TransfereeFinancing .established .negated .established .established = .negated ∧
      art47ContractorFinancing .established .established .negated .established = .negated ∧
      art47TransfereeFinancing .established .established .negated .established = .negated := by
  decide

theorem art47SecurityEstablished_iff (contractEffective : FactStatus) :
    art47SecurityEstablished contractEffective = .established ↔
      contractEffective = .established := Iff.rfl

theorem art47Opposable_iff (registered goodFaithThirdParty : FactStatus) :
    art47Opposable registered goodFaithThirdParty = .established ↔
      registered = .established ∨ goodFaithThirdParty = .negated := by
  simp [art47Opposable, fs_or_established_iff, fs_not_established_iff]

/-- 已登记的担保物权可以对抗善意第三人。 -/
theorem art47_registered_opposable (goodFaithThirdParty : FactStatus) :
    art47Opposable .established goodFaithThirdParty = .established := by
  cases goodFaithThirdParty <;> decide

/-- 未登记且第三人为善意的，不得对抗该善意第三人。 -/
theorem art47_unregistered_good_faith_not_opposable :
    art47Opposable .negated .established = .negated := by decide

theorem art47PriorityPayment_iff (securityRealized securityEstablished : FactStatus) :
    art47PriorityPayment securityRealized securityEstablished = .established ↔
      securityRealized = .established ∧ securityEstablished = .established := by
  simp [art47PriorityPayment, FactStatus.and_eq_established_iff]

/-- 担保物权已设立并实现的，担保物权人可以就土地经营权优先受偿。 -/
theorem art47_priority_on_realization :
    art47PriorityPayment .established .established = .established := by decide

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (art36TransferPermitted, art36FilingMet, art37Rights, art37ContentProtected,
   art38p1, art38p2, art38TermWithin, art38p4, art38p5,
   art39PriceAgreed, art39Proceeds,
   writtenTransferFormOk, transferClauses, transferClausesSatisfied, art40WritingRequired,
   art41RegistrationAvailable, art41Opposable,
   art43InvestmentPermitted, art43Compensation, art44RelationUnchanged,
   art45SystemEstablished, art45ManagementFee,
   art47ContractorFinancing, art47TransfereeFinancing, art47SecurityEstablished,
   art47Opposable, art47PriorityPayment)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art36Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art37Text, .relatedProvision, "第三十七条规定土地经营权人有权在合同约定期限内占有农村土地、自主开展农业生产经营并取得收益，三项内容为权利内容。"⟩,
         ⟨art38Text, .relatedProvision, "第三十八条规定土地经营权流转应当遵循的五项原则。"⟩,
         ⟨art39Text, .relatedProvision, "第三十九条规定流转价款协商确定、收益归承包方所有及禁止截留扣缴。"⟩,
         ⟨art40p1Text, .relatedProvision, "第四十条第一款规定流转应当签订书面流转合同。"⟩,
         ⟨art40p2Text, .relatedProvision, "第四十条第二款规定流转合同一般包括的八项条款。"⟩,
         ⟨art40p3Text, .relatedProvision, "第四十条第三款规定代耕不超过一年可以不签订书面合同。"⟩,
         ⟨art41Text, .relatedProvision, "第四十一条规定五年以上流转可申请登记及未登记不得对抗善意第三人。"⟩,
         ⟨art43Text, .relatedProvision, "第四十三条规定经承包方同意，受让方可以依法投资改良土壤、建设农业生产附属、配套设施，并按照合同约定就其投资部分获得合理补偿。"⟩,
         ⟨art44Text, .relatedProvision, "第四十四条规定流转土地经营权不改变承包方与发包方的承包关系。"⟩,
         ⟨art45p1Text, .relatedProvision, "第四十五条第一款规定县级以上地方人民政府建立资格审查、项目审核和风险防范制度。"⟩,
         ⟨art45p2Text, .relatedProvision, "第四十五条第二款规定本集体经济组织可以收取适量管理费用。"⟩,
         ⟨art45p3Text, .relatedProvision, "第四十五条第三款规定具体办法由国务院农业农村、林业和草原主管部门规定。"⟩,
         ⟨art47p1Text, .relatedProvision, "第四十七条第一款规定承包方与受让方融资担保的条件与备案。"⟩,
         ⟨art47p2Text, .relatedProvision, "第四十七条第二款规定担保物权自合同生效时设立、登记与对抗规则。"⟩,
         ⟨art47p3Text, .relatedProvision, "第四十七条第三款规定实现担保物权时担保物权人就土地经营权优先受偿。"⟩,
         ⟨art47p4Text, .relatedProvision, "第四十七条第四款规定融资担保办法由国务院有关部门规定。"⟩]
      conclusion := "本模块核验农村土地承包法第二章第五节第 36 至 47 条中可判定规则（第 42、46 条已由 TransferRemedies 建模，不重复）：承包方可以自主决定依法以出租（转包）、入股或者其他方式流转土地经营权并向发包方备案；土地经营权人有权在合同约定期限内占有农村土地、自主开展农业生产经营并取得收益，权利成立以土地经营权人身份与约定期限为要件，占有、自主经营、取得收益为权利内容而非成立前提。流转应遵循依法、自愿、有偿，不得强迫或阻碍；不得改变土地所有权性质和农业用途、不得破坏农业综合生产能力和农业生态环境；流转期限不得超过承包期剩余期限；受让方须有农业经营能力或者资质；同等条件下本集体经济组织成员享有优先权。流转价款由双方协商确定，收益归承包方所有，禁止擅自截留、扣缴。流转应签订书面合同，一般包括八项条款；代耕不超过一年可以不签订书面合同。流转期限五年以上的可以申请登记，未登记不得对抗善意第三人。经承包方同意，受让方可以依法投资改良土壤，建设农业附属、配套设施，并按照合同约定就其投资部分获得合理补偿；流转土地经营权不改变承包方与发包方的承包关系；县级以上地方人民政府建立社会资本流转的资格审查、项目审核和风险防范制度，集体经济组织可以收取适量管理费用；承包方以承包地土地经营权向金融机构融资担保须向发包方备案，受让方以流转取得的土地经营权向金融机构融资担保须经承包方书面同意并向发包方备案，担保物权自融资担保合同生效时设立，可申请登记，未登记不得对抗善意第三人，实现担保物权时担保物权人就土地经营权优先受偿。"
      scopeNote := "覆盖第 36 至 47 条中 10 条（36、37、38、39、40、41、43、44、45、47），第 42、46 条已由 TransferRemedies 模块建模，不重复；主干既有 FirstTransfer 模块对第 36、38、40、41、44 条另有按日界点的建模，本模块按整数年口径独立核验，方向一致，不相互替代，补录覆盖台账时避免重复登记。第 45 条第三款、第 47 条第四款的授权国务院部门规定具体办法属授权立法与混合授权，本模块只建模主规则的可判定要件，具体办法不建模。规范空白（待补解释空白）：第 38 条第（四）项农业经营能力或者资质的认定标准、第（五）项同等条件的比较项目与优先权行使程序、第 39 条价款协商僵局、第 43 条合理补偿的计算标准、第 45 条适量管理费用的量化标准；均以外部事实或解释填补，不据此登记立法缺陷。第 37 条三项内容为权利内容，实际收益未实现或占有受阻不否定权利；第 38 条第（二）项四项输入为违法事实，取否定后合取；第 47 条第一款以向金融机构融资担保为要件，备案与其余要件合取核对。第 40 条第二款'一般包括'的八项属示范性条款，缺项不直接判为无效。全模块未登记立法技术瑕疵。"
      assumptions := ["事实状态采用三值逻辑：成立、否定、待定，待定绝不推定为成立或否定",
        "第 37 条以土地经营权人身份与在合同约定期限内为权利成立要件，占有、自主经营、取得收益为权利内容而非成立前提",
        "第 38 条第（二）项四个输入事实均为违法事实（改变或破坏），取否定后合取；四项均否定为合规，任一成立为违规",
        "第 38 条第（三）项期限比较按年数直比，流转期限不超过承包期剩余期限为合法，恰好相等亦为不超过",
        "第 40 条第三款代耕'不超过一年'按年数计，第 41 条'五年以上'含五年本数",
        "第 40 条第二款八项条款为示范性内容，只核对是否具备，不直接判断合同效力",
        "第 47 条担保物权采合同生效设立主义，登记不影响设立但影响对抗善意第三人",
        "'其他方式'、'农业经营能力或者资质'、'同等条件'、'合理补偿'、'适量管理费用'的实体标准由外部事实或下位法核定"]
      externalFacts := ["承包方是否自主决定、依法流转及流转方式", "流转是否已向发包方备案",
        "是否为土地经营权人、是否在合同约定期限内；占有、自主经营、取得收益为权利内容，实际实现状态不影响权利成立",
        "流转是否依法、自愿、有偿、有无强迫或阻碍；是否改变所有权性质、农业用途、破坏生产能力或生态环境（四项均为违法事实）",
        "流转期限与承包期剩余期限的年数；受让方的农业经营能力与资质；是否同等条件、是否本集体经济组织成员",
        "流转价款是否经双方协商一致；收益是否归承包方、是否被擅自截留或扣缴",
        "流转合同是否采用书面形式、是否载明八项条款、是否为代耕及代耕年数",
        "流转期限是否五年以上、是否办理登记、第三人是否善意",
        "是否经承包方同意、是否依法投资、是否按合同约定、补偿是否合理",
        "是否流转土地经营权、承包关系是否保持不变",
        "社会资本是否通过流转取得土地经营权、三项制度是否建立、管理费用是否适量",
        "承包方或受让方的融资担保条件、是否向金融机构融资担保、是否书面同意、是否备案、融资担保合同是否生效、是否登记、第三人是否善意、是否实现担保物权"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.ManagementRight
