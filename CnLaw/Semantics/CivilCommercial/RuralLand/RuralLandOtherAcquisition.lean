import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村土地的其他方式承包与过渡规则

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第三章与第五章。

## 覆盖条号

- 建模：第 49、50、51、52、53、54、66、67 条（8 条，各款均进入判断）。
- 第 48 条为其他方式承包的适用范围界定（declarative），只登记法源，不构造可判定谓词。

## 建模口径

- 第 49 条：以其他方式承包农村土地，应当签订承包合同，承包方取得土地经营权；当事人的
  权利和义务、承包期限等由双方协商确定；以招标、拍卖方式承包的，承包费通过公开竞标、
  竞价确定；以公开协商等方式承包的，承包费由双方议定。
- 第 50 条：荒山、荒沟、荒丘、荒滩等可以直接通过招标、拍卖、公开协商等方式实行承包经营，
  也可以将土地经营权折股分给本集体经济组织成员后，再实行承包经营或者股份合作经营；
  承包荒山、荒沟、荒丘、荒滩的，应当遵守有关法律、行政法规的规定，防止水土流失，
  保护生态环境。
- 第 51 条：以其他方式承包农村土地，在同等条件下，本集体经济组织成员有权优先承包。
- 第 52 条：发包给本集体经济组织以外的单位或者个人承包，应当事先经本集体经济组织成员的
  村民会议三分之二以上成员或者三分之二以上村民代表的同意，并报乡（镇）人民政府批准；
  对承包方的资信情况和经营能力进行审查后，再签订承包合同。
- 第 53 条：通过招标、拍卖、公开协商等方式承包农村土地，经依法登记取得权属证书的，
  可以依法采取出租、入股、抵押或者其他方式流转土地经营权。
- 第 54 条：依照本章规定通过招标、拍卖、公开协商等方式取得土地经营权的，该承包人死亡，
  其应得的承包收益依照继承法的规定继承；在承包期内，其继承人可以继续承包。
- 第 66 条：本法实施前已经按照国家有关农村土地承包的规定承包，包括承包期限长于本法
  规定的，本法实施后继续有效，不得重新承包土地；未向承包方颁发土地承包经营权证或者
  林权证等证书的，应当补发证书。
- 第 67 条：本法实施前已经预留机动地的，机动地面积不得超过本集体经济组织耕地总面积的
  百分之五；不足百分之五的，不得再增加机动地；本法实施前未留机动地的，本法实施后
  不得再留机动地。

## 规范空白（interpretiveGap，非立法缺陷）

- 第 49 条"双方协商确定"的期限与权利义务内容、协商不成时的处理未由本条明确。
- 第 50 条折股分配与股份合作经营的具体程序、成员份额与治理规则未由本条明确。
- 第 52 条"资信情况和经营能力"的审查标准与审查主体程序未由本条明确。
- 第 53 条"依法登记"的登记类型与办理程序、未登记或未取得权属证书时流转的效力
  未由本条明确。
- 第 54 条继承人"继续承包"的行权程序、是否须经发包方同意未由本条明确。
- 第 66 条补发证书的办理程序与时限、第 67 条机动地面积的计算基准与核定方式未由本条明确。

第 50 条鼓励股份合作经营、第 48 条援引"本章规定"属适用范围与政策性安排，不作立法缺陷
登记；全模块未登记 legislativeDefect，未发现条文自相矛盾意义上的缺陷。
零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.OtherAcquisition

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art48Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 48, "1"⟩
  quotation := "不宜采取家庭承包方式的荒山、荒沟、荒丘、荒滩等农村土地，通过招标、拍卖、公开协商等方式承包的，适用本章规定。"

@[legal_source] def art49Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 49, "1"⟩
  quotation := "以其他方式承包农村土地的，应当签订承包合同，承包方取得土地经营权。当事人的权利和义务、承包期限等，由双方协商确定。以招标、拍卖方式承包的，承包费通过公开竞标、竞价确定；以公开协商等方式承包的，承包费由双方议定。"

@[legal_source] def art50p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 50, "1"⟩
  quotation := "荒山、荒沟、荒丘、荒滩等可以直接通过招标、拍卖、公开协商等方式实行承包经营，也可以将土地经营权折股分给本集体经济组织成员后，再实行承包经营或者股份合作经营。"

@[legal_source] def art50p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 50, "2"⟩
  quotation := "承包荒山、荒沟、荒丘、荒滩的，应当遵守有关法律、行政法规的规定，防止水土流失，保护生态环境。"

@[legal_source] def art51Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 51, "1"⟩
  quotation := "以其他方式承包农村土地，在同等条件下，本集体经济组织成员有权优先承包。"

@[legal_source] def art52p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 52, "1"⟩
  quotation := "发包方将农村土地发包给本集体经济组织以外的单位或者个人承包，应当事先经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意，并报乡（镇）人民政府批准。"

@[legal_source] def art52p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 52, "2"⟩
  quotation := "由本集体经济组织以外的单位或者个人承包的，应当对承包方的资信情况和经营能力进行审查后，再签订承包合同。"

@[legal_source] def art53Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 53, "1"⟩
  quotation := "通过招标、拍卖、公开协商等方式承包农村土地，经依法登记取得权属证书的，可以依法采取出租、入股、抵押或者其他方式流转土地经营权。"

@[legal_source] def art54Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 54, "1"⟩
  quotation := "依照本章规定通过招标、拍卖、公开协商等方式取得土地经营权的，该承包人死亡，其应得的承包收益，依照继承法的规定继承；在承包期内，其继承人可以继续承包。"

@[legal_source] def art66Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 66, "1"⟩
  quotation := "本法实施前已经按照国家有关农村土地承包的规定承包，包括承包期限长于本法规定的，本法实施后继续有效，不得重新承包土地。未向承包方颁发土地承包经营权证或者林权证等证书的，应当补发证书。"

@[legal_source] def art67p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 67, "1"⟩
  quotation := "本法实施前已经预留机动地的，机动地面积不得超过本集体经济组织耕地总面积的百分之五。不足百分之五的，不得再增加机动地。"

@[legal_source] def art67p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 67, "2"⟩
  quotation := "本法实施前未留机动地的，本法实施后不得再留机动地。"

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑强 Kleene 合取与左侧否定的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_left_negated (a : FactStatus) : FactStatus.and .negated a = .negated := rfl

@[legal_auxiliary "三值逻辑强 Kleene 合取与右侧否定的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_right_negated (a : FactStatus) : FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑强 Kleene 析取与成立的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_or_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_not_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助常量化简，不对应独立规范判断"]
private theorem fs_not_established : FactStatus.not .established = .negated := rfl

/-! ## 第 49 条 其他方式承包合同、土地经营权与承包费确定 -/

/-- 第四十九条、第四十八条列举的其他方式承包方式。 -/
@[legal_auxiliary "第四十九条其他方式承包（招标、拍卖、公开协商等）的分类标签"]
inductive OtherContractMethod where
  | bid
  | auction
  | publicConsultation
  | other
  deriving DecidableEq, Repr

/-- 以招标、拍卖方式承包的，承包费通过公开竞标、竞价确定。 -/
@[legal_model] def art49FeeByCompetition : OtherContractMethod → Bool
  | .bid => true
  | .auction => true
  | .publicConsultation => false
  | .other => false

/-- 以公开协商等方式承包的，承包费由双方议定。 -/
@[legal_model] def art49FeeByAgreement : OtherContractMethod → Bool
  | .bid => false
  | .auction => false
  | .publicConsultation => true
  | .other => true

/-- 第四十九条：签订其他方式承包合同，承包方取得土地经营权。 -/
@[legal_model] def art49AcquiresRight (contractSigned : FactStatus) : FactStatus :=
  contractSigned

/-- 第四十九条：当事人的权利和义务、承包期限等由双方协商确定。 -/
@[legal_model] def art49TermsByAgreement (agreed : FactStatus) : FactStatus :=
  agreed

@[legal_model] def art49Binding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art49Text, methods := [.literal]
     conclusion := "以其他方式承包农村土地的，应当签订承包合同，承包方取得土地经营权；当事人的权利和义务、承包期限等由双方协商确定。以招标、拍卖方式承包的，承包费通过公开竞标、竞价确定；以公开协商等方式承包的，承包费由双方议定。"
     scopeNote := "只判签订合同与取得土地经营权、双方协商确定权利义务与期限，以及承包费确定方式的分类；合同双方是否具备主体资格依其他条文判断，承包费协商不成与期限协商僵局的处理不在本条明文（interpretiveGap）。"
     externalFacts := ["是否签订其他方式承包合同", "当事人是否协商确定权利义务与承包期限", "承包方式是招标、拍卖、公开协商还是其他方式"] },
   art49AcquiresRight⟩

theorem art49_fee_modes_partition (m : OtherContractMethod) :
    (art49FeeByCompetition m = true ∧ art49FeeByAgreement m = false) ∨
      (art49FeeByCompetition m = false ∧ art49FeeByAgreement m = true) := by
  cases m <;> decide

/-- 招标承包的承包费属于公开竞标、竞价确定。 -/
theorem art49_bid_fee_by_competition : art49FeeByCompetition .bid = true := rfl

/-- 公开协商承包的承包费属于双方议定。 -/
theorem art49_consultation_fee_by_agreement :
    art49FeeByAgreement .publicConsultation = true := rfl

theorem art49AcquiresRight_iff (contractSigned : FactStatus) :
    art49AcquiresRight contractSigned = .established ↔ contractSigned = .established := Iff.rfl

/-- 未签订其他方式承包合同的，不取得第四十九条的土地经营权。 -/
theorem art49_no_contract_no_acquisition :
    art49AcquiresRight .negated = .negated := rfl

theorem art49TermsByAgreement_iff (agreed : FactStatus) :
    art49TermsByAgreement agreed = .established ↔ agreed = .established := Iff.rfl

/-! ## 第 50 条 四荒承包经营、折股分配与生态保护 -/

/-- 第五十条允许的四荒承包经营形态。 -/
@[legal_auxiliary "第五十条四荒承包经营形态（直接承包、折股后再承包、折股后股份合作）的分类标签"]
inductive OtherAcquisitionForm where
  | direct
  | shareThenContract
  | shareCooperation
  deriving DecidableEq, Repr

/-- 第五十条规定的三种经营形态均在允许范围之内。 -/
@[legal_model] def art50FormPermitted : OtherAcquisitionForm → Bool
  | .direct => true
  | .shareThenContract => true
  | .shareCooperation => true

/-- 是否属于将土地经营权折股分给本集体经济组织成员后实行的经营形态。 -/
@[legal_model] def art50UsesShare : OtherAcquisitionForm → Bool
  | .direct => false
  | .shareThenContract => true
  | .shareCooperation => true

/-- 第五十条第二款：遵守法律、行政法规，防止水土流失，保护生态环境。 -/
@[legal_model] def art50EcologyObligations
    (lawful erosionControl ecologyProtection : FactStatus) : FactStatus :=
  lawful.and (erosionControl.and ecologyProtection)

@[legal_model] def art50Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art50p1Text, methods := [.literal, .systematic]
     supporting := [⟨art50p2Text, .relatedProvision, "第五十条第二款规定承包四荒应当遵守法律、行政法规，防止水土流失，保护生态环境。"⟩]
     conclusion := "荒山、荒沟、荒丘、荒滩等可以直接通过招标、拍卖、公开协商等方式实行承包经营，也可以将土地经营权折股分给本集体经济组织成员后，再实行承包经营或者股份合作经营；承包四荒的，应当遵守有关法律、行政法规的规定，防止水土流失，保护生态环境。"
     scopeNote := "只判三类经营形态是否在允许范围以及生态保护义务的三项要件；折股分配的具体程序、成员份额与股份合作治理规则不在本条明文（interpretiveGap）。"
     externalFacts := ["承包经营形态", "是否遵守有关法律、行政法规", "是否采取措施防止水土流失", "是否保护生态环境"] },
   art50EcologyObligations⟩

theorem art50FormPermitted_iff (f : OtherAcquisitionForm) :
    art50FormPermitted f = true := by
  cases f <;> rfl

/-- 直接承包不经折股，折股后的承包与股份合作均以折股分配为前提。 -/
theorem art50UsesShare_iff (f : OtherAcquisitionForm) :
    art50UsesShare f = true ↔ f ≠ .direct := by
  cases f <;> decide

theorem art50EcologyObligations_iff
    (lawful erosionControl ecologyProtection : FactStatus) :
    art50EcologyObligations lawful erosionControl ecologyProtection = .established ↔
      lawful = .established ∧ erosionControl = .established ∧
        ecologyProtection = .established := by
  simp [art50EcologyObligations, FactStatus.and_eq_established_iff]

/-- 未防止水土流失的，不满足第五十条第二款规定的生态保护义务。 -/
theorem art50_erosion_control_required (lawful ecologyProtection : FactStatus) :
    art50EcologyObligations lawful .negated ecologyProtection = .negated := by
  simp [art50EcologyObligations, fs_and_left_negated, fs_and_right_negated]

/-- 未保护生态环境的，不满足第五十条第二款规定的生态保护义务。 -/
theorem art50_ecology_required (lawful erosionControl : FactStatus) :
    art50EcologyObligations lawful erosionControl .negated = .negated := by
  simp [art50EcologyObligations, fs_and_right_negated]

/-! ## 第 51 条 本集体经济组织成员的同等条件优先承包权 -/

/-- 第五十一条：本集体经济组织成员在同等条件下享有优先承包权。 -/
@[legal_model] def art51MemberPriority
    (member equalConditions : FactStatus) : FactStatus :=
  member.and equalConditions

@[legal_model] def art51Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art51Text, methods := [.literal]
     conclusion := "以其他方式承包农村土地，在同等条件下，本集体经济组织成员有权优先承包；成员身份与同等条件同时成立时优先承包权成立。"
     scopeNote := "只判优先承包权的两项要件；同等条件的比较项目、优先权的行使程序与期限不在本条明文（interpretiveGap）。"
     externalFacts := ["是否为本次承包土地所属集体经济组织的成员", "是否与其他承包意向人处于同等条件"] },
   art51MemberPriority⟩

theorem art51MemberPriority_iff (member equalConditions : FactStatus) :
    art51MemberPriority member equalConditions = .established ↔
      member = .established ∧ equalConditions = .established := by
  simp [art51MemberPriority, FactStatus.and_eq_established_iff]

/-- 非本集体经济组织成员的，不享有第五十一条的优先承包权。 -/
theorem art51_nonmember_no_priority (equalConditions : FactStatus) :
    art51MemberPriority .negated equalConditions = .negated := by
  simp [art51MemberPriority, fs_and_left_negated]

/-- 不同等条件的，不享有第五十一条的优先承包权。 -/
theorem art51_unequal_conditions_no_priority (member : FactStatus) :
    art51MemberPriority member .negated = .negated := by
  simp [art51MemberPriority, fs_and_right_negated]

/-- 本集体成员处于同等条件时，优先承包权成立。 -/
theorem art51_member_equal_conditions_priority :
    art51MemberPriority .established .established = .established := by decide

/-! ## 第 52 条 发包给集体外主体的同意、批准与资信审查 -/

/-- 三分之二以上同意门槛的精确整数比较：先校验总数非正与同意人数不超过应到人数，
    再判断同意人数达到应到人数三分之二。 -/
@[legal_model] def art52TwoThirds (total yes : Nat) : Bool :=
  decide (0 < total) && decide (yes ≤ total) && decide (2 * total ≤ 3 * yes)

/-- 成员会议三分之二以上成员或者村民代表三分之二以上代表，任一达到即满足同意要件。 -/
@[legal_model] def art52Consent
    (memberTotal memberYes repTotal repYes : Nat) : Bool :=
  art52TwoThirds memberTotal memberYes || art52TwoThirds repTotal repYes

/-- 第五十二条第一款：发包给集体外主体须事先经集体同意并报乡（镇）人民政府批准。 -/
@[legal_model] def art52OutsiderApproval
    (outside consent approval : FactStatus) : FactStatus :=
  outside.and (consent.and approval)

/-- 第五十二条第二款：对集体外承包方的资信情况和经营能力须在签订合同前审查完成。
第四、第五个参数分别表示签约前已完成资信审查、签约前已完成经营能力审查；它们仍采用
三值事实状态，因此签后补审为否，已查但签约前顺序不明为待定。 -/
@[legal_model] def art52OutsiderReview
    (outside creditBeforeSigning capacityBeforeSigning : FactStatus) : FactStatus :=
  outside.and (creditBeforeSigning.and capacityBeforeSigning)

/-- 第五十二条整体：向集体外发包须事先同意、批准，并在签订合同前完成资信与经营能力审查。 -/
@[legal_model] def art52OutsiderContracting
    (outside consent approval creditBeforeSigning capacityBeforeSigning : FactStatus) : FactStatus :=
  outside.and (consent.and (approval.and (creditBeforeSigning.and capacityBeforeSigning)))

/-- 向集体内成员发包时，不适用第五十二条的集体外发包程序。 -/
@[legal_model] def art52OutsideProcedureRequired (outside : Bool) : Bool := outside

@[legal_model] def art52Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art52p1Text, methods := [.literal, .systematic]
     supporting := [⟨art52p2Text, .relatedProvision, "第五十二条第二款原文：“由本集体经济组织以外的单位或者个人承包的，应当对承包方的资信情况和经营能力进行审查后，再签订承包合同。”"⟩]
     conclusion := "发包方将农村土地发包给本集体经济组织以外的单位或者个人承包，应当事先经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意，并报乡（镇）人民政府批准。由本集体经济组织以外的单位或者个人承包的，应当对承包方的资信情况和经营能力进行审查后，再签订承包合同。"
     scopeNote := "只判集体外发包的四项程序要件与三分之二门槛；资信情况和经营能力分别以签订合同前已完成审查的事实输入，审查标准、审查主体与具体程序不在本条明文（interpretiveGap）。签后补审不满足该时序要件，已查但无法确认在签约前完成的，结果待定。向本集体成员发包不适用本条的集体外发包程序。"
     externalFacts := ["承包方是否属于本集体经济组织以外的单位或者个人", "是否事先经成员会议或村民代表会议三分之二以上同意", "是否报乡（镇）人民政府批准", "签订合同前是否已完成承包方资信情况审查", "签订合同前是否已完成承包方经营能力审查"] },
   art52OutsiderContracting⟩

theorem art52TwoThirds_iff (total yes : Nat) :
    art52TwoThirds total yes = true ↔ 0 < total ∧ yes ≤ total ∧ 2 * total ≤ 3 * yes := by
  simp [art52TwoThirds, decide_eq_true_eq, and_assoc]

/-- 同意票数超过应到总数时属不自洽输入，不构成有效表决。 -/
theorem art52TwoThirds_rejects_votes_exceeding_total : art52TwoThirds 3 4 = false := by decide

/-- 三人会议中两人同意，恰好达到三分之二。 -/
theorem art52_two_thirds_exact_three : art52TwoThirds 3 2 = true := by decide

/-- 三人会议中仅一人同意，不足三分之二。 -/
theorem art52_two_thirds_three_one : art52TwoThirds 3 1 = false := by decide

/-- 百人会议须六十七人同意，六十六人仍不足三分之二。 -/
theorem art52_two_thirds_hundred_boundary :
    art52TwoThirds 100 67 = true ∧ art52TwoThirds 100 66 = false := by decide

/-- 应到人数为零时不同意要件成立，避免空集被当作一致同意。 -/
theorem art52_two_thirds_zero_total : art52TwoThirds 0 0 = false := by decide

/-- 成员会议门槛与村民代表门槛为或：任一达到三分之二，同意要件即满足。 -/
theorem art52Consent_iff (mt my rt ry : Nat) :
    art52Consent mt my rt ry = true ↔
      art52TwoThirds mt my = true ∨ art52TwoThirds rt ry = true := by
  simp [art52Consent]

theorem art52OutsiderApproval_iff
    (outside consent approval : FactStatus) :
    art52OutsiderApproval outside consent approval = .established ↔
      outside = .established ∧ consent = .established ∧ approval = .established := by
  simp [art52OutsiderApproval, FactStatus.and_eq_established_iff]

/-- 未取得本集体同意的，向集体外发包不满足第五十二条第一款。 -/
theorem art52_outsider_requires_consent
    (outside approval : FactStatus) :
    art52OutsiderApproval outside .negated approval = .negated := by
  simp [art52OutsiderApproval, fs_and_left_negated, fs_and_right_negated]

/-- 未报乡（镇）人民政府批准的，向集体外发包不满足第五十二条第一款。 -/
theorem art52_outsider_requires_approval
    (outside consent : FactStatus) :
    art52OutsiderApproval outside consent .negated = .negated := by
  simp [art52OutsiderApproval, fs_and_right_negated]

theorem art52OutsiderReview_iff
    (outside creditBeforeSigning capacityBeforeSigning : FactStatus) :
    art52OutsiderReview outside creditBeforeSigning capacityBeforeSigning = .established ↔
      outside = .established ∧ creditBeforeSigning = .established ∧
        capacityBeforeSigning = .established := by
  simp [art52OutsiderReview, FactStatus.and_eq_established_iff]

/-- 未能证明在签订合同前完成资信审查（包括签后补审）的，不满足第五十二条第二款的审查要件。 -/
theorem art52_outsider_requires_credit_review
    (outside capacity : FactStatus) :
  art52OutsiderReview outside .negated capacity = .negated := by
  simp [art52OutsiderReview, fs_and_left_negated, fs_and_right_negated]

/-- 未能证明在签订合同前完成经营能力审查（包括签后补审）的，不满足第五十二条第二款的审查要件。 -/
theorem art52_outsider_requires_capacity_review
    (outside credit : FactStatus) :
  art52OutsiderReview outside credit .negated = .negated := by
  simp [art52OutsiderReview, fs_and_right_negated]

theorem art52OutsiderContracting_iff
    (outside consent approval creditBeforeSigning capacityBeforeSigning : FactStatus) :
    art52OutsiderContracting outside consent approval creditBeforeSigning capacityBeforeSigning = .established ↔
      outside = .established ∧ consent = .established ∧ approval = .established ∧
        creditBeforeSigning = .established ∧ capacityBeforeSigning = .established := by
  simp [art52OutsiderContracting, FactStatus.and_eq_established_iff]

/-- 未能证明在签订合同前完成资信审查的（包括签订合同后补审），向集体外发包的完整要件不成立。 -/
theorem art52_outsider_contracting_requires_credit
    (outside consent approval capacity : FactStatus) :
  art52OutsiderContracting outside consent approval .negated capacity = .negated := by
  simp [art52OutsiderContracting, fs_and_right_negated, fs_and_left_negated]

/-- 其余要件均成立且两项审查均在签约前完成时，第二款时序与第五十二条整体成立。 -/
theorem art52_outsider_contracting_reviews_before_signing :
    art52OutsiderContracting .established .established .established .established .established =
      .established := by decide

/-- 其余要件均成立但资信审查在签约后补做时，第二款时序要件为否。 -/
theorem art52_outsider_contracting_late_credit_review :
    art52OutsiderContracting .established .established .established .negated .established =
      .negated := by decide

/-- 其余要件均成立但经营能力审查在签约后补做时，第二款时序要件为否。 -/
theorem art52_outsider_contracting_late_capacity_review :
    art52OutsiderContracting .established .established .established .established .negated =
      .negated := by decide

/-- 其余要件均成立但无法确认资信审查在签约前完成时，第二款时序要件待定。 -/
theorem art52_outsider_contracting_unknown_credit_review_order :
    art52OutsiderContracting .established .established .established .undetermined .established =
      .undetermined := by decide

/-- 其余要件均成立但无法确认经营能力审查在签约前完成时，第二款时序要件待定。 -/
theorem art52_outsider_contracting_unknown_capacity_review_order :
    art52OutsiderContracting .established .established .established .established .undetermined =
      .undetermined := by decide

/-- 向本集体成员发包，不适用第五十二条的集体外发包程序。 -/
theorem art52_insider_no_outside_procedure :
    art52OutsideProcedureRequired false = false := rfl

/-! ## 第 53 条 其他方式承包的登记、权属证书与经营权流转 -/

/-- 第五十三条允许的土地经营权流转方式。 -/
@[legal_auxiliary "第五十三条其他方式承包土地经营权流转方式（出租、入股、抵押、其他）的分类标签"]
inductive OtherTransferMode where
  | lease
  | shareholding
  | mortgage
  | other
  deriving DecidableEq, Repr

/-- 第五十三条列举的流转方式均在允许范围之内。 -/
@[legal_model] def art53ModePermitted : OtherTransferMode → Bool
  | .lease => true
  | .shareholding => true
  | .mortgage => true
  | .other => true

/-- 第五十三条：经依法登记并取得权属证书。 -/
@[legal_model] def art53RegistrationPrerequisite
    (registered titleCertificate : FactStatus) : FactStatus :=
  registered.and titleCertificate

/-- 第五十三条：经依法登记取得权属证书后，可以依法流转土地经营权。 -/
@[legal_model] def art53TransferAvailable
    (registered titleCertificate lawful : FactStatus) : FactStatus :=
  registered.and (titleCertificate.and lawful)

@[legal_model] def art53Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53Text, methods := [.literal]
     conclusion := "通过招标、拍卖、公开协商等方式承包农村土地，经依法登记取得权属证书的，可以依法采取出租、入股、抵押或者其他方式流转土地经营权；依法登记、取得权属证书与依法流转三项同时成立时流转可用。"
     scopeNote := "只判登记、权属证书与依法流转三项前提及流转方式分类；'依法登记'的登记类型与办理程序、未登记或未取得权属证书时流转的效力不在本条明文（interpretiveGap）。"
     externalFacts := ["是否经依法登记", "是否取得权属证书", "流转是否依法进行", "所采取的流转方式"] },
   art53TransferAvailable⟩

theorem art53ModePermitted_iff (m : OtherTransferMode) :
    art53ModePermitted m = true := by
  cases m <;> rfl

theorem art53RegistrationPrerequisite_iff
    (registered titleCertificate : FactStatus) :
    art53RegistrationPrerequisite registered titleCertificate = .established ↔
      registered = .established ∧ titleCertificate = .established := by
  simp [art53RegistrationPrerequisite, FactStatus.and_eq_established_iff]

/-- 未依法登记的，不满足第五十三条的经营权流转前提。 -/
theorem art53_transfer_requires_registration
    (titleCertificate lawful : FactStatus) :
    art53TransferAvailable .negated titleCertificate lawful = .negated := by
  simp [art53TransferAvailable, fs_and_left_negated]

/-- 未取得权属证书的，不满足第五十三条的经营权流转前提。 -/
theorem art53_transfer_requires_certificate
    (registered lawful : FactStatus) :
    art53TransferAvailable registered .negated lawful = .negated := by
  simp [art53TransferAvailable, fs_and_left_negated, fs_and_right_negated]

/-- 未依法流转的，不满足第五十三条的流转条件。 -/
theorem art53_transfer_requires_lawfulness
    (registered titleCertificate : FactStatus) :
    art53TransferAvailable registered titleCertificate .negated = .negated := by
  simp [art53TransferAvailable, fs_and_right_negated]

theorem art53TransferAvailable_iff
    (registered titleCertificate lawful : FactStatus) :
    art53TransferAvailable registered titleCertificate lawful = .established ↔
      registered = .established ∧ titleCertificate = .established ∧
        lawful = .established := by
  simp [art53TransferAvailable, FactStatus.and_eq_established_iff]

/-! ## 第 54 条 其他方式承包的收益继承与继承人继续承包 -/

/-- 第五十四条：承包人死亡，其应得的承包收益依照继承法继承。 -/
@[legal_model] def art54IncomeInherited
    (death income inheritanceRule : FactStatus) : FactStatus :=
  death.and (income.and inheritanceRule)

/-- 第五十四条：承包期内承包人死亡，其继承人可以继续承包。 -/
@[legal_model] def art54HeirContinue
    (death inTerm heir : FactStatus) : FactStatus :=
  death.and (inTerm.and heir)

@[legal_model] def art54IncomeBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art54Text, methods := [.literal]
     conclusion := "依照本章规定通过招标、拍卖、公开协商等方式取得土地经营权的承包人死亡，其应得的承包收益依照继承法的规定继承；承包人死亡、存在应得承包收益且继承法适用于该收益时继承成立。"
     scopeNote := "只判承包收益继承的触发要件；继承法（现为民法典继承编）的具体继承顺序、份额与遗嘱效力转致其他规范。"
     externalFacts := ["承包人是否死亡", "是否存在应得的承包收益", "继承法是否适用于该承包收益"] },
   art54IncomeInherited⟩

@[legal_model] def art54HeirBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art54Text, methods := [.literal, .systematic]
     conclusion := "依照本章规定通过招标、拍卖、公开协商等方式取得土地经营权的承包人死亡，在承包期内，其继承人可以继续承包；承包人死亡、处于承包期内且存在继承人三项同时成立时继续承包成立。"
     scopeNote := "只判继承人继续承包的三项要件；'继续承包'的行权程序、是否须经发包方同意以及继承人范围不在本条明文（interpretiveGap）。"
     externalFacts := ["承包人是否死亡", "是否处于承包期内", "是否存在该承包人的继承人"] },
   art54HeirContinue⟩

theorem art54IncomeInherited_iff
    (death income inheritanceRule : FactStatus) :
    art54IncomeInherited death income inheritanceRule = .established ↔
      death = .established ∧ income = .established ∧
        inheritanceRule = .established := by
  simp [art54IncomeInherited, FactStatus.and_eq_established_iff]

/-- 承包人未死亡的，不发生第五十四条的承包收益继承。 -/
theorem art54_no_death_no_inheritance (income inheritanceRule : FactStatus) :
    art54IncomeInherited .negated income inheritanceRule = .negated := by
  simp [art54IncomeInherited, fs_and_left_negated]

theorem art54HeirContinue_iff
    (death inTerm heir : FactStatus) :
    art54HeirContinue death inTerm heir = .established ↔
      death = .established ∧ inTerm = .established ∧ heir = .established := by
  simp [art54HeirContinue, FactStatus.and_eq_established_iff]

/-- 承包期已届满的，继承人不落入第五十四条的继续承包。 -/
theorem art54_heir_outside_term_no_continue (death heir : FactStatus) :
    art54HeirContinue death .negated heir = .negated := by
  simp [art54HeirContinue, fs_and_left_negated, fs_and_right_negated]

/-- 没有继承人的，不落入第五十四条的继续承包。 -/
theorem art54_heir_missing_no_continue (death inTerm : FactStatus) :
    art54HeirContinue death inTerm .negated = .negated := by
  simp [art54HeirContinue, fs_and_right_negated]

/-- 承包人死亡、承包期内且存在继承人时，继承人可以继续承包。 -/
theorem art54_heir_in_term_continues :
    art54HeirContinue .established .established .established = .established := by decide

/-! ## 第 66 条 本法实施前既有承包的继续有效与补发证书 -/

/-- 第六十六条：本法实施前按照国家有关农村土地承包的规定承包的，继续有效。 -/
@[legal_model] def art66ContinuesValid
    (contractedUnderStateRules : FactStatus) : FactStatus :=
  contractedUnderStateRules

/-- 第六十六条：既有承包不得重新承包土地。 -/
@[legal_model] def art66RecontractProhibited
    (priorContract recontract : FactStatus) : FactStatus :=
  priorContract.and recontract

/-- 第六十六条：未颁发承包经营权证或者林权证等证书的，应当补发。 -/
@[legal_model] def art66SupplementCertificate
    (priorContract certificateIssued : FactStatus) : FactStatus :=
  priorContract.and certificateIssued.not

/-- 第六十六条：承包期限长于本法规定的，不改变继续有效的结论。 -/
@[legal_model] def art66TermLongerStillValid
    (priorContract _termLonger : FactStatus) : FactStatus :=
  priorContract

@[legal_model] def art66Binding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art66Text, methods := [.literal, .historical]
     conclusion := "本法实施前已经按照国家有关农村土地承包的规定承包，包括承包期限长于本法规定的，本法实施后继续有效，不得重新承包土地；未向承包方颁发土地承包经营权证或者林权证等证书的，应当补发证书。"
     scopeNote := "只判实施前既有承包的继续有效、禁止重新承包与补发证书的触发；补发证书的办理程序与时限不在本条明文（interpretiveGap），承包期限长于本法规定不影响继续有效。"
     externalFacts := ["本法实施前是否已按照国家有关农村土地承包的规定承包", "承包期限是否长于本法规定", "是否重新承包土地", "是否已向承包方颁发土地承包经营权证或者林权证等证书"] },
   art66ContinuesValid⟩

theorem art66ContinuesValid_iff (contractedUnderStateRules : FactStatus) :
    art66ContinuesValid contractedUnderStateRules = .established ↔
      contractedUnderStateRules = .established := Iff.rfl

theorem art66RecontractProhibited_iff (priorContract recontract : FactStatus) :
    art66RecontractProhibited priorContract recontract = .established ↔
      priorContract = .established ∧ recontract = .established := by
  simp [art66RecontractProhibited, FactStatus.and_eq_established_iff]

/-- 既有承包存续期间重新承包土地的，落入第六十六条禁止。 -/
theorem art66_recontract_after_prior_prohibited :
    art66RecontractProhibited .established .established = .established := by decide

theorem art66SupplementCertificate_iff
    (priorContract certificateIssued : FactStatus) :
    art66SupplementCertificate priorContract certificateIssued = .established ↔
      priorContract = .established ∧ certificateIssued = .negated := by
  simp [art66SupplementCertificate, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 已颁发权属证书的，不发生第六十六条的补发义务。 -/
theorem art66_certificate_issued_no_supplement :
    art66SupplementCertificate .established .established = .negated := by decide

/-- 既有承包未颁发权属证书的，应当补发证书。 -/
theorem art66_certificate_missing_supplement_required :
    art66SupplementCertificate .established .negated = .established := by decide

theorem art66TermLongerStillValid_iff
    (priorContract termLonger : FactStatus) :
    art66TermLongerStillValid priorContract termLonger = .established ↔
      priorContract = .established := Iff.rfl

/-- 承包期限长于本法规定的既有承包，本法实施后继续有效。 -/
theorem art66_longer_term_continues :
    art66TermLongerStillValid .established .established = .established := by decide

/-! ## 第 67 条 机动地的百分之五上限与不得增加、不得新留 -/

/-- 第六十七条第一款：机动地面积不得超过本集体经济组织耕地总面积的百分之五。 -/
@[legal_model] def art67WithinFivePercent (total flexible : Nat) : Bool :=
  decide (0 < total) && decide (100 * flexible ≤ 5 * total)

/-- 机动地面积不足耕地总面积百分之五的判断。 -/
@[legal_model] def art67BelowFivePercent (total flexible : Nat) : Bool :=
  decide (0 < total) && decide (100 * flexible < 5 * total)

/-- 第六十七条第一款后段：不足百分之五的不得再增加；新增后仍不得超过百分之五。 -/
@[legal_model] def art67AdditionPermitted (total current proposed : Nat) : Bool :=
  decide (0 < total) && decide (current < proposed) &&
    decide (100 * proposed ≤ 5 * total) && !art67BelowFivePercent total current

/-- 第六十七条第二款并结合第一款：实施前未留机动地的，实施后不得再留机动地；实施前已预留
机动地的，实施后也不得再新留或者增加机动地，其存量保留仅受第一款百分之五上限约束。
本函数判断“实施后新留、再留或者新增机动地是否允许”，对是否已预留两种情形一律为否（false）。 -/
@[legal_model] def art67NoReserveAfter (_reservedBefore : Bool) : Bool :=
  false

@[legal_model] def art67Binding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art67p1Text, methods := [.literal]
     conclusion := "本法实施前已经预留机动地的，机动地面积不得超过本集体经济组织耕地总面积的百分之五；不足百分之五的，不得再增加机动地。机动地面积与耕地总面积以整数面积单位表示时，机动地面积乘以一百不超过耕地总面积乘以五为上限。"
     scopeNote := "只判既有预留机动地面积是否不超过耕地总面积的百分之五以及能否再增加；面积的计算基准、核定方式与土地面积单位换算不在本条明文（interpretiveGap）。本法实施前未留机动地的情形，以及已预留机动地者实施后能否新留，由 art67NoReserveAfter 单独判断。"
     externalFacts := ["本集体经济组织耕地总面积", "本法实施前已预留机动地的面积", "拟增加的机动地面积"] },
   art67WithinFivePercent⟩

@[legal_model] def art67NoReserveBinding : LegalModel (Bool → Bool) :=
  ⟨{ source := art67p2Text, methods := [.literal]
     conclusion := "本法实施前未留机动地的，本法实施后不得再留机动地；本法实施前已预留机动地的，实施后不得再新留或者增加机动地，其存量保留不得超过第一款百分之五的上限且不足百分之五的不得再增加。因此无论实施前是否已预留机动地，实施后新留、再留或者新增机动地一律不获允许。"
     scopeNote := "只判实施后新留、再留或者新增机动地是否允许，对实施前未留（false）与已预留（true）两种情形均输出不得新留（false）；是否在实施前预留不影响实施后不得新留的结论，仅影响存量保留是否受第一款百分之五上限约束。已有预留机动地的存量合规性与增加禁止另由 art67WithinFivePercent、art67BelowFivePercent、art67AdditionPermitted 判断。"
     externalFacts := ["本法实施前是否已留机动地"] },
   art67NoReserveAfter⟩

theorem art67WithinFivePercent_iff (total flexible : Nat) :
    art67WithinFivePercent total flexible = true ↔
      0 < total ∧ 100 * flexible ≤ 5 * total := by
  simp [art67WithinFivePercent, decide_eq_true_eq]

theorem art67BelowFivePercent_iff (total flexible : Nat) :
    art67BelowFivePercent total flexible = true ↔
      0 < total ∧ 100 * flexible < 5 * total := by
  simp [art67BelowFivePercent, decide_eq_true_eq]

/-- 百亩耕地预留五亩机动地恰好在上限内，六亩则超过百分之五。 -/
theorem art67_five_percent_boundary :
    art67WithinFivePercent 100 5 = true ∧ art67WithinFivePercent 100 6 = false := by decide

/-- 耕地总面积为零时不能通过百分之五上限检验。 -/
theorem art67_zero_total_not_within : art67WithinFivePercent 0 0 = false := by decide

/-- 百亩耕地预留四亩机动地，属于不足百分之五。 -/
theorem art67_below_five_percent_example :
    art67BelowFivePercent 100 4 = true := by decide

/-- 已达到百分之五上限的，再增加机动地超过上限，不获允许。 -/
theorem art67_addition_at_cap_impossible :
    art67AdditionPermitted 100 5 6 = false := by decide

/-- 不足百分之五的，即使增加到百分之五也属于第六十七条禁止的增加。 -/
theorem art67_addition_from_below_impossible :
    art67AdditionPermitted 100 4 5 = false := by decide

/-- 全称定理：对任意耕地总面积、现有机动地面积与拟增加面积，第六十七条第一款后段均不允许
实际增加机动地（在已有存量的基础上使面积增加的任何方案一律不获允许）。 -/
theorem art67_addition_never_permitted (total current proposed : Nat) :
    art67AdditionPermitted total current proposed = false := by
  unfold art67AdditionPermitted art67BelowFivePercent
  by_cases h1 : 0 < total
  · by_cases h2 : current < proposed
    · by_cases h3 : 100 * proposed ≤ 5 * total
      · have h4 : 100 * current < 5 * total := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- 第六十七条第二款：实施前未留机动地的，实施后不得再留机动地。 -/
theorem art67_no_reservation_after_absence :
    art67NoReserveAfter false = false := rfl

/-- 第六十七条第一、二款的边界定理：实施前已预留机动地的（如已留百分之三），实施后
同样不得再新留或者增加机动地。 -/
theorem art67_no_new_reservation_after_existing :
    art67NoReserveAfter true = false := rfl

/-- 对实施前是否已预留机动地的两种情形，实施后新留、再留或者新增机动地均不获允许。 -/
theorem art67NoReserveAfter_eq_false (reservedBefore : Bool) :
    art67NoReserveAfter reservedBefore = false := by
  cases reservedBefore <;> rfl

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (art49FeeByCompetition, art49FeeByAgreement, art49AcquiresRight, art49TermsByAgreement,
   art50FormPermitted, art50UsesShare, art50EcologyObligations,
   art51MemberPriority,
   art52TwoThirds, art52Consent, art52OutsiderApproval, art52OutsiderReview,
   art52OutsiderContracting, art52OutsideProcedureRequired,
   art53ModePermitted, art53RegistrationPrerequisite, art53TransferAvailable,
   art54IncomeInherited, art54HeirContinue,
   art66ContinuesValid, art66RecontractProhibited, art66SupplementCertificate,
   art66TermLongerStillValid,
   art67WithinFivePercent, art67BelowFivePercent, art67AdditionPermitted,
   art67NoReserveAfter)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art49Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art48Text, .relatedProvision, "第四十八条规定其他方式承包（四荒）适用本章规定。"⟩,
         ⟨art50p1Text, .relatedProvision, "第五十条第一款规定四荒的直接承包、折股后再承包或者股份合作经营。"⟩,
         ⟨art50p2Text, .relatedProvision, "第五十条第二款规定四荒承包的守法、防止水土流失与生态保护义务。"⟩,
         ⟨art51Text, .relatedProvision, "第五十一条规定本集体经济组织成员在同等条件下的优先承包权。"⟩,
         ⟨art52p1Text, .relatedProvision, "第五十二条第一款规定集体外发包的同意与乡（镇）人民政府批准要件。"⟩,
         ⟨art52p2Text, .relatedProvision, "第五十二条第二款规定集体外承包方的资信情况与经营能力审查。"⟩,
         ⟨art53Text, .relatedProvision, "第五十三条规定其他方式承包经登记取得权属证书后可依法流转土地经营权。"⟩,
         ⟨art54Text, .relatedProvision, "第五十四条规定其他方式承包的承包收益继承与继承人继续承包。"⟩,
         ⟨art66Text, .relatedProvision, "第六十六条规定实施前既有承包继续有效、不得重新承包与补发证书。"⟩,
         ⟨art67p1Text, .relatedProvision, "第六十七条第一款规定机动地不得超过耕地总面积百分之五、不足百分之五不得增加。"⟩,
         ⟨art67p2Text, .relatedProvision, "第六十七条第二款规定实施前未留机动地的，实施后不得再留；结合第一款，实施前已预留机动地的，实施后也不得再新留或者增加。"⟩]
      conclusion := "本模块核验农村土地承包法第三章与第五章第 49 至 54、66、67 条：以其他方式承包农村土地应签订承包合同，承包方取得土地经营权，权利义务与承包期限由双方协商确定，招标、拍卖的承包费通过公开竞标、竞价确定，公开协商等方式的承包费由双方议定。四荒可直接承包，也可将土地经营权折股分给本集体成员后再承包经营或股份合作经营，并应遵守法律法规、防止水土流失、保护生态环境；同等条件下本集体成员优先承包。发包给本集体以外的单位或个人须事先经三分之二以上成员或者三分之二以上村民代表同意并报乡（镇）人民政府批准，并在签订合同前完成承包方资信情况和经营能力审查。其他方式承包经依法登记取得权属证书后可依法采取出租、入股、抵押或者其他方式流转土地经营权。承包人死亡的，应得承包收益依照继承法继承，承包期内继承人可以继续承包。本法实施前既有承包继续有效，包括承包期限长于本法规定的情形，不得重新承包土地，未颁证的应补发证书。实施前已预留机动地的，存量面积不得超过耕地总面积的百分之五，不足百分之五的不得再增加，且实施后不得再新留或者增加机动地；实施前未留机动地的，实施后不得再留。"
      scopeNote := "覆盖第 48 至 54、66、67 条共 9 条；第 49 至 54、66、67 条共 8 条建模，第 48 条为适用范围界定，只登记法源。第 67 条第一款下任何实际增加机动地的方案均不获允许（全称恒假）；第二款结合第一款，实施前未留的不得再留，已预留的存量保留受百分之五上限约束且不得再新留或增加。规范空白（待补解释空白）包括：协商确定期限与权利义务僵局的处理、折股程序与成员份额、集体外承包方资信与经营能力审查标准、审查主体与具体程序、流转登记类型与未登记效力、继承人继续承包的行权程序、补发证书程序与机动地面积计算基准；均以外部事实或解释填补，不据此登记立法缺陷。第 50 条股份合作的政策性安排与第 48 条的适用范围援引不作缺陷登记。"
      assumptions := ["事实状态采用三值逻辑：成立、否定、待定，待定绝不推定为成立或否定",
        "第 52 条三分之二门槛以精确整数交叉比较 2 × 应到人数 ≤ 3 × 同意人数，恰好三分之二为通过",
        "第 52 条同意门槛的成员会议与村民代表会议为或关系，任一达到三分之二即满足同意要件",
        "第 67 条机动地与耕地总面积以同一整数面积单位表示，百分之五上限比较 100 × 机动地 ≤ 5 × 耕地总面积",
        "第 67 条第一款不足百分之五不得再增加与上限约束共同推出任何实际增加均不获允许（全称恒假），实施后新留、再留或新增一律为否，不因实施前是否已预留而不同",
        "第 54 条继承规则转致继承法（现为民法典继承编），本模块只判承包收益继承的触发与继承人继续承包的资格",
        "第 66 条承包期限长于本法规定的情形仍按实施前承包继续有效，不因期限较长而否定效力"]
      externalFacts := ["其他方式承包的合同签订、承包方式、承包期限与权利义务协商",
        "四荒承包经营形态、是否遵守法律行政法规、是否防止水土流失、是否保护生态环境",
        "是否为本集体经济组织成员、是否处于同等条件",
         "承包方是否属于本集体经济组织以外的主体、成员会议或村民代表会议人数与同意人数、乡（镇）人民政府批准、签订合同前是否完成资信与经营能力审查",
        "是否依法登记、是否取得权属证书、流转是否依法、流转方式",
        "承包人是否死亡、是否有应得承包收益、继承法是否适用、是否在承包期内、是否存在继承人",
        "本法实施前是否已按国家规定承包、期限是否长于本法、是否重新承包、是否已颁发权属证书",
        "耕地总面积、实施前预留机动地面积、是否在实施前预留机动地、现有机动地面积、拟增加或新留的机动地面积"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.OtherAcquisition
