import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.Tourism.ScenicEntry

/-!
# 《中华人民共和国旅游法》第95条第1款、第96、97、98、
# 99、100、101、102、103、104、106、107、108、109、
# 110条 · 罚款档次、从业禁止、信用档案与转致处罚

2018年10月26日第二次修正并施行（版本键
2018-10-26，与既有 Tourism 模块一致），全法共
112条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S045）。

本专题只核十五条：第95条第1款未经许可经营
旅行社业务的一般档与违法所得十万元以上倍数
档、责任人员罚款；第96条旅行社四类行为罚款
与情节严重停业整顿或者吊销；第97条所列行为
一般档与违法所得五万元以上倍数档；第98条
违反第三十五条一般档与违法所得三十万元以上
倍数档；第99条未履行报告义务罚款；第100条
所列行为罚款与滞留等严重后果吊销；第101条
安排参观参与违法违规项目活动罚款；第102条
无证导游领队、私自承揽业务、索取小费三款
罚款与公告、证件触发；第103条吊销后三年内
从业禁止；第104条给予或者收受贿赂处罚与
情节严重吊销；第106条景区价格违法、第107条
安全生产与消防安全两项转致处罚；第108条
记入信用档案向社会公布；第109条工作人员
滥用职权等尚不构成犯罪的处分；第110条构成
犯罪追究刑事责任。

第95条第2款镜像原文有损坏字符，本专题不建模
该款；第97、100条镜像未逐项给出列举项原文，
所列行为以单一外部事实入参。既有登记第14、
35、43、44、45、58、63、64、66、67、69、70、
71、72、105条不重证，故本专题不含该十五条，
第105条亦不在内。

金额约定：罚款区间界限与违法所得均以整数分
计，档次含本数；倍数档下限为违法所得一倍、
上限为五倍，恰达门槛时倍数档下限与一般档
上限同额、两档相接。责令改正、没收违法所得、
责令停业整顿、暂扣或者吊销导游证等非金额
后果不在本专题结论内；停业整顿或者吊销、
公告、从业禁止、信用档案、处分与转致处罚
只核触发结论，不建模为必然执行，择一裁量
不在结论内。情节严重、严重后果未定时相应
触发未定，不污染已成立的罚款区间。并列触发
情形各有独立三态入参，已确立分支不被其他
分支未定污染。区间无结果只表示本条触发
未成立或者尚不能确定，不编码为零罚款。
违法所得为负时经营者罚款无结果，但不污染
不参与该计算的责任人员罚款与资格触发。
-/

namespace CnLaw.Semantics.Economic.Tourism.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 经营者罚款与责任人员罚款区间。 -/
@[legal_model] structure OperatorPersonResult where
  operatorFine : Option FineRange
  personFine : Option FineRange
  deriving DecidableEq, Repr

/-- 经营者罚款、责任人员罚款区间与加重后果
（停业整顿或者吊销等）触发结论。 -/
@[legal_model] structure OperatorPersonSeriousResult where
  operatorFine : Option FineRange
  personFine : Option FineRange
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 导游、领队罚款区间与附加后果（公告或者
暂扣、吊销导游证）触发结论。 -/
@[legal_model] structure GuideResult where
  fine : Option FineRange
  additionalConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第103条两类主体从业禁止触发结论，逐类分列。 -/
@[legal_model] structure ProhibitionResult where
  guideBan : FactStatus
  managerBan : FactStatus
  deriving DecidableEq, Repr

/-- 第104条市场监督管理部门处罚与吊销旅行社
业务经营许可证两项触发结论。 -/
@[legal_model] structure BriberyResult where
  marketPenalty : FactStatus
  revocation : FactStatus
  deriving DecidableEq, Repr

/-! ## 第95条第1款：未经许可经营旅行社业务 -/

@[legal_model] def article95Paragraph1 :
    LegalModel (FactStatus → Int → OperatorPersonResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 95 "1",
        "违反本法规定，未经许可经营旅行社业务的，由旅游主管部门或者市场监督管理部门责令改正，没收违法所得，并处一万元以上十万元以下罚款；违法所得十万元以上的，并处违法所得一倍以上五倍以下罚款；对有关责任人员，处二千元以上二万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违反本法规定、未经许可经营旅行社业务时，经营者罚款为一万元以上十万元以下，违法所得十万元以上时为违法所得一倍以上五倍以下；有关责任人员罚款为二千元以上二万元以下。"
     scopeNote := "只核第95条第1款两项罚款区间；责令改正、没收违法所得不在本结论内；违法所得以整数分计，恰十万元落一倍以上五倍以下档、其下限与一般档上限同为十万元；违法所得为负时经营者罚款无结果，但不参与该计算的责任人员罚款不受污染；第95条第2款镜像原文有损坏字符，本专题不建模该款。"
     externalFacts := ["是否违反本法规定、未经许可经营旅行社业务",
       "违法所得（整数分）"] },
   fun conduct illegalGainsCents =>
     ⟨match conduct with
      | .established =>
          if 0 ≤ illegalGainsCents then
            some (if 10000000 ≤ illegalGainsCents then
              ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
            else ⟨1000000, 10000000⟩)
          else none
      | _ => none,
      match conduct with
      | .established => some ⟨200000, 2000000⟩
      | _ => none⟩⟩

theorem article95Paragraph1_tiers_adjoin :
    (article95Paragraph1.expected .established 9999900).operatorFine =
        some ⟨1000000, 10000000⟩ ∧
      (article95Paragraph1.expected .established 10000000).operatorFine =
        some ⟨10000000, 50000000⟩ ∧
      (article95Paragraph1.expected .established 10000000).personFine =
        some ⟨200000, 2000000⟩ ∧
      (10000000 : Nat) = 10000000 := by
  decide

theorem article95Paragraph1_gates :
    (article95Paragraph1.expected .negated 10000000).operatorFine = none ∧
      (article95Paragraph1.expected .undetermined 10000000).operatorFine = none ∧
      (article95Paragraph1.expected .established (-1)).operatorFine = none ∧
      (article95Paragraph1.expected .established (-1)).personFine =
        some ⟨200000, 2000000⟩ := by
  decide

theorem article95Paragraph1_operator_characterization
    (conduct : FactStatus)
    (illegalGainsCents : Int) (range : FineRange) :
    (article95Paragraph1.expected conduct
        illegalGainsCents).operatorFine = some range ↔
      conduct = .established ∧ 0 ≤ illegalGainsCents ∧
        range = (if 10000000 ≤ illegalGainsCents then
          ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
        else ⟨1000000, 10000000⟩) := by
  cases conduct <;> simp [article95Paragraph1] <;> intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article95Paragraph1_person_independent_of_gains
    (illegalGainsCents : Int) :
    (article95Paragraph1.expected .established illegalGainsCents).personFine =
        some ⟨200000, 2000000⟩ ∧
      (article95Paragraph1.expected .negated illegalGainsCents).personFine = none ∧
      (article95Paragraph1.expected .undetermined illegalGainsCents).personFine =
        none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第96条：旅行社四类行为 -/

@[legal_model] def article96 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 96 "1",
        "旅行社违反本法规定，有下列行为之一的，由旅游主管部门责令改正，没收违法所得，并处五千元以上五万元以下罚款；情节严重的，责令停业整顿或者吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款："⟩
     methods := [.literal]
     conclusion := "旅行社有第96条所列四类行为之一时，旅行社罚款为五千元以上五万元以下，直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；情节严重时责令停业整顿或者吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第96条两项罚款区间与情节严重触发；责令改正、没收违法所得不在本结论内，「责令停业整顿或者吊销」的择一裁量不在结论内；四类行为逐项独立入参；情节严重未定时触发未定，不污染已成立的罚款区间。"
     externalFacts := ["旅行社是否未按照规定为出境或者入境团队旅游安排领队或者导游全程陪同",
       "旅行社是否安排未取得导游证的人员提供导游服务或者安排不具备领队条件的人员提供领队服务",
       "旅行社是否未向临时聘用的导游支付导游服务费用",
       "旅行社是否要求导游垫付或者向导游收取费用",
       "是否情节严重"] },
   fun conduct1 conduct2 conduct3 conduct4 serious =>
     let gate := (((conduct1.or conduct2).or conduct3).or conduct4)
     ⟨match gate with
      | .established => some ⟨500000, 5000000⟩
      | _ => none,
      match gate with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      gate.and serious⟩⟩

theorem article96_each_conduct_independent :
    (article96.expected .established .undetermined .undetermined .undetermined .undetermined).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article96.expected .undetermined .established .undetermined .undetermined .undetermined).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article96.expected .undetermined .undetermined .established .undetermined .undetermined).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article96.expected .undetermined .undetermined .undetermined .established .undetermined).operatorFine =
        some ⟨500000, 5000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article96_gates :
    article96.expected .negated .negated .negated .negated .established =
        ⟨none, none, .negated⟩ ∧
      (article96.expected .undetermined .negated .negated .negated .established).operatorFine = none ∧
      (article96.expected .established .undetermined .undetermined .undetermined .undetermined).seriousConsequence =
        .undetermined ∧
      (article96.expected .established .undetermined .undetermined .undetermined .negated).seriousConsequence = .negated ∧
      (article96.expected .established .undetermined .undetermined .undetermined .established).seriousConsequence =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article96_operator_characterization
    (conduct1 conduct2 conduct3 conduct4 serious : FactStatus) (range : FineRange) :
    (article96.expected conduct1 conduct2 conduct3 conduct4 serious).operatorFine =
        some range ↔
      (conduct1 = .established ∨
        conduct2 = .established ∨
        conduct3 = .established ∨
        conduct4 = .established) ∧
        range = ⟨500000, 5000000⟩ := by
  cases conduct1 <;> cases conduct2 <;> cases conduct3 <;> cases conduct4 <;> cases serious <;>
    simp [article96, FactStatus.or, FactStatus.and, eq_comm]

theorem article96_tier_relation :
    (article96.expected .established .undetermined .undetermined .undetermined .established).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article96.expected .established .undetermined .undetermined .undetermined .established).personFine =
        some ⟨200000, 2000000⟩ ∧
      (5000000 : Nat) = 10 * 500000 ∧ (2000000 : Nat) = 10 * 200000 := by
  decide

/-! ## 第97条：旅行社所列行为与违法所得五万元门槛 -/

@[legal_model] def article97 :
    LegalModel (FactStatus → FactStatus → Int → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 97 "1",
        "旅行社违反本法规定，有下列行为之一的，由旅游主管部门或者有关部门责令改正，没收违法所得，并处五千元以上五万元以下罚款；违法所得五万元以上的，并处违法所得一倍以上五倍以下罚款；情节严重的，责令停业整顿或者吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款："⟩
     methods := [.literal]
     conclusion := "旅行社有第97条所列行为之一时，旅行社罚款为五千元以上五万元以下，违法所得五万元以上时为违法所得一倍以上五倍以下；直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；情节严重时责令停业整顿或者吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第97条两项罚款区间与情节严重触发；责令改正、没收违法所得不在本结论内；镜像未逐项给出本条列举项原文，所列行为以单一外部事实入参、待镜像补齐后逐项拆分；违法所得以整数分计，恰五万元落倍数档、其下限与一般档上限同为五万元；违法所得为负时旅行社罚款无结果，责任人员罚款与情节严重触发不受污染；情节严重未定时触发未定。"
     externalFacts := ["旅行社是否有第97条所列行为之一（镜像未逐项给出列举项原文）",
       "是否情节严重",
       "违法所得（整数分）"] },
   fun conduct serious illegalGainsCents =>
     ⟨match conduct with
      | .established =>
          if 0 ≤ illegalGainsCents then
            some (if 5000000 ≤ illegalGainsCents then
              ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
            else ⟨500000, 5000000⟩)
          else none
      | _ => none,
      match conduct with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      conduct.and serious⟩⟩

theorem article97_tiers_adjoin :
    (article97.expected .established .undetermined 4999900).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article97.expected .established .undetermined 5000000).operatorFine =
        some ⟨5000000, 25000000⟩ ∧
      (article97.expected .established .undetermined 5000000).personFine =
        some ⟨200000, 2000000⟩ ∧
      (5000000 : Nat) = 5000000 := by
  decide

theorem article97_gates :
    (article97.expected .negated .established 5000000).operatorFine = none ∧
      (article97.expected .undetermined .established 5000000).operatorFine = none ∧
      (article97.expected .established .undetermined (-1)).operatorFine = none ∧
      (article97.expected .established .undetermined (-1)).personFine =
        some ⟨200000, 2000000⟩ := by
  decide

theorem article97_operator_characterization
    (conduct serious : FactStatus)
    (illegalGainsCents : Int) (range : FineRange) :
    (article97.expected conduct serious
        illegalGainsCents).operatorFine = some range ↔
      conduct = .established ∧ 0 ≤ illegalGainsCents ∧
        range = (if 5000000 ≤ illegalGainsCents then
          ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
        else ⟨500000, 5000000⟩) := by
  cases conduct <;> cases serious <;> simp [article97] <;> intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article97_person_independent_of_gains
    (serious : FactStatus) (illegalGainsCents : Int) :
    (article97.expected .established serious illegalGainsCents).personFine =
        some ⟨200000, 2000000⟩ ∧
      (article97.expected .negated serious illegalGainsCents).personFine =
        none ∧
      (article97.expected .undetermined serious illegalGainsCents).personFine =
        none := by
  cases serious <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 第98条：违反第三十五条与违法所得三十万元门槛 -/

@[legal_model] def article98 :
    LegalModel (FactStatus → FactStatus → Int → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 98 "1",
        "旅行社违反本法第三十五条规定的，由旅游主管部门责令改正，没收违法所得，责令停业整顿，并处三万元以上三十万元以下罚款；违法所得三十万元以上的，并处违法所得一倍以上五倍以下罚款；情节严重的，吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，没收违法所得，处二千元以上二万以下罚款，并暂扣或者吊销导游证。"⟩
     methods := [.literal]
     conclusion := "旅行社违反本法第三十五条规定时，旅行社罚款为三万元以上三十万元以下，违法所得三十万元以上时为违法所得一倍以上五倍以下；直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；情节严重时吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第98条两项罚款区间与情节严重吊销触发；责令改正、没收违法所得、责令停业整顿、暂扣或者吊销导游证不在本结论内；责任人员罚款原文作「二万以下」，引文按镜像；违法所得以整数分计，恰三十万元落倍数档、其下限与一般档上限同为三十万元；违法所得为负时旅行社罚款无结果，责任人员罚款与吊销触发不受污染。"
     externalFacts := ["旅行社是否违反本法第三十五条规定",
       "是否情节严重",
       "违法所得（整数分）"] },
   fun conduct serious illegalGainsCents =>
     ⟨match conduct with
      | .established =>
          if 0 ≤ illegalGainsCents then
            some (if 30000000 ≤ illegalGainsCents then
              ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
            else ⟨3000000, 30000000⟩)
          else none
      | _ => none,
      match conduct with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      conduct.and serious⟩⟩

theorem article98_tiers_adjoin :
    (article98.expected .established .undetermined 29999900).operatorFine =
        some ⟨3000000, 30000000⟩ ∧
      (article98.expected .established .undetermined 30000000).operatorFine =
        some ⟨30000000, 150000000⟩ ∧
      (article98.expected .established .undetermined 30000000).personFine =
        some ⟨200000, 2000000⟩ ∧
      (30000000 : Nat) = 30000000 := by
  decide

theorem article98_gates :
    (article98.expected .negated .established 30000000).operatorFine = none ∧
      (article98.expected .undetermined .established 30000000).operatorFine = none ∧
      (article98.expected .established .undetermined (-1)).operatorFine = none ∧
      (article98.expected .established .undetermined (-1)).personFine =
        some ⟨200000, 2000000⟩ := by
  decide

theorem article98_operator_characterization
    (conduct serious : FactStatus)
    (illegalGainsCents : Int) (range : FineRange) :
    (article98.expected conduct serious
        illegalGainsCents).operatorFine = some range ↔
      conduct = .established ∧ 0 ≤ illegalGainsCents ∧
        range = (if 30000000 ≤ illegalGainsCents then
          ⟨illegalGainsCents.toNat, 5 * illegalGainsCents.toNat⟩
        else ⟨3000000, 30000000⟩) := by
  cases conduct <;> cases serious <;> simp [article98] <;> intro _ <;> exact ⟨Eq.symm, Eq.symm⟩

theorem article98_person_independent_of_gains
    (serious : FactStatus) (illegalGainsCents : Int) :
    (article98.expected .established serious illegalGainsCents).personFine =
        some ⟨200000, 2000000⟩ ∧
      (article98.expected .negated serious illegalGainsCents).personFine =
        none ∧
      (article98.expected .undetermined serious illegalGainsCents).personFine =
        none := by
  cases serious <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 第99条：未履行报告义务 -/

@[legal_model] def article99 :
    LegalModel (FactStatus → FactStatus → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 99 "1",
        "旅行社未履行本法第五十五条规定的报告义务的，由旅游主管部门处五千元以上五万元以下罚款；情节严重的，责令停业整顿或者吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款，并暂扣或者吊销导游证。"⟩
     methods := [.literal]
     conclusion := "旅行社未履行本法第五十五条规定的报告义务时，旅行社罚款为五千元以上五万元以下，直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；情节严重时责令停业整顿或者吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第99条两项罚款区间与情节严重触发；暂扣或者吊销导游证不在本结论内；情节严重未定时触发未定，不污染已成立的罚款区间。"
     externalFacts := ["旅行社是否未履行本法第五十五条规定的报告义务",
       "是否情节严重"] },
   fun conduct1 serious =>
     let gate := conduct1
     ⟨match gate with
      | .established => some ⟨500000, 5000000⟩
      | _ => none,
      match gate with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      gate.and serious⟩⟩

theorem article99_each_conduct_independent :
    (article99.expected .established .undetermined).operatorFine =
        some ⟨500000, 5000000⟩ := by
  exact rfl

theorem article99_gates :
    article99.expected .negated .established =
        ⟨none, none, .negated⟩ ∧
      (article99.expected .undetermined .established).operatorFine = none ∧
      (article99.expected .established .undetermined).seriousConsequence =
        .undetermined ∧
      (article99.expected .established .negated).seriousConsequence = .negated ∧
      (article99.expected .established .established).seriousConsequence =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article99_operator_characterization
    (conduct1 serious : FactStatus) (range : FineRange) :
    (article99.expected conduct1 serious).operatorFine =
        some range ↔
      (conduct1 = .established) ∧
        range = ⟨500000, 5000000⟩ := by
  cases conduct1 <;> cases serious <;>
    simp [article99, FactStatus.and, eq_comm]

theorem article99_tier_relation :
    (article99.expected .established .established).operatorFine =
        some ⟨500000, 5000000⟩ ∧
      (article99.expected .established .established).personFine =
        some ⟨200000, 2000000⟩ ∧
      (5000000 : Nat) = 10 * 500000 ∧ (2000000 : Nat) = 10 * 200000 := by
  decide

/-! ## 第100条：旅行社所列行为与滞留等严重后果 -/

@[legal_model] def article100 :
    LegalModel (FactStatus → FactStatus → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 100 "1",
        "旅行社违反本法规定，有下列行为之一的，由旅游主管部门责令改正，处三万元以上三十万元以下罚款，并责令停业整顿；造成旅游者滞留等严重后果的，吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款，并暂扣或者吊销导游证："⟩
     methods := [.literal]
     conclusion := "旅行社有第100条所列行为之一时，旅行社罚款为三万元以上三十万元以下，直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；造成旅游者滞留等严重后果时吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第100条两项罚款区间与严重后果吊销触发；责令改正、责令停业整顿、暂扣或者吊销导游证不在本结论内；镜像未逐项给出本条列举项原文，所列行为以单一外部事实入参、待镜像补齐后逐项拆分；严重后果未定时吊销触发未定，不污染已成立的罚款区间。"
     externalFacts := ["旅行社是否有第100条所列行为之一（镜像未逐项给出列举项原文）",
       "是否造成旅游者滞留等严重后果"] },
   fun conduct1 seriousConsequence =>
     let gate := conduct1
     ⟨match gate with
      | .established => some ⟨3000000, 30000000⟩
      | _ => none,
      match gate with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      gate.and seriousConsequence⟩⟩

theorem article100_each_conduct_independent :
    (article100.expected .established .undetermined).operatorFine =
        some ⟨3000000, 30000000⟩ := by
  exact rfl

theorem article100_gates :
    article100.expected .negated .established =
        ⟨none, none, .negated⟩ ∧
      (article100.expected .undetermined .established).operatorFine = none ∧
      (article100.expected .established .undetermined).seriousConsequence =
        .undetermined ∧
      (article100.expected .established .negated).seriousConsequence = .negated ∧
      (article100.expected .established .established).seriousConsequence =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article100_operator_characterization
    (conduct1 seriousConsequence : FactStatus) (range : FineRange) :
    (article100.expected conduct1 seriousConsequence).operatorFine =
        some range ↔
      (conduct1 = .established) ∧
        range = ⟨3000000, 30000000⟩ := by
  cases conduct1 <;> cases seriousConsequence <;>
    simp [article100, FactStatus.and, eq_comm]

theorem article100_tier_relation :
    (article100.expected .established .established).operatorFine =
        some ⟨3000000, 30000000⟩ ∧
      (article100.expected .established .established).personFine =
        some ⟨200000, 2000000⟩ ∧
      (30000000 : Nat) = 10 * 3000000 ∧ (2000000 : Nat) = 10 * 200000 := by
  decide

/-! ## 第101条：安排参观参与违法违规项目活动 -/

@[legal_model] def article101 :
    LegalModel (FactStatus → FactStatus → OperatorPersonSeriousResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 101 "1",
        "旅行社违反本法规定，安排旅游者参观或者参与违反我国法律、法规和社会公德的项目或者活动的，由旅游主管部门责令改正，没收违法所得，责令停业整顿，并处二万元以上二十万元以下罚款；情节严重的，吊销旅行社业务经营许可证；对直接负责的主管人员和其他直接责任人员，处二千元以上二万元以下罚款，并暂扣或者吊销导游证。"⟩
     methods := [.literal]
     conclusion := "旅行社安排旅游者参观或者参与违反我国法律、法规和社会公德的项目或者活动时，旅行社罚款为二万元以上二十万元以下，直接负责的主管人员和其他直接责任人员罚款为二千元以上二万元以下；情节严重时吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第101条两项罚款区间与情节严重吊销触发；责令改正、没收违法所得、责令停业整顿、暂扣或者吊销导游证不在本结论内；情节严重未定时触发未定，不污染已成立的罚款区间。"
     externalFacts := ["旅行社是否安排旅游者参观或者参与违反我国法律、法规和社会公德的项目或者活动",
       "是否情节严重"] },
   fun conduct1 serious =>
     let gate := conduct1
     ⟨match gate with
      | .established => some ⟨2000000, 20000000⟩
      | _ => none,
      match gate with
      | .established => some ⟨200000, 2000000⟩
      | _ => none,
      gate.and serious⟩⟩

theorem article101_each_conduct_independent :
    (article101.expected .established .undetermined).operatorFine =
        some ⟨2000000, 20000000⟩ := by
  exact rfl

theorem article101_gates :
    article101.expected .negated .established =
        ⟨none, none, .negated⟩ ∧
      (article101.expected .undetermined .established).operatorFine = none ∧
      (article101.expected .established .undetermined).seriousConsequence =
        .undetermined ∧
      (article101.expected .established .negated).seriousConsequence = .negated ∧
      (article101.expected .established .established).seriousConsequence =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article101_operator_characterization
    (conduct1 serious : FactStatus) (range : FineRange) :
    (article101.expected conduct1 serious).operatorFine =
        some range ↔
      (conduct1 = .established) ∧
        range = ⟨2000000, 20000000⟩ := by
  cases conduct1 <;> cases serious <;>
    simp [article101, FactStatus.and, eq_comm]

theorem article101_tier_relation :
    (article101.expected .established .established).operatorFine =
        some ⟨2000000, 20000000⟩ ∧
      (article101.expected .established .established).personFine =
        some ⟨200000, 2000000⟩ ∧
      (20000000 : Nat) = 10 * 2000000 ∧ (2000000 : Nat) = 10 * 200000 := by
  decide

/-! ## 第102条第1款：无证导游领队活动 -/

@[legal_model] def article102Paragraph1 :
    LegalModel (FactStatus → FactStatus → GuideResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 102 "1",
        "违反本法规定，未取得导游证或者不具备领队条件而从事导游、领队活动的，由旅游主管部门责令改正，没收违法所得，并处一千元以上一万元以下罚款，予以公告。"⟩
     methods := [.literal]
     conclusion := "未取得导游证而从事导游活动，或者不具备领队条件而从事领队活动，任一确立时，罚款为一千元以上一万元以下，予以公告的触发成立。"
     scopeNote := "只核第102条第1款罚款区间与公告触发；责令改正、没收违法所得不在本结论内；两类无证活动逐项独立入参，均被否定时罚款无结果、公告触发不成立，一类未定另一类被否定时罚款无结果、公告触发未定。"
     externalFacts := ["是否未取得导游证而从事导游活动",
       "是否不具备领队条件而从事领队活动"] },
   fun unlicensedGuide unqualifiedLeader =>
     let gate := unlicensedGuide.or unqualifiedLeader
     ⟨match gate with
      | .established => some ⟨100000, 1000000⟩
      | _ => none,
      gate⟩⟩

theorem article102Paragraph1_each_conduct_independent :
    (article102Paragraph1.expected .established .undetermined).fine =
        some ⟨100000, 1000000⟩ ∧
      (article102Paragraph1.expected .undetermined .established).fine =
        some ⟨100000, 1000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article102Paragraph1_gates :
    article102Paragraph1.expected .negated .negated =
        ⟨none, .negated⟩ ∧
      article102Paragraph1.expected .undetermined .negated =
        ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl⟩

theorem article102Paragraph1_fine_characterization
    (unlicensedGuide unqualifiedLeader : FactStatus) (range : FineRange) :
    (article102Paragraph1.expected unlicensedGuide
        unqualifiedLeader).fine = some range ↔
      (unlicensedGuide = .established ∨
        unqualifiedLeader = .established) ∧
        range = ⟨100000, 1000000⟩ := by
  cases unlicensedGuide <;> cases unqualifiedLeader <;>
    simp [article102Paragraph1, FactStatus.or, eq_comm]

theorem article102Paragraph1_announcement_iff
    (unlicensedGuide unqualifiedLeader : FactStatus) :
    (article102Paragraph1.expected unlicensedGuide
        unqualifiedLeader).additionalConsequence = .established ↔
      unlicensedGuide = .established ∨
        unqualifiedLeader = .established := by
  cases unlicensedGuide <;> cases unqualifiedLeader <;> decide +revert

/-! ## 第102条第2款：导游领队私自承揽业务 -/

@[legal_model] def article102Paragraph2 :
    LegalModel (FactStatus → FactStatus → GuideResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 102 "2",
        "导游、领队违反本法规定，私自承揽业务的，由旅游主管部门责令改正，没收违法所得，处一千元以上一万元以下罚款，并暂扣或者吊销导游证。"⟩
     methods := [.literal]
     conclusion := "主体为导游或者领队且私自承揽业务时，罚款为一千元以上一万元以下，暂扣或者吊销导游证的触发成立。"
     scopeNote := "只核第102条第2款罚款区间与暂扣或者吊销导游证触发；责令改正、没收违法所得不在本结论内，「暂扣或者吊销」的择一裁量不在结论内；主体类别为明示入参，非导游、领队不触发本款，不表示其不受其他条款调整。"
     externalFacts := ["主体是否为导游或者领队",
       "是否违反本法规定、私自承揽业务"] },
   fun isGuideOrLeader privateBusiness =>
     let gate := isGuideOrLeader.and privateBusiness
     ⟨match gate with
      | .established => some ⟨100000, 1000000⟩
      | _ => none,
      gate⟩⟩

theorem article102Paragraph2_established :
    article102Paragraph2.expected .established .established =
      ⟨some ⟨100000, 1000000⟩, .established⟩ := rfl

theorem article102Paragraph2_gates :
    article102Paragraph2.expected .negated .established =
        ⟨none, .negated⟩ ∧
      article102Paragraph2.expected .established .negated =
        ⟨none, .negated⟩ ∧
      article102Paragraph2.expected .undetermined .established =
        ⟨none, .undetermined⟩ ∧
      article102Paragraph2.expected .established .undetermined =
        ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article102Paragraph2_fine_characterization
    (isGuideOrLeader privateBusiness : FactStatus) (range : FineRange) :
    (article102Paragraph2.expected isGuideOrLeader privateBusiness).fine =
        some range ↔
      isGuideOrLeader = .established ∧
        privateBusiness = .established ∧
        range = ⟨100000, 1000000⟩ := by
  cases isGuideOrLeader <;> cases privateBusiness <;>
    simp [article102Paragraph2, FactStatus.and, eq_comm]

theorem article102Paragraph2_credential_iff
    (isGuideOrLeader privateBusiness : FactStatus) :
    (article102Paragraph2.expected isGuideOrLeader
        privateBusiness).additionalConsequence = .established ↔
      isGuideOrLeader = .established ∧
        privateBusiness = .established := by
  cases isGuideOrLeader <;> cases privateBusiness <;> decide +revert

/-! ## 第102条第3款：导游领队索取小费 -/

@[legal_model] def article102Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → GuideResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 102 "3",
        "导游、领队违反本法规定，向旅游者索取小费的，由旅游主管部门责令退还，处一千元以上一万元以下罚款；情节严重的，并暂扣或者吊销导游证。"⟩
     methods := [.literal]
     conclusion := "主体为导游或者领队且向旅游者索取小费时，罚款为一千元以上一万元以下；情节严重时暂扣或者吊销导游证的触发成立。"
     scopeNote := "只核第102条第3款罚款区间与情节严重时暂扣或者吊销导游证触发；责令退还不在本结论内；主体类别为明示入参；情节严重未定时证件触发未定，不污染已成立的罚款区间。"
     externalFacts := ["主体是否为导游或者领队",
       "是否违反本法规定、向旅游者索取小费",
       "是否情节严重"] },
   fun isGuideOrLeader solicitsTip serious =>
     let gate := isGuideOrLeader.and solicitsTip
     ⟨match gate with
      | .established => some ⟨100000, 1000000⟩
      | _ => none,
      gate.and serious⟩⟩

theorem article102Paragraph3_established :
    article102Paragraph3.expected .established .established .established =
      ⟨some ⟨100000, 1000000⟩, .established⟩ ∧
      article102Paragraph3.expected .established .established .undetermined =
        ⟨some ⟨100000, 1000000⟩, .undetermined⟩ := by
  exact ⟨rfl, rfl⟩

theorem article102Paragraph3_gates :
    article102Paragraph3.expected .negated .established .established =
        ⟨none, .negated⟩ ∧
      article102Paragraph3.expected .established .negated .established =
        ⟨none, .negated⟩ ∧
      article102Paragraph3.expected .established .established .negated =
        ⟨some ⟨100000, 1000000⟩, .negated⟩ ∧
      article102Paragraph3.expected .undetermined .established .established =
        ⟨none, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article102Paragraph3_fine_characterization
    (isGuideOrLeader solicitsTip serious : FactStatus)
    (range : FineRange) :
    (article102Paragraph3.expected isGuideOrLeader solicitsTip
        serious).fine = some range ↔
      isGuideOrLeader = .established ∧ solicitsTip = .established ∧
        range = ⟨100000, 1000000⟩ := by
  cases isGuideOrLeader <;> cases solicitsTip <;> cases serious <;>
    simp [article102Paragraph3, FactStatus.and, eq_comm]

theorem article102Paragraph3_credential_iff
    (isGuideOrLeader solicitsTip serious : FactStatus) :
    (article102Paragraph3.expected isGuideOrLeader solicitsTip
        serious).additionalConsequence = .established ↔
      isGuideOrLeader = .established ∧ solicitsTip = .established ∧
        serious = .established := by
  cases isGuideOrLeader <;> cases solicitsTip <;> cases serious <;>
    decide +revert

/-! ## 第103条：吊销后三年内从业禁止 -/

@[legal_model] def article103 :
    LegalModel (FactStatus → FactStatus → FactStatus → ProhibitionResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 103 "1",
        "违反本法规定被吊销导游证的导游、领队和受到吊销旅行社业务经营许可证处罚的旅行社的有关管理人员，自处罚之日起未逾三年的，不得重新申请导游证或者从事旅行社业务。"⟩
     methods := [.literal]
     conclusion := "被吊销导游证的导游、领队自处罚之日起未逾三年时不得重新申请导游证或者从事旅行社业务的触发成立；受到吊销旅行社业务经营许可证处罚的旅行社的有关管理人员自处罚之日起未逾三年时同一禁止触发成立。"
     scopeNote := "只核第103条两类主体的从业禁止触发，逐类分列；未逾三年为按公历期间计算的外部事实，本模型不计算起算日与届满日；两类主体逐项独立入参；已逾三年（未逾被否定）时两项触发均不成立，未逾未定时相应触发未定。"
     externalFacts := ["主体是否为违反本法规定被吊销导游证的导游或者领队",
       "主体是否为受到吊销旅行社业务经营许可证处罚的旅行社的有关管理人员",
       "自处罚之日起是否未逾三年（按公历期间计算）"] },
   fun revokedGuide manager withinThreeYears =>
     ⟨revokedGuide.and withinThreeYears,
      manager.and withinThreeYears⟩⟩

theorem article103_each_subject_independent :
    article103.expected .established .undetermined .established =
        ⟨.established, .undetermined⟩ ∧
      article103.expected .undetermined .established .established =
        ⟨.undetermined, .established⟩ := by
  exact ⟨rfl, rfl⟩

theorem article103_gates :
    article103.expected .established .established .negated =
        ⟨.negated, .negated⟩ ∧
      article103.expected .established .established .undetermined =
        ⟨.undetermined, .undetermined⟩ ∧
      article103.expected .negated .negated .established =
        ⟨.negated, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article103_guide_ban_iff
    (revokedGuide manager withinThreeYears : FactStatus) :
    (article103.expected revokedGuide manager
        withinThreeYears).guideBan = .established ↔
      revokedGuide = .established ∧
        withinThreeYears = .established := by
  cases revokedGuide <;> cases manager <;> cases withinThreeYears <;>
    decide +revert

theorem article103_manager_ban_iff
    (revokedGuide manager withinThreeYears : FactStatus) :
    (article103.expected revokedGuide manager
        withinThreeYears).managerBan = .established ↔
      manager = .established ∧ withinThreeYears = .established := by
  cases revokedGuide <;> cases manager <;> cases withinThreeYears <;>
    decide +revert

/-! ## 第104条：给予或者收受贿赂 -/

@[legal_model] def article104 :
    LegalModel (FactStatus → FactStatus → FactStatus → BriberyResult) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 104 "1",
        "旅游经营者违反本法规定，给予或者收受贿赂的，由市场监督管理部门依照有关法律、法规的规定处罚；情节严重的，并由旅游主管部门吊销旅行社业务经营许可证。"⟩
     methods := [.literal]
     conclusion := "旅游经营者给予贿赂或者收受贿赂任一确立时，由市场监督管理部门依照有关法律、法规的规定处罚的触发成立；情节严重时并由旅游主管部门吊销旅行社业务经营许可证的触发成立。"
     scopeNote := "只核第104条市场监督管理部门处罚与情节严重吊销两项触发；有关法律、法规的具体处罚内容不在本结论内；给予与收受逐项独立入参；情节严重未定时吊销触发未定，不污染已成立的处罚触发；非旅行社的旅游经营者情节严重时吊销旅行社业务经营许可证的适用范围待法学复核。"
     externalFacts := ["旅游经营者是否违反本法规定、给予贿赂",
       "旅游经营者是否违反本法规定、收受贿赂",
       "是否情节严重"] },
   fun givesBribe receivesBribe serious =>
     let gate := givesBribe.or receivesBribe
     ⟨gate, gate.and serious⟩⟩

theorem article104_each_conduct_independent :
    article104.expected .established .undetermined .undetermined =
        ⟨.established, .undetermined⟩ ∧
      article104.expected .undetermined .established .established =
        ⟨.established, .established⟩ := by
  exact ⟨rfl, rfl⟩

theorem article104_gates :
    article104.expected .negated .negated .established =
        ⟨.negated, .negated⟩ ∧
      article104.expected .undetermined .negated .established =
        ⟨.undetermined, .undetermined⟩ ∧
      article104.expected .established .negated .negated =
        ⟨.established, .negated⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article104_market_penalty_iff
    (givesBribe receivesBribe serious : FactStatus) :
    (article104.expected givesBribe receivesBribe
        serious).marketPenalty = .established ↔
      givesBribe = .established ∨ receivesBribe = .established := by
  cases givesBribe <;> cases receivesBribe <;> cases serious <;>
    decide +revert

theorem article104_revocation_iff
    (givesBribe receivesBribe serious : FactStatus) :
    (article104.expected givesBribe receivesBribe
        serious).revocation = .established ↔
      (givesBribe = .established ∨ receivesBribe = .established) ∧
        serious = .established := by
  cases givesBribe <;> cases receivesBribe <;> cases serious <;>
    decide +revert

/-! ## 第106条：景区价格违法转致 -/

@[legal_model] def article106 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 106 "1",
        "景区违反本法规定，擅自提高门票或者另行收费项目的价格，或者有其他价格违法行为的，由有关主管部门依照有关法律、法规的规定处罚。"⟩
     methods := [.literal]
     conclusion := "景区擅自提高门票价格、擅自提高另行收费项目的价格或者有其他价格违法行为，任一确立时，由有关主管部门依照有关法律、法规的规定处罚的触发成立。"
     scopeNote := "只核第106条转致处罚触发；有关法律、法规的具体处罚内容不在本结论内；三类价格违法行为逐项独立入参，均被否定时触发不成立，一类未定其余被否定时触发未定。"
     externalFacts := ["景区是否违反本法规定、擅自提高门票的价格",
       "景区是否违反本法规定、擅自提高另行收费项目的价格",
       "景区是否有其他价格违法行为"] },
   fun ticketPrice extraChargePrice otherPriceViolation => (ticketPrice.or extraChargePrice).or otherPriceViolation⟩

theorem article106_each_independent :
    article106.expected .established .undetermined .undetermined = .established ∧
      article106.expected .undetermined .established .undetermined = .established ∧
      article106.expected .undetermined .undetermined .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article106_gates :
    article106.expected .negated .negated .negated = .negated ∧
      article106.expected .undetermined .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article106_established_iff
    (ticketPrice extraChargePrice otherPriceViolation : FactStatus) :
    article106.expected ticketPrice extraChargePrice otherPriceViolation = .established ↔
      ticketPrice = .established ∨ extraChargePrice = .established ∨
        otherPriceViolation = .established := by
  cases ticketPrice <;> cases extraChargePrice <;> cases otherPriceViolation <;> decide +revert

theorem article106_negated_iff
    (ticketPrice extraChargePrice otherPriceViolation : FactStatus) :
    article106.expected ticketPrice extraChargePrice otherPriceViolation = .negated ↔
      ticketPrice = .negated ∧ extraChargePrice = .negated ∧
        otherPriceViolation = .negated := by
  cases ticketPrice <;> cases extraChargePrice <;> cases otherPriceViolation <;> decide +revert

/-! ## 第107条：安全生产与消防安全转致 -/

@[legal_model] def article107 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 107 "1",
        "旅游经营者违反有关安全生产管理和消防安全管理的法律、法规或者国家标准、行业标准的，由有关主管部门依照有关法律、法规的规定处罚。"⟩
     methods := [.literal]
     conclusion := "旅游经营者违反有关安全生产管理的法律、法规或者国家标准、行业标准，或者违反有关消防安全管理的法律、法规或者国家标准、行业标准，任一确立时，由有关主管部门依照有关法律、法规的规定处罚的触发成立。"
     scopeNote := "只核第107条转致处罚触发；有关法律、法规的具体处罚内容不在本结论内；安全生产与消防安全两类违反逐项独立入参，均被否定时触发不成立，一类未定另一类被否定时触发未定。"
     externalFacts := ["旅游经营者是否违反有关安全生产管理的法律、法规或者国家标准、行业标准",
       "旅游经营者是否违反有关消防安全管理的法律、法规或者国家标准、行业标准"] },
   fun safetyViolation fireViolation => safetyViolation.or fireViolation⟩

theorem article107_each_independent :
    article107.expected .established .undetermined = .established ∧
      article107.expected .undetermined .established = .established := by
  exact ⟨rfl, rfl⟩

theorem article107_gates :
    article107.expected .negated .negated = .negated ∧
      article107.expected .undetermined .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article107_established_iff
    (safetyViolation fireViolation : FactStatus) :
    article107.expected safetyViolation fireViolation = .established ↔
      safetyViolation = .established ∨ fireViolation = .established := by
  cases safetyViolation <;> cases fireViolation <;> decide +revert

theorem article107_negated_iff
    (safetyViolation fireViolation : FactStatus) :
    article107.expected safetyViolation fireViolation = .negated ↔
      safetyViolation = .negated ∧ fireViolation = .negated := by
  cases safetyViolation <;> cases fireViolation <;> decide +revert

/-! ## 第108条：记入信用档案向社会公布 -/

@[legal_model] def article108 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 108 "1",
        "对违反本法规定的旅游经营者及其从业人员，旅游主管部门和有关部门应当记入信用档案，向社会公布。"⟩
     methods := [.literal]
     conclusion := "旅游经营者违反本法规定或者其从业人员违反本法规定，任一确立时，旅游主管部门和有关部门应当记入信用档案、向社会公布的触发成立。"
     scopeNote := "只核第108条记入信用档案并向社会公布的触发；信用档案的具体记入与公布规则不在本结论内；经营者与从业人员两类违反逐项独立入参，均被否定时触发不成立，一类未定另一类被否定时触发未定。"
     externalFacts := ["旅游经营者是否违反本法规定",
       "旅游经营者的从业人员是否违反本法规定"] },
   fun operatorViolation employeeViolation => operatorViolation.or employeeViolation⟩

theorem article108_each_independent :
    article108.expected .established .undetermined = .established ∧
      article108.expected .undetermined .established = .established := by
  exact ⟨rfl, rfl⟩

theorem article108_gates :
    article108.expected .negated .negated = .negated ∧
      article108.expected .undetermined .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article108_established_iff
    (operatorViolation employeeViolation : FactStatus) :
    article108.expected operatorViolation employeeViolation = .established ↔
      operatorViolation = .established ∨ employeeViolation = .established := by
  cases operatorViolation <;> cases employeeViolation <;> decide +revert

theorem article108_negated_iff
    (operatorViolation employeeViolation : FactStatus) :
    article108.expected operatorViolation employeeViolation = .negated ↔
      operatorViolation = .negated ∧ employeeViolation = .negated := by
  cases operatorViolation <;> cases employeeViolation <;> decide +revert

/-! ## 第109条：工作人员滥用职权等尚不构成犯罪 -/

@[legal_model] def article109 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 109 "1",
        "旅游主管部门和有关部门的工作人员在履行监督管理职责中，滥用职权、玩忽职守、徇私舞弊，尚不构成犯罪的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "旅游主管部门和有关部门的工作人员在履行监督管理职责中滥用职权、玩忽职守或者徇私舞弊任一确立且尚不构成犯罪时，依法给予处分的触发成立。"
     scopeNote := "只核第109条处分触发；三类行为逐项独立入参；尚不构成犯罪被否定时本条处分触发不成立，表示转入刑事责任判断，不编码为无责任；尚不构成犯罪未定时触发未定；处分种类不在本结论内。"
     externalFacts := ["旅游主管部门和有关部门的工作人员在履行监督管理职责中是否滥用职权",
       "旅游主管部门和有关部门的工作人员在履行监督管理职责中是否玩忽职守",
       "旅游主管部门和有关部门的工作人员在履行监督管理职责中是否徇私舞弊",
       "是否尚不构成犯罪"] },
   fun abuse neglect favoritism notCrime =>
     ((abuse.or neglect).or favoritism).and notCrime⟩

theorem article109_each_conduct_independent :
    article109.expected .established .undetermined .undetermined
        .established = .established ∧
      article109.expected .undetermined .established .undetermined
        .established = .established ∧
      article109.expected .undetermined .undetermined .established
        .established = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article109_gates :
    article109.expected .established .negated .negated .negated =
        .negated ∧
      article109.expected .established .negated .negated .undetermined =
        .undetermined ∧
      article109.expected .negated .negated .negated .established =
        .negated ∧
      article109.expected .undetermined .negated .negated .established =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article109_established_iff
    (abuse neglect favoritism notCrime : FactStatus) :
    article109.expected abuse neglect favoritism notCrime =
        .established ↔
      (abuse = .established ∨ neglect = .established ∨
        favoritism = .established) ∧ notCrime = .established := by
  cases abuse <;> cases neglect <;> cases favoritism <;>
    cases notCrime <;> decide +revert

theorem article109_negated_iff
    (abuse neglect favoritism notCrime : FactStatus) :
    article109.expected abuse neglect favoritism notCrime = .negated ↔
      (abuse = .negated ∧ neglect = .negated ∧
        favoritism = .negated) ∨ notCrime = .negated := by
  cases abuse <;> cases neglect <;> cases favoritism <;>
    cases notCrime <;> decide +revert

/-! ## 第110条：构成犯罪追究刑事责任 -/

@[legal_model] def article110 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨.fromFamily CnLaw.Semantics.ScenicEntry.family .v2018 110 "1",
        "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定且构成犯罪时，依法追究刑事责任的触发成立。"
     scopeNote := "只核第110条刑事责任转致触发，不建模刑罚的具体内容；未违反本法规定或者不构成犯罪时触发不成立，任一未定另一确立时触发未定。"
     externalFacts := ["是否违反本法规定",
       "是否构成犯罪"] },
   fun violation crime => violation.and crime⟩

theorem article110_established :
    article110.expected .established .established = .established := rfl

theorem article110_gates :
    article110.expected .negated .established = .negated ∧
      article110.expected .established .negated = .negated ∧
      article110.expected .undetermined .established = .undetermined ∧
      article110.expected .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article110_established_iff
    (violation crime : FactStatus) :
    article110.expected violation crime = .established ↔
      violation = .established ∧ crime = .established := by
  cases violation <;> cases crime <;> decide +revert

theorem article110_negated_iff
    (violation crime : FactStatus) :
    article110.expected violation crime = .negated ↔
      violation = .negated ∨ crime = .negated := by
  cases violation <;> cases crime <;> decide +revert

end CnLaw.Semantics.Economic.Tourism.PenaltyTiers
