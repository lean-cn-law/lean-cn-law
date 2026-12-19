import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第26、28至35条 · 扰乱公共秩序行为处罚档次

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
既有登记第27条不重证；在审专题第1至11、24条、
第12至23、25条与第36至46条、传唤询问专题（第96条
起）与条号转致专题不触碰。

本专题只核九条：第26条扰乱单位、公共场所、公共
交通工具与选举秩序及聚众首要分子；第28条扰乱大型
群众性活动秩序、禁止进入场馆与违反进入；第29条
谣言、虚假危险物质与扬言犯罪；第30条寻衅滋事；
第31条邪教、会道门与迷信活动；第32条无线电干扰；
第33条计算机信息系统危害；第34条传销；第35条
国家重要活动与英雄烈士保护。第47条起侵犯人身权利
财产权利与妨害社会管理、程序章不在本专题内。

第26、28、29、30、31、32、33、35条引文止于镜像
规范层所载冒号，列举行为据镜像条件字段逐项独立
入参、不编造镜像外文字，在范围说明中写明。并列
行为、并列处置逐项独立入参；合取与析取为强克莱尼
语义，任一析取分支确立时析取即确立，未定只在可能
影响结果时传播、不塌陷为否定、也不污染无关结论。
拘留以日计、罚款以分计（整数分）、禁止进入期限以
月计；「五日以下」等条文未明示下限者下限以零计。
情节档位未定时处罚档位未定、数值字段为零，不编码
为无处罚；警告或者罚款、拘留或者罚款、可以并处
罚款分别入档，未设该处置的档位记为否定。「可以
同时责令」「可以处」以资格确立入档、非必然处置，
见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicOrder
open CnLaw CnLaw.Organization

/-- 处罚档位结论：状态、拘留日数区间、罚款分区间、警告替代、罚款替代、可以并处罚款、并处罚款、两项附随处置触发状态与禁止进入期限月区间；状态未确立时数值字段为零。 -/
@[legal_model] structure PenaltyOutcome where
  status : FactStatus
  detentionMinDays : Nat
  detentionMaxDays : Nat
  fineMinFen : Nat
  fineMaxFen : Nat
  warningAlternative : FactStatus
  fineAlternative : FactStatus
  optionalFine : FactStatus
  mandatoryFine : FactStatus
  firstAncillary : FactStatus
  secondAncillary : FactStatus
  banMinMonths : Nat
  banMaxMonths : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "单档处罚门控：行为确立时取该档，行为未定时结论未定，行为否定时结论否定"]
def singleOutcome (act : FactStatus) (tier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act with
  | .established => tier
  | .undetermined => undeterminedTier
  | .negated => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩

@[legal_auxiliary "两档处罚门控：行为与情节档位均确立或否定时取相应档，任一未定且可能影响档位时结论未定，行为否定时结论否定"]
def tierOutcome (act severity : FactStatus) (baseTier altTier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act, severity with
  | .established, .established => altTier
  | .established, .negated => baseTier
  | .established, .undetermined => undeterminedTier
  | .undetermined, _ => undeterminedTier
  | .negated, _ => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩

@[legal_auxiliary "单档处罚确证条件，供各条刻画证明"]
theorem singleOutcome_status_established_iff (act : FactStatus) (tier undeterminedTier : PenaltyOutcome)
    (htier : tier.status = .established) (hundet : undeterminedTier.status = .undetermined) :
    (singleOutcome act tier undeterminedTier).status = .established ↔ act = .established := by
  cases act <;> simp [singleOutcome, htier, hundet]

@[legal_auxiliary "两档处罚确证条件，供各条刻画证明"]
theorem tierOutcome_status_established_iff (act severity : FactStatus)
    (baseTier altTier undeterminedTier : PenaltyOutcome)
    (hbase : baseTier.status = .established) (halt : altTier.status = .established)
    (hundet : undeterminedTier.status = .undetermined) :
    (tierOutcome act severity baseTier altTier undeterminedTier).status = .established ↔
      act = .established ∧ (severity = .established ∨ severity = .negated) := by
  cases act <;> cases severity <;> simp [tierOutcome, hbase, halt, hundet]


@[legal_model] def article26Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 26, "1"⟩, "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "扰乱单位秩序，扰乱公共场所秩序，扰乱公共交通工具上的秩序，非法拦截或者强登、扒乘机动车、船舶、航空器以及其他交通工具影响交通工具正常行驶，或者破坏依法进行的选举秩序五类行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第26条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可，不编造镜像外文字；情节较重未定时档位未定，警告替代与可以并处罚款分别入档。"
     externalFacts := ["是否扰乱单位秩序", "是否扰乱公共场所秩序", "是否扰乱公共交通工具上的秩序", "是否非法拦截或者强登、扒乘交通工具影响正常行驶", "是否破坏依法进行的选举秩序", "情节是否较重"] },
   fun unitOrder publicPlaceOrder transportOrder interceptTransport electionOrder heavier => tierOutcome (((((unitOrder.or publicPlaceOrder).or transportOrder).or interceptTransport).or electionOrder)) heavier ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article26Paragraph1_established :
    article26Paragraph1.expected .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article26Paragraph1.expected .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article26Paragraph1_gates :
    (article26Paragraph1.expected .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article26Paragraph1.expected .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article26Paragraph1.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article26Paragraph1_characterization (unitOrder : FactStatus) (publicPlaceOrder : FactStatus) (transportOrder : FactStatus) (interceptTransport : FactStatus) (electionOrder : FactStatus) (heavier : FactStatus) :
    ((article26Paragraph1.expected unitOrder publicPlaceOrder transportOrder interceptTransport electionOrder heavier).status = .established ↔
      (((((unitOrder.or publicPlaceOrder).or transportOrder).or interceptTransport).or electionOrder)) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article26Paragraph2 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 26, "2"⟩, "聚众实施前款行为的，对首要分子处十日以上十五日以下拘留，可以并处二千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "聚众实施第26条第1款行为的，对首要分子处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第26条第2款首要分子一档；聚众实施前款行为与首要分子身份须同时确立，非首要分子不适用本款、不编码为无处罚；可以并处罚款入档。"
     externalFacts := ["是否聚众实施第26条第1款行为", "是否属首要分子"] },
   fun crowdAct ringleader => singleOutcome ((crowdAct.and ringleader)) ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article26Paragraph2_established :
    article26Paragraph2.expected .established .established = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article26Paragraph2_gates :
    (article26Paragraph2.expected .undetermined .undetermined).status = .undetermined ∧
    (article26Paragraph2.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article26Paragraph2.expected .negated .negated).status = .negated := by
  decide

theorem article26Paragraph2_characterization (crowdAct : FactStatus) (ringleader : FactStatus) :
    ((article26Paragraph2.expected crowdAct ringleader).status = .established ↔
      ((crowdAct.and ringleader)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article28Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 28, "1"⟩, "有下列行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "强行进入场内，违反规定在场内燃放烟花爆竹或者其他物品，展示侮辱性标语、条幅等物品，围攻裁判员、运动员或者其他工作人员，向场内投掷杂物、不听制止，或者其他扰乱大型群众性活动秩序的行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第28条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可，等字所指其他大型群众性活动以扰乱秩序外部事实涵盖；情节严重未定时档位未定。"
     externalFacts := ["是否强行进入场内", "是否违反规定在场内燃放烟花爆竹或者其他物品", "是否展示侮辱性标语、条幅等物品", "是否围攻裁判员、运动员或者其他工作人员", "是否向场内投掷杂物、不听制止", "是否有其他扰乱大型群众性活动秩序的行为", "是否扰乱体育、文化等大型群众性活动秩序", "情节是否严重"] },
   fun forceEntry fireworks insultingBanner besiegeStaff throwObjects otherDisturbance disturbedOrder serious => tierOutcome (((((((forceEntry.or fireworks).or insultingBanner).or besiegeStaff).or throwObjects).or otherDisturbance).and disturbedOrder)) serious ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article28Paragraph1_established :
    article28Paragraph1.expected .established .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article28Paragraph1.expected .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article28Paragraph1_gates :
    (article28Paragraph1.expected .established .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article28Paragraph1.expected .established .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article28Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article28Paragraph1_characterization (forceEntry : FactStatus) (fireworks : FactStatus) (insultingBanner : FactStatus) (besiegeStaff : FactStatus) (throwObjects : FactStatus) (otherDisturbance : FactStatus) (disturbedOrder : FactStatus) (serious : FactStatus) :
    ((article28Paragraph1.expected forceEntry fireworks insultingBanner besiegeStaff throwObjects otherDisturbance disturbedOrder serious).status = .established ↔
      (((((((forceEntry.or fireworks).or insultingBanner).or besiegeStaff).or throwObjects).or otherDisturbance).and disturbedOrder)) = .established ∧ (serious = .established ∨ serious = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article28Paragraph2Ban :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 28, "2"⟩, "因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出；违反规定进入体育场馆、演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "因扰乱体育比赛或者文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出。"
     scopeNote := "只核第28条第2款前半禁止进入资格；第一项附随结论确立表示可以同时责令的资格成立、非必然责令，禁止期限以月计六至十二个月；体育比赛与文艺演出逐项独立入参，被处拘留须同时确立。"
     externalFacts := ["是否因扰乱体育比赛秩序", "是否因扰乱文艺演出活动秩序", "是否被处以拘留处罚"] },
   fun sports performance detained => singleOutcome (((sports.or performance).and detained)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated, 6, 12⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article28Paragraph2Ban_established :
    article28Paragraph2Ban.expected .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated, 6, 12⟩ := by
  decide

theorem article28Paragraph2Ban_gates :
    (article28Paragraph2Ban.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article28Paragraph2Ban.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article28Paragraph2Ban.expected .negated .negated .negated).status = .negated := by
  decide

theorem article28Paragraph2Ban_characterization (sports : FactStatus) (performance : FactStatus) (detained : FactStatus) :
    ((article28Paragraph2Ban.expected sports performance detained).status = .established ↔
      (((sports.or performance).and detained)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article28Paragraph2Entry :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 28, "2"⟩, "因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出；违反规定进入体育场馆、演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违反禁止进入规定进入体育场馆或者演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第28条第2款后半违反进入处置；第一项附随结论为强行带离现场，状态确立表示可以处拘留或者罚款的资格成立、非必然处罚，拘留或者罚款替代入档，五日以下下限以零日计。"
     externalFacts := ["是否违反规定进入体育场馆", "是否违反规定进入演出场馆"] },
   fun stadium venue => singleOutcome ((stadium.or venue)) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .established, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article28Paragraph2Entry_established :
    article28Paragraph2Entry.expected .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .established, .negated, 0, 0⟩ := by
  decide

theorem article28Paragraph2Entry_gates :
    (article28Paragraph2Entry.expected .undetermined .undetermined).status = .undetermined ∧
    (article28Paragraph2Entry.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article28Paragraph2Entry.expected .negated .negated).status = .negated := by
  decide

theorem article28Paragraph2Entry_characterization (stadium : FactStatus) (venue : FactStatus) :
    ((article28Paragraph2Entry.expected stadium venue).status = .established ↔
      ((stadium.or venue)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article29 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 29, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "故意散布谣言、谎报险情、疫情、警情或者以其他方法故意扰乱公共秩序，投放虚假的爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质扰乱公共秩序，或者扬言实施放火、爆炸、投放危险物质等犯罪扰乱公共秩序三类行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第29条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可，等字范围以各行为外部事实涵盖；情节较轻未定时档位未定，轻档拘留或者罚款替代、重档可以并处罚款分别入档。"
     externalFacts := ["是否故意散布谣言、谎报险情、疫情、警情或者以其他方法故意扰乱公共秩序", "是否投放虚假危险物质扰乱公共秩序", "是否扬言实施放火、爆炸、投放危险物质等犯罪扰乱公共秩序", "情节是否较轻"] },
   fun rumour falseHazard threatenedCrime minor => tierOutcome (((rumour.or falseHazard).or threatenedCrime)) minor ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article29_established :
    article29.expected .established .established .established .negated = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ∧
    article29.expected .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article29_gates :
    (article29.expected .established .established .established .undetermined).status = .undetermined ∧
    (article29.expected .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article29.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article29_characterization (rumour : FactStatus) (falseHazard : FactStatus) (threatenedCrime : FactStatus) (minor : FactStatus) :
    ((article29.expected rumour falseHazard threatenedCrime minor).status = .established ↔
      (((rumour.or falseHazard).or threatenedCrime)) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article30 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 30, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留或者一千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："⟩
     methods := [.literal]
     conclusion := "结伙斗殴或者随意殴打他人，追逐、拦截他人，强拿硬要或者任意损毁、占用公私财物，或者其他寻衅滋事行为四类行为之一的，处五日以上十日以下拘留或者一千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第30条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可；情节较重未定时档位未定，拘留或者罚款替代与可以并处罚款分别入档。"
     externalFacts := ["是否结伙斗殴或者随意殴打他人", "是否追逐、拦截他人", "是否强拿硬要或者任意损毁、占用公私财物", "是否有其他寻衅滋事行为", "情节是否较重"] },
   fun gangFight chaseIntercept seizeProperty otherProvocation heavier => tierOutcome ((((gangFight.or chaseIntercept).or seizeProperty).or otherProvocation)) heavier ⟨.established, 5, 10, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article30_established :
    article30.expected .established .established .established .established .negated = ⟨.established, 5, 10, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article30.expected .established .established .established .established .established = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article30_gates :
    (article30.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article30.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article30.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article30_characterization (gangFight : FactStatus) (chaseIntercept : FactStatus) (seizeProperty : FactStatus) (otherProvocation : FactStatus) (heavier : FactStatus) :
    ((article30.expected gangFight chaseIntercept seizeProperty otherProvocation heavier).status = .established ↔
      ((((gangFight.or chaseIntercept).or seizeProperty).or otherProvocation)) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 31, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，可以并处二千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "组织、教唆、胁迫、诱骗、煽动他人从事邪教、会道门活动，或者利用邪教、会道门、迷信活动扰乱社会秩序、损害他人身体健康，冒用宗教、气功名义扰乱社会秩序、损害他人身体健康，或者制作、传播宣扬邪教、会道门、迷信内容的物品、信息、资料三类行为之一的，处十日以上十五日以下拘留，可以并处二千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第31条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可；情节较轻未定时档位未定，两档均可以并处罚款、上限随档位变化。"
     externalFacts := ["是否组织、教唆、胁迫、诱骗、煽动他人从事邪教、会道门活动或者利用邪教、会道门、迷信活动扰乱社会秩序、损害他人身体健康", "是否冒用宗教、气功名义扰乱社会秩序、损害他人身体健康", "是否制作、传播宣扬邪教、会道门、迷信内容的物品、信息、资料", "情节是否较轻"] },
   fun cultActivity religionPretext cultMaterial minor => tierOutcome (((cultActivity.or religionPretext).or cultMaterial)) minor ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article31_established :
    article31.expected .established .established .established .negated = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ∧
    article31.expected .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article31_gates :
    (article31.expected .established .established .established .undetermined).status = .undetermined ∧
    (article31.expected .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article31.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article31_characterization (cultActivity : FactStatus) (religionPretext : FactStatus) (cultMaterial : FactStatus) (minor : FactStatus) :
    ((article31.expected cultActivity religionPretext cultMaterial minor).status = .established ↔
      (((cultActivity.or religionPretext).or cultMaterial)) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article32 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 32, "1"⟩, "违反国家规定，有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留："⟩
     methods := [.literal]
     conclusion := "违反国家规定，故意干扰无线电业务正常进行，产生有害干扰经有关主管部门指出后拒不采取有效措施消除，或者未经批准设置、使用无线电台（站）或者擅自使用无线电频率从事违法活动三类行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留。"
     scopeNote := "只核第32条两档拘留；引文止于镜像规范层所载冒号，违反国家规定须与列举行为之一同时确立、列举行为逐项独立入参；情节严重未定时档位未定。"
     externalFacts := ["是否违反国家规定", "是否故意干扰无线电业务正常进行", "是否产生有害干扰经指出后拒不采取有效措施消除", "是否未经批准设置、使用无线电台（站）或者擅自使用无线电频率从事违法活动", "情节是否严重"] },
   fun stateRules interfereRadio harmfulInterference unapprovedStation serious => tierOutcome ((stateRules.and ((interfereRadio.or harmfulInterference).or unapprovedStation))) serious ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article32_established :
    article32.expected .established .established .established .established .negated = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article32.expected .established .established .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article32_gates :
    (article32.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article32.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article32.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article32_characterization (stateRules : FactStatus) (interfereRadio : FactStatus) (harmfulInterference : FactStatus) (unapprovedStation : FactStatus) (serious : FactStatus) :
    ((article32.expected stateRules interfereRadio harmfulInterference unapprovedStation serious).status = .established ↔
      ((stateRules.and ((interfereRadio.or harmfulInterference).or unapprovedStation))) = .established ∧ (serious = .established ∨ serious = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 33, "1"⟩, "有下列行为之一，造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留："⟩
     methods := [.literal]
     conclusion := "非法侵入计算机信息系统或者获取数据、非法控制，破坏计算机信息系统功能，破坏计算机信息系统数据和应用程序，故意制作、传播计算机病毒等破坏性程序，或者提供侵入工具或者帮助五类行为之一、造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留。"
     scopeNote := "只核第33条两档拘留；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可，造成危害须同时确立、未造成危害不适用本条不编码为无处罚；情节较重未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否非法侵入计算机信息系统或者获取数据、非法控制", "是否破坏计算机信息系统功能", "是否破坏计算机信息系统数据和应用程序", "是否故意制作、传播计算机病毒等破坏性程序", "是否提供侵入工具或者帮助", "是否造成危害", "情节是否较重"] },
   fun intrusion destroyFunction destroyData virus provideTool harm heavier => tierOutcome ((((((intrusion.or destroyFunction).or destroyData).or virus).or provideTool).and harm)) heavier ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 5, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article33_established :
    article33.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article33.expected .established .established .established .established .established .established .established = ⟨.established, 5, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article33_gates :
    (article33.expected .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article33.expected .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article33.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article33_characterization (intrusion : FactStatus) (destroyFunction : FactStatus) (destroyData : FactStatus) (virus : FactStatus) (provideTool : FactStatus) (harm : FactStatus) (heavier : FactStatus) :
    ((article33.expected intrusion destroyFunction destroyData virus provideTool harm heavier).status = .established ↔
      ((((((intrusion.or destroyFunction).or destroyData).or virus).or provideTool).and harm)) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article34Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 34, "1"⟩, "组织、领导传销活动的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "组织或者领导传销活动的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     scopeNote := "只核第34条第1款两档拘留；组织与领导逐项独立入参、任一确立即可；情节较轻未定时档位未定。"
     externalFacts := ["是否组织传销活动", "是否领导传销活动", "情节是否较轻"] },
   fun organize lead minor => tierOutcome ((organize.or lead)) minor ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article34Paragraph1_established :
    article34Paragraph1.expected .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article34Paragraph1.expected .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article34Paragraph1_gates :
    (article34Paragraph1.expected .established .established .undetermined).status = .undetermined ∧
    (article34Paragraph1.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article34Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article34Paragraph1_characterization (organize : FactStatus) (lead : FactStatus) (minor : FactStatus) :
    ((article34Paragraph1.expected organize lead minor).status = .established ↔
      ((organize.or lead)) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article34Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 34, "2"⟩, "胁迫、诱骗他人参加传销活动的，处五日以上十日以下拘留；情节较重的，处十日以上十五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "胁迫或者诱骗他人参加传销活动的，处五日以上十日以下拘留；情节较重的，处十日以上十五日以下拘留。"
     scopeNote := "只核第34条第2款两档拘留；胁迫与诱骗逐项独立入参、任一确立即可；情节较重未定时档位未定。"
     externalFacts := ["是否胁迫他人参加传销活动", "是否诱骗他人参加传销活动", "情节是否较重"] },
   fun coerce induce heavier => tierOutcome ((coerce.or induce)) heavier ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article34Paragraph2_established :
    article34Paragraph2.expected .established .established .negated = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article34Paragraph2.expected .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article34Paragraph2_gates :
    (article34Paragraph2.expected .established .established .undetermined).status = .undetermined ∧
    (article34Paragraph2.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article34Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article34Paragraph2_characterization (coerce : FactStatus) (induce : FactStatus) (heavier : FactStatus) :
    ((article34Paragraph2.expected coerce induce heavier).status = .established ↔
      ((coerce.or induce)) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 35, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留或者一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处五千元以下罚款："⟩
     methods := [.literal]
     conclusion := "在国家重要活动场所周边故意从事与活动性质相违背的行为不听劝阻，在英雄烈士纪念设施保护范围内从事有损纪念设施环境氛围活动不听劝阻或者侵占、破坏、污损英雄烈士纪念设施，侮辱、诽谤或者以其他方式侵害英雄烈士的姓名、肖像、名誉、荣誉损害公共利益，亵渎、否定英雄烈士事迹和精神或者制作、传播美化侵略言论物品扰乱公共秩序，或者在公共场所或者强制他人穿着、佩戴美化侵略服饰标志不听劝阻造成不良影响五类行为之一的，处五日以上十日以下拘留或者一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处五千元以下罚款。"
     scopeNote := "只核第35条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可；情节较重未定时档位未定，基础档罚款有一千元下限、拘留或者罚款替代，重档可以并处罚款无下限，分别入档。"
     externalFacts := ["是否在国家重要活动场所周边故意从事与活动性质相违背的行为不听劝阻", "是否在英雄烈士纪念设施保护范围内从事有损环境氛围活动不听劝阻或者侵占、破坏、污损纪念设施", "是否侮辱、诽谤或者以其他方式侵害英雄烈士姓名、肖像、名誉、荣誉损害公共利益", "是否亵渎、否定英雄烈士事迹和精神或者制作、传播美化侵略言论物品扰乱公共秩序", "是否在公共场所或者强制他人穿着、佩戴美化侵略服饰标志不听劝阻造成不良影响", "情节是否较重"] },
   fun majorEvent memorialFacility insultHero denyHero aggressionClothing heavier => tierOutcome (((((majorEvent.or memorialFacility).or insultHero).or denyHero).or aggressionClothing)) heavier ⟨.established, 5, 10, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, 0, 0⟩⟩

theorem article35_established :
    article35.expected .established .established .established .established .established .negated = ⟨.established, 5, 10, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated, 0, 0⟩ ∧
    article35.expected .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated, 0, 0⟩ := by
  decide

theorem article35_gates :
    (article35.expected .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article35.expected .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article35.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article35_characterization (majorEvent : FactStatus) (memorialFacility : FactStatus) (insultHero : FactStatus) (denyHero : FactStatus) (aggressionClothing : FactStatus) (heavier : FactStatus) :
    ((article35.expected majorEvent memorialFacility insultHero denyHero aggressionClothing heavier).status = .established ↔
      (((((majorEvent.or memorialFacility).or insultHero).or denyHero).or aggressionClothing)) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl


theorem article26_ringleader_gate :
    (article26Paragraph2.expected .established .negated).status = .negated ∧
    (article26Paragraph2.expected .undetermined .established).status = .undetermined ∧
    (article26Paragraph2.expected .established .undetermined).status = .undetermined := by
  decide

theorem article28_ban_and_entry_independent :
    (article28Paragraph2Ban.expected .established .negated .established).banMinMonths = 6 ∧
    (article28Paragraph2Ban.expected .established .negated .established).banMaxMonths = 12 ∧
    (article28Paragraph2Ban.expected .established .negated .negated).status = .negated ∧
    (article28Paragraph2Entry.expected .established .negated).firstAncillary = .established ∧
    (article28Paragraph2Entry.expected .undetermined .negated).status = .undetermined := by
  decide

theorem article33_harm_gate :
    (article33.expected .established .negated .negated .negated .negated .negated .negated).status = .negated ∧
    (article33.expected .established .undetermined .undetermined .undetermined .undetermined .established .negated).status = .established := by
  decide

theorem article35_fine_floor_only_in_base_tier :
    (article35.expected .established .negated .negated .negated .negated .negated).fineMinFen = 100000 ∧
    (article35.expected .established .negated .negated .negated .negated .established).fineMinFen = 0 ∧
    (article35.expected .established .negated .negated .negated .negated .established).fineMaxFen = 500000 := by
  decide

theorem article29_single_act_established :
    (article29.expected .established .undetermined .undetermined .negated).status = .established ∧
    (article29.expected .undetermined .undetermined .undetermined .negated).status = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicOrder
