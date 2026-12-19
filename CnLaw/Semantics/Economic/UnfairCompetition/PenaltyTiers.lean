import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反不正当竞争法》第22、23、24、25、26、27、28、29、30、31条 ·
# 民事赔偿倍数与行政罚款档次

2025-10-15 施行（2025年修订），全法共41条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S016，
锚点 lexifina/china-law@8cfb75cfc5）。

本专题只核十条：第22条第3、4款赔偿数额的确定方法、
故意侵犯商业秘密情节严重时一倍以上五倍以下赔偿与
合理开支、实际损失与侵权获利难以确定时五百万元以下
赔偿；第23条混淆行为按违法经营额五万元分档的罚款与
销售者不知道且能证明合法取得并说明提供者时不予行政
处罚；第24条商业贿赂单位与个人罚款；第25条第1款
虚假或者引人误解的商业宣传罚款；第26条侵犯商业秘密
罚款；第27条违法有奖销售罚款；第28条损害商业信誉、
商品声誉罚款；第29条利用网络从事不正当竞争罚款；
第30条平台经营者强制或者变相强制平台内经营者以低于
成本的价格销售商品罚款；第31条滥用自身优势地位逾期
不改正的罚款。

既有登记仅第39条（商业秘密举证责任）不重证；在审专题
第2条经营者定义不触碰。第1至21条行为构成、第25条
第2款发布虚假广告转致《广告法》、第32条轻微违法
不予处罚、第33条信用记录、第34条民事责任优先、
第35条阻碍调查、第36条救济、第37条工作人员责任、
第38条刑事责任、第40条境外行为、第41条施行日期
不在本专题内；施行效力不另设本地日期比较。

金额约定：罚款区间界限、违法经营额、赔偿基数与合理
开支均以整数分计，倍数与金额档次含本数。条文只设
上限而未设下限的，下限记为零，表示条文未规定正的
最低罚款或者赔偿，不表示可以为零而不罚或者不赔。
「可以并处」属裁量事项，本专题只核其罚款或者吊销
营业执照的资格区间或者触发条件，不建模为必然处罚。
情节严重是否成立会改变罚款档次时，情节严重未定使
区间无结果，不以普通档冒充；已有并列触发确立时，
其他并列情形未定不污染结果。区间无结果只表示本条
触发未成立或者尚不能确定，不编码为零罚款，也不
表示行为人不负其他条款的责任。责令停止违法行为、
没收违法商品或者违法所得、消除影响等非金额后果
不在本专题结论内。
-/

namespace CnLaw.Semantics.Economic.UnfairCompetition.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款或者赔偿区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 第22条第3款结果：按实际损失或者侵权获利确定的
赔偿基数加合理开支，以及故意侵犯商业秘密情节严重时
一倍以上五倍以下确定赔偿数额再加合理开支的区间。 -/
@[legal_model] structure DamagesResult where
  basePlusExpensesCents : Option Nat
  punitiveRange : Option FineRange
  deriving DecidableEq, Repr

/-- 附带吊销营业执照结论的罚款结果。吊销结论为三态：
确立表示条文规定的吊销触发或者可以并处吊销的资格
成立，被否定表示该触发不成立，未定表示尚不能确定。 -/
@[legal_model] structure RevocationPenaltyResult where
  fine : Option FineRange
  revokeLicence : FactStatus
  deriving DecidableEq, Repr

/-! ## 第22条第3款：赔偿基数、惩罚性倍数与合理开支 -/

@[legal_model] def article22Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat → DamagesResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 22, "3"⟩,
        "因不正当竞争行为受到损害的经营者的赔偿数额，按照其因被侵权所受到的实际损失或者侵权人因侵权所获得的利益确定。经营者故意实施侵犯商业秘密行为，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额还应当包括经营者为制止侵权行为所支付的合理开支。"⟩
     methods := [.literal]
     conclusion := "不正当竞争损害确立时，赔偿基数加合理开支为已确定的基数与合理开支之和；故意侵犯商业秘密且情节严重均确立时，赔偿区间为基数一倍加合理开支至基数五倍加合理开支。"
     scopeNote := "只核第22条第3款赔偿数额的确定方法、惩罚性倍数区间与合理开支计入；实际损失与侵权获利二者择一确定的基数由外部事实给出，本模型不替法院选择；可以确定属裁量，只核区间资格。"
     externalFacts := ["是否因不正当竞争行为受到损害",
       "是否故意实施侵犯商业秘密行为",
       "是否属于本法第二十二条第三款所称情节严重",
       "按照实际损失或者侵权人因侵权所获得的利益确定的赔偿基数（整数分）",
       "为制止侵权行为所支付的合理开支（整数分）"] },
   fun harm intentional serious baseCents expensesCents =>
     { basePlusExpensesCents :=
         match harm with
         | .established => some (baseCents + expensesCents)
         | _ => none
       punitiveRange :=
         match harm.and (intentional.and serious) with
         | .established =>
             some ⟨baseCents + expensesCents, 5 * baseCents + expensesCents⟩
         | _ => none }⟩


theorem article22Paragraph3_established (baseCents expensesCents : Nat) :
    article22Paragraph3.expected .established .established .established
        baseCents expensesCents =
      { basePlusExpensesCents := some (baseCents + expensesCents)
        punitiveRange :=
          some ⟨baseCents + expensesCents, 5 * baseCents + expensesCents⟩ } :=
  rfl

theorem article22Paragraph3_punitive_gates
    (baseCents expensesCents : Nat) :
    (article22Paragraph3.expected .established .negated .undetermined
        baseCents expensesCents).punitiveRange = none ∧
      (article22Paragraph3.expected .established .negated .undetermined
        baseCents expensesCents).basePlusExpensesCents =
        some (baseCents + expensesCents) ∧
      (article22Paragraph3.expected .established .undetermined .established
        baseCents expensesCents).punitiveRange = none ∧
      (article22Paragraph3.expected .negated .established .established
        baseCents expensesCents).basePlusExpensesCents = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article22Paragraph3_range_width (baseCents expensesCents : Nat)
    (range : FineRange)
    (h : (article22Paragraph3.expected .established .established
      .established baseCents expensesCents).punitiveRange = some range) :
    range.floorCents ≤ range.ceilingCents ∧
      range.ceilingCents - range.floorCents = 4 * baseCents := by
  simp only [article22Paragraph3] at h
  cases h
  dsimp only
  omega

theorem article22Paragraph3_zero_base (expensesCents : Nat) :
    (article22Paragraph3.expected .established .established .established
        0 expensesCents).punitiveRange =
      some ⟨expensesCents, expensesCents⟩ := by
  simp [article22Paragraph3, FactStatus.and]

/-! ## 第22条第4款：损失与获利难以确定时五百万元以下赔偿 -/

@[legal_model] def article22Paragraph4 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 22, "4"⟩,
        "经营者违反本法第七条、第十条规定，权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益难以确定的，由人民法院根据侵权行为的情节判决给予权利人五百万元以下的赔偿。"⟩
     methods := [.literal]
     conclusion := "违反第七条或者第十条任一确立，且实际损失与侵权获利难以确定确立时，赔偿区间上限为五百万元，条文未设正的下限。"
     scopeNote := "只核第22条第4款五百万元以下赔偿的触发与上限；人民法院根据侵权情节在区间内确定数额属裁量；难以确定被否定时回到第3款确定方法，本条区间无结果。"
     externalFacts := ["是否违反本法第七条规定",
       "是否违反本法第十条规定",
       "权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益是否难以确定"] },
   fun violation7 violation10 difficult =>
     match (violation7.or violation10).and difficult with
     | .established => some ⟨0, 500000000⟩
     | _ => none⟩


theorem article22Paragraph4_each_violation_independent :
    article22Paragraph4.expected .established .undetermined .established =
        some ⟨0, 500000000⟩ ∧
      article22Paragraph4.expected .undetermined .established .established =
        some ⟨0, 500000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article22Paragraph4_gates :
    article22Paragraph4.expected .established .established .negated =
        none ∧
      article22Paragraph4.expected .established .established .undetermined =
        none ∧
      article22Paragraph4.expected .negated .negated .established = none ∧
      article22Paragraph4.expected .undetermined .negated .established =
        none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article22Paragraph4_ceiling_is_five_million_yuan
    (range : FineRange)
    (h : article22Paragraph4.expected .established .negated .established =
      some range) :
    range.ceilingCents = 500 * 1000000 ∧ range.floorCents = 0 := by
  simp only [article22Paragraph4] at h
  cases h
  exact ⟨rfl, rfl⟩

/-! ## 第23条第1款：混淆行为按违法经营额分档罚款 -/

@[legal_model] def article23Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → RevocationPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 23, "1"⟩,
        "经营者违反本法第七条规定实施混淆行为或者帮助他人实施混淆行为的，由监督检查部门责令停止违法行为，没收违法商品。违法经营额五万元以上的，可以并处违法经营额五倍以下的罚款；没有违法经营额或者违法经营额不足五万元的，可以并处二十五万元以下的罚款；情节严重的，并处吊销营业执照。"⟩
     methods := [.literal]
     conclusion := "实施混淆行为或者帮助他人实施混淆行为任一确立时，违法经营额五万元以上罚款上限为违法经营额五倍，没有违法经营额或者不足五万元上限为二十五万元；情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第23条第1款罚款上限分档与吊销营业执照触发；责令停止违法行为、没收违法商品不在本结论内；可以并处罚款属裁量，只核上限资格；没有违法经营额以无金额表示，不与经营额为零混同。"
     externalFacts := ["是否违反本法第七条规定实施混淆行为",
       "是否帮助他人实施混淆行为",
       "是否属于本法第二十三条第一款所称情节严重",
       "违法经营额（整数分；没有违法经营额时无金额）"] },
   fun confusion helping serious operatingAmountCents =>
     let violation := confusion.or helping
     { fine :=
         match violation with
         | .established =>
             some ⟨0,
               match operatingAmountCents with
               | some amount =>
                   if 5000000 ≤ amount then 5 * amount else 25000000
               | none => 25000000⟩
         | _ => none
       revokeLicence := violation.and serious }⟩


theorem article23Paragraph1_each_conduct_independent
    (amountCents : Nat) :
    (article23Paragraph1.expected .established .undetermined .negated
        (some amountCents)).fine =
        (article23Paragraph1.expected .undetermined .established .negated
          (some amountCents)).fine ∧
      (article23Paragraph1.expected .negated .negated .established
        (some amountCents)).fine = none ∧
      (article23Paragraph1.expected .undetermined .negated .established
        (some amountCents)).fine = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article23Paragraph1_threshold_meets :
    (article23Paragraph1.expected .established .negated .negated
        (some 5000000)).fine = some ⟨0, 25000000⟩ ∧
      (article23Paragraph1.expected .established .negated .negated
        (some 4999999)).fine = some ⟨0, 25000000⟩ ∧
      (article23Paragraph1.expected .established .negated .negated
        none).fine = some ⟨0, 25000000⟩ ∧
      (article23Paragraph1.expected .established .negated .negated
        (some 5000001)).fine = some ⟨0, 25000005⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article23Paragraph1_below_threshold_ceiling_exceeds_fivefold
    (amountCents : Nat) (h : amountCents < 5000000)
    (range : FineRange)
    (hrange : (article23Paragraph1.expected .established .negated .negated
      (some amountCents)).fine = some range) :
    5 * amountCents < range.ceilingCents ∨ amountCents = 4999999 ∧
      range.ceilingCents = 25000000 := by
  simp only [article23Paragraph1] at hrange
  simp only [show ¬ 5000000 ≤ amountCents by omega, ↓reduceIte] at hrange
  cases hrange
  dsimp only
  omega

theorem article23Paragraph1_serious_revokes (amountCents : Nat) :
    (article23Paragraph1.expected .established .negated .established
        (some amountCents)).revokeLicence = .established ∧
      (article23Paragraph1.expected .established .negated .undetermined
        (some amountCents)).revokeLicence = .undetermined ∧
      (article23Paragraph1.expected .negated .negated .established
        (some amountCents)).revokeLicence = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第23条第2款：销售者不知道且能证明合法取得并说明提供者 -/

@[legal_model] def article23Paragraph2Exemption :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 23, "2"⟩,
        "销售本法第七条规定的违法商品的，依照前款规定予以处罚；销售者不知道其销售的商品属于违法商品，能证明该商品是自己合法取得并说明提供者的，由监督检查部门责令停止销售，不予行政处罚。"⟩
     methods := [.literal]
     conclusion := "销售第七条规定的违法商品、销售者不知道其销售的商品属于违法商品、能证明该商品是自己合法取得、说明提供者四项均确立时，不予行政处罚成立。"
     scopeNote := "只核第23条第2款不予行政处罚的四项合取条件；任一项被否定时本款免罚不成立，不表示必然按前款处罚，处罚仍须前款触发；责令停止销售不在本结论内。"
     externalFacts := ["是否销售本法第七条规定的违法商品",
       "销售者是否不知道其销售的商品属于违法商品",
       "销售者是否能证明该商品是自己合法取得",
       "销售者是否说明提供者"] },
   fun sells unknown lawfulProof provider =>
     ((sells.and unknown).and lawfulProof).and provider⟩


theorem article23Paragraph2Exemption_all_established :
    article23Paragraph2Exemption.expected .established .established
        .established .established = .established := rfl

theorem article23Paragraph2Exemption_each_negated_blocks :
    article23Paragraph2Exemption.expected .negated .undetermined
        .undetermined .undetermined = .negated ∧
      article23Paragraph2Exemption.expected .established .negated
        .undetermined .undetermined = .negated ∧
      article23Paragraph2Exemption.expected .established .established
        .negated .undetermined = .negated ∧
      article23Paragraph2Exemption.expected .established .established
        .established .negated = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article23Paragraph2Exemption_undetermined_propagates :
    article23Paragraph2Exemption.expected .established .undetermined
        .established .established = .undetermined ∧
      article23Paragraph2Exemption.expected .established .established
        .undetermined .established = .undetermined ∧
      article23Paragraph2Exemption.expected .established .established
        .established .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第24条第1款 -/

@[legal_model] def article24Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RevocationPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 24, "1"⟩,
        "有关单位违反本法第八条规定贿赂他人或者收受贿赂的，由监督检查部门没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款，可以并处吊销营业执照。"⟩
     methods := [.literal]
     conclusion := "有关单位贿赂他人或者收受贿赂任一确立时，普通档罚款十万元至一百万元，情节严重档一百万元至五百万元且可以并处吊销营业执照的资格成立。"
     scopeNote := "只核第24条第1款单位罚款两档与可以并处吊销营业执照的资格；没收违法所得不在本结论内；情节严重未定时档次不能确定，区间无结果。"
     externalFacts := ["有关单位是否违反本法第八条规定贿赂他人",
       "有关单位是否违反本法第八条规定收受贿赂",
       "是否属于本法第二十四条第一款所称情节严重"] },
   fun bribing receiving serious =>
     let violation := bribing.or receiving
     { fine :=
         match violation with
         | .established =>
             match serious with
             | .negated => some ⟨10000000, 100000000⟩
             | .established => some ⟨100000000, 500000000⟩
             | .undetermined => none
         | _ => none
       revokeLicence := violation.and serious }⟩

theorem article24Paragraph1_tiers :
    (article24Paragraph1.expected .established .undetermined .negated).fine =
        some ⟨10000000, 100000000⟩ ∧
      (article24Paragraph1.expected .undetermined .established
        .established).fine = some ⟨100000000, 500000000⟩ ∧
      (article24Paragraph1.expected .undetermined .established
        .established).revokeLicence = .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article24Paragraph1_gates :
    (article24Paragraph1.expected .established .negated .undetermined).fine =
        none ∧
      (article24Paragraph1.expected .negated .negated .established).fine =
        none ∧
      (article24Paragraph1.expected .undetermined .negated .negated).fine =
        none ∧
      (article24Paragraph1.expected .established .negated .negated).revokeLicence =
        .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article24Paragraph1_tiers_meet_at_one_million :
    (100000000 : Nat) = 100000000 ∧
      (article24Paragraph1.expected .established .negated .negated).fine =
        some ⟨10000000, 100000000⟩ ∧
      (article24Paragraph1.expected .established .negated .established).fine =
        some ⟨100000000, 500000000⟩ := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第24条第2款 -/

@[legal_model] def article24Paragraph2 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 24, "2"⟩,
        "经营者的法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任，以及有关个人收受贿赂的，由监督检查部门没收违法所得，处一百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任，或者有关个人收受贿赂，任一确立时罚款上限为一百万元，条文未设正的下限。"
     scopeNote := "只核第24条第2款个人罚款上限；没收违法所得不在本结论内；两类个人责任并列独立入参。"
     externalFacts := ["经营者的法定代表人、主要负责人和直接责任人员是否对实施贿赂负有个人责任",
       "有关个人是否收受贿赂"] },
   fun personalResponsibility receiving =>
     match personalResponsibility.or receiving with
     | .established => some ⟨0, 100000000⟩
     | _ => none⟩

theorem article24Paragraph2_each_independent :
    article24Paragraph2.expected .established .undetermined =
        some ⟨0, 100000000⟩ ∧
      article24Paragraph2.expected .undetermined .established =
        some ⟨0, 100000000⟩ ∧
      article24Paragraph2.expected .negated .negated = none ∧
      article24Paragraph2.expected .undetermined .negated = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article24Paragraph2_ceiling_matches_unit_normal_ceiling :
    article24Paragraph2.expected .established .negated =
        some ⟨0, 100000000⟩ ∧
      (article24Paragraph1.expected .established .negated .negated).fine =
        some ⟨10000000, 100000000⟩ := by
  exact ⟨rfl, rfl⟩


/-! ## 第25条 -/

@[legal_model] def article25Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → RevocationPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 25, "1"⟩,
        "经营者违反本法第九条规定对其商品作虚假或者引人误解的商业宣传，或者通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传的，由监督检查部门责令停止违法行为，处一百万元以下的罚款；情节严重的，处一百万元以上二百万元以下的罚款，可以并处吊销营业执照。"⟩
     methods := [.literal]
     conclusion := "对其商品作虚假或者引人误解的商业宣传，或者帮助其他经营者进行虚假或者引人误解的商业宣传，任一确立时普通档罚款上限一百万元，情节严重档一百万元至二百万元且可以并处吊销营业执照的资格成立。"
     scopeNote := "只核第25条第1款罚款两档与可以并处吊销营业执照的资格；责令停止违法行为不在本结论内；发布虚假广告转致广告法的第2款不在本专题内；情节严重未定时区间无结果。"
     externalFacts := ["经营者是否违反本法第九条规定对其商品作虚假或者引人误解的商业宣传",
       "经营者是否通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传",
       "是否属于本法第二十五条第一款所称情节严重"] },
   fun c0 c1 serious =>
     let violation := (c0.or c1)
     { fine :=
         match violation with
         | .established =>
             match serious with
             | .negated => some ⟨0, 100000000⟩
             | .established => some ⟨100000000, 200000000⟩
             | .undetermined => none
         | _ => none
       revokeLicence := violation.and serious }⟩

theorem article25Paragraph1_tiers :
    (article25Paragraph1.expected .established .undetermined .negated).fine =
        some ⟨0, 100000000⟩ ∧
      (article25Paragraph1.expected .established .undetermined .established).fine =
        some ⟨100000000, 200000000⟩ ∧
      (article25Paragraph1.expected .established .undetermined .established).revokeLicence =
        .established ∧
      (article25Paragraph1.expected .established .undetermined .undetermined).fine = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article25Paragraph1_gates :
    (article25Paragraph1.expected .negated .negated .negated).fine = none ∧
      (article25Paragraph1.expected .undetermined .negated .negated).fine =
        none := by
  exact ⟨rfl, rfl⟩

theorem article25Paragraph1_tiers_meet :
    (article25Paragraph1.expected .established .undetermined .negated).fine =
        some ⟨0, 100000000⟩ ∧
      (article25Paragraph1.expected .established .undetermined .established).fine =
        some ⟨100000000, 200000000⟩ ∧
      (100000000 : Nat) = 100000000 := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第26条 -/

@[legal_model] def article26 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 26, "1"⟩,
        "经营者以及其他自然人、法人和非法人组织违反本法第十条规定侵犯商业秘密的，由监督检查部门责令停止违法行为，没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反第十条规定侵犯商业秘密确立时，普通档罚款十万元至一百万元，情节严重档一百万元至五百万元。"
     scopeNote := "只核第26条罚款两档；责令停止违法行为、没收违法所得不在本结论内；主体包括经营者以及其他自然人、法人和非法人组织，主体类别不另设门控；情节严重未定时区间无结果。"
     externalFacts := ["是否违反本法第十条规定侵犯商业秘密",
       "是否属于本法第二十六条所称情节严重"] },
   fun c0 serious =>
     match c0 with
     | .established =>
         match serious with
         | .negated => some ⟨10000000, 100000000⟩
         | .established => some ⟨100000000, 500000000⟩
         | .undetermined => none
     | _ => none⟩

theorem article26_tiers :
    article26.expected .established .negated =
        some ⟨10000000, 100000000⟩ ∧
      article26.expected .established .established =
        some ⟨100000000, 500000000⟩ ∧
      article26.expected .established .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article26_gates :
    article26.expected .negated .negated = none ∧
      article26.expected .undetermined .negated =
        none := by
  exact ⟨rfl, rfl⟩

theorem article26_tiers_meet :
    article26.expected .established .negated =
        some ⟨10000000, 100000000⟩ ∧
      article26.expected .established .established =
        some ⟨100000000, 500000000⟩ ∧
      (100000000 : Nat) = 100000000 := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第27条 -/

@[legal_model] def article27 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 27, "1"⟩,
        "经营者违反本法第十一条规定进行有奖销售的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反第十一条规定进行有奖销售确立时，罚款五万元至五十万元。"
     scopeNote := "只核第27条罚款区间；责令停止违法行为不在本结论内；有奖销售是否违反第十一条属外部事实。"
     externalFacts := ["经营者是否违反本法第十一条规定进行有奖销售"] },
   fun violation =>
     match violation with
     | .established => some ⟨5000000, 50000000⟩
     | _ => none⟩

theorem article27_established_and_gates :
    article27.expected .established = some ⟨5000000, 50000000⟩ ∧
      article27.expected .negated = none ∧
      article27.expected .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article27_floor_le_ceiling (range : FineRange)
    (h : article27.expected .established = some range) :
    range.floorCents ≤ range.ceilingCents ∧
      range.ceilingCents = 10 * range.floorCents := by
  simp only [article27] at h
  cases h
  exact ⟨by decide, rfl⟩


/-! ## 第28条 -/

@[legal_model] def article28 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 28, "1"⟩,
        "经营者违反本法第十二条规定损害其他经营者商业信誉、商品声誉的，由监督检查部门责令停止违法行为、消除影响，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反第十二条规定损害其他经营者商业信誉、商品声誉确立时，普通档罚款十万元至一百万元，情节严重档一百万元至五百万元。"
     scopeNote := "只核第28条罚款两档；责令停止违法行为、消除影响不在本结论内；情节严重未定时区间无结果。"
     externalFacts := ["经营者是否违反本法第十二条规定损害其他经营者商业信誉、商品声誉",
       "是否属于本法第二十八条所称情节严重"] },
   fun c0 serious =>
     match c0 with
     | .established =>
         match serious with
         | .negated => some ⟨10000000, 100000000⟩
         | .established => some ⟨100000000, 500000000⟩
         | .undetermined => none
     | _ => none⟩

theorem article28_tiers :
    article28.expected .established .negated =
        some ⟨10000000, 100000000⟩ ∧
      article28.expected .established .established =
        some ⟨100000000, 500000000⟩ ∧
      article28.expected .established .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article28_gates :
    article28.expected .negated .negated = none ∧
      article28.expected .undetermined .negated =
        none := by
  exact ⟨rfl, rfl⟩

theorem article28_tiers_meet :
    article28.expected .established .negated =
        some ⟨10000000, 100000000⟩ ∧
      article28.expected .established .established =
        some ⟨100000000, 500000000⟩ ∧
      (100000000 : Nat) = 100000000 := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第29条：利用网络从事不正当竞争 -/

@[legal_model] def article29 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 29, "1"⟩,
        "经营者违反本法第十三条第二款、第三款、第四款规定利用网络从事不正当竞争的，由监督检查部门责令停止违法行为，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "违反第十三条第二款、第三款或者第四款任一确立时，普通档罚款十万元至一百万元，情节严重档一百万元至五百万元。"
     scopeNote := "只核第29条罚款两档；责令停止违法行为不在本结论内；第十三条第二、三、四款三类违反并列独立入参；情节严重未定时区间无结果。"
     externalFacts := ["经营者是否违反本法第十三条第二款规定利用网络从事不正当竞争",
       "经营者是否违反本法第十三条第三款规定利用网络从事不正当竞争",
       "经营者是否违反本法第十三条第四款规定利用网络从事不正当竞争",
       "是否属于本法第二十九条所称情节严重"] },
   fun paragraph2 paragraph3 paragraph4 serious =>
     match (paragraph2.or paragraph3).or paragraph4 with
     | .established =>
         match serious with
         | .negated => some ⟨10000000, 100000000⟩
         | .established => some ⟨100000000, 500000000⟩
         | .undetermined => none
     | _ => none⟩


theorem article29_each_paragraph_independent :
    article29.expected .established .undetermined .undetermined .negated =
        some ⟨10000000, 100000000⟩ ∧
      article29.expected .undetermined .established .undetermined .negated =
        some ⟨10000000, 100000000⟩ ∧
      article29.expected .undetermined .undetermined .established .negated =
        some ⟨10000000, 100000000⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article29_serious_and_gates :
    article29.expected .established .negated .negated .established =
        some ⟨100000000, 500000000⟩ ∧
      article29.expected .established .negated .negated .undetermined =
        none ∧
      article29.expected .negated .negated .negated .established = none ∧
      article29.expected .undetermined .negated .negated .negated = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article29_tiers_meet :
    article29.expected .established .negated .negated .negated =
        some ⟨10000000, 100000000⟩ ∧
      article29.expected .established .negated .negated .established =
        some ⟨100000000, 500000000⟩ ∧
      (100000000 : Nat) = 100000000 := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第30条 -/

@[legal_model] def article30 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 30, "1"⟩,
        "平台经营者违反本法第十四条规定强制或者变相强制平台内经营者以低于成本的价格销售商品的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "平台经营者强制或者变相强制平台内经营者以低于成本的价格销售商品，任一确立时普通档罚款五万元至五十万元，情节严重档五十万元至二百万元。"
     scopeNote := "只核第30条罚款两档；责令停止违法行为不在本结论内；强制与变相强制并列独立入参，低于成本的价格认定属外部事实；情节严重未定时区间无结果。"
     externalFacts := ["平台经营者是否违反本法第十四条规定强制平台内经营者以低于成本的价格销售商品",
       "平台经营者是否违反本法第十四条规定变相强制平台内经营者以低于成本的价格销售商品",
       "是否属于本法第三十条所称情节严重"] },
   fun c0 c1 serious =>
     match (c0.or c1) with
     | .established =>
         match serious with
         | .negated => some ⟨5000000, 50000000⟩
         | .established => some ⟨50000000, 200000000⟩
         | .undetermined => none
     | _ => none⟩

theorem article30_tiers :
    article30.expected .established .undetermined .negated =
        some ⟨5000000, 50000000⟩ ∧
      article30.expected .established .undetermined .established =
        some ⟨50000000, 200000000⟩ ∧
      article30.expected .established .undetermined .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article30_gates :
    article30.expected .negated .negated .negated = none ∧
      article30.expected .undetermined .negated .negated =
        none := by
  exact ⟨rfl, rfl⟩

theorem article30_tiers_meet :
    article30.expected .established .undetermined .negated =
        some ⟨5000000, 50000000⟩ ∧
      article30.expected .established .undetermined .established =
        some ⟨50000000, 200000000⟩ ∧
      (50000000 : Nat) = 50000000 := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## 第31条：滥用自身优势地位逾期不改正 -/

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 31, "1"⟩,
        "经营者违反本法第十五条规定滥用自身优势地位的，由省级以上人民政府监督检查部门责令限期改正，逾期不改正的，处一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "滥用自身优势地位且逾期不改正均确立时，普通档罚款上限一百万元，情节严重档一百万元至五百万元。"
     scopeNote := "只核第31条罚款两档；责令限期改正不在本结论内；情节严重档是否仍以逾期不改正为前提条文表述待法学复核，本模型按逾期不改正为两档共同前提建模；情节严重未定时区间无结果。"
     externalFacts := ["经营者是否违反本法第十五条规定滥用自身优势地位",
       "是否逾期不改正",
       "是否属于本法第三十一条所称情节严重"] },
   fun abuse overdue serious =>
     match abuse.and overdue with
     | .established =>
         match serious with
         | .negated => some ⟨0, 100000000⟩
         | .established => some ⟨100000000, 500000000⟩
         | .undetermined => none
     | _ => none⟩


theorem article31_tiers :
    article31.expected .established .established .negated =
        some ⟨0, 100000000⟩ ∧
      article31.expected .established .established .established =
        some ⟨100000000, 500000000⟩ ∧
      article31.expected .established .established .undetermined = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article31_overdue_gate :
    article31.expected .established .negated .established = none ∧
      article31.expected .established .undetermined .established = none ∧
      article31.expected .negated .established .established = none ∧
      article31.expected .undetermined .established .negated = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article31_tiers_meet :
    article31.expected .established .established .negated =
        some ⟨0, 100000000⟩ ∧
      article31.expected .established .established .established =
        some ⟨100000000, 500000000⟩ ∧
      (100000000 : Nat) = 100000000 := by
  exact ⟨rfl, rfl, rfl⟩
