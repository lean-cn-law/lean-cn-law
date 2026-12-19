import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国产品质量法》第49、50、51、52、53、55、56、57、61、63、64、72条 ·
禁止生产销售的罚款档次、从轻减轻资格与民事赔偿优先

2018-12-29 第三次修正并施行，全法共74条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S013，
锚点 lexifina/china-law@8cfb75cfc5）。

本专题只核十二条：第49条生产、销售不符合保障人体健康和
人身、财产安全的国家标准、行业标准的产品；第50条掺杂、
掺假，以假充真，以次充好，或者以不合格产品冒充合格产品；
第51条生产国家明令淘汰的产品或者销售国家明令淘汰并停止
销售的产品；第52条销售失效、变质的产品；第53条伪造产品
产地，伪造或者冒用他人厂名、厂址，伪造或者冒用认证标志
等质量标志；第55条销售者从轻或者减轻处罚的资格条件；
第56条拒绝接受依法进行的产品质量监督检查的梯度后果；
第57条第1款产品质量检验机构、认证机构伪造检验结果或者
出具虚假证明的单位与个人罚款；第61条为禁止生产、销售的
产品提供运输、保管、仓储等便利条件或者为以假充真的产品
提供制假生产技术；第63条隐匿、转移、变卖、损毁被查封、
扣押的物品；第64条财产不足以同时支付民事赔偿责任和罚款、
罚金时先承担民事赔偿责任；第72条货值金额的计算基准。

既有登记第15、26、27、28、33、36、40、41、42、43、45、
54条不重证。第54条产品标识罚款、第57条第2、3款赔偿与
连带责任、第58条社会团体与社会中介机构连带责任、第59条
广告虚假宣传转致、第60、62条没收与服务业经营者使用、
第65至71条工作人员与机关责任、第73、74条不在本专题内；
施行效力不另设本地日期比较。

金额约定：罚款区间界限、货值金额与违法所得、违法收入均
以整数分计，倍数档含本数。「货值金额百分之五十以上」的
下限取不低于货值金额百分之五十的最小整数分，即货值金额
为奇数分时下限向上取整到整数分；条文只说「等值以下」
「二倍以下」而未设下限的，下限记为零，表示条文未规定
正的最低罚款，不表示罚款可以为零而不罚。事实未定时按
强克莱尼三值语义传播：未定只在可能影响结论时使罚款区间
无结果，已有并列触发确立或者已有合取项被否定时不污染
结果。罚款区间无结果只表示本条触发未成立或者尚不能
确定，不编码为零罚款，也不表示行为人不负其他条款的
责任。「可以从轻或者减轻处罚」属裁量事项，本专题只核
其资格条件成立与否，不建模为必然减轻，也不给出减轻后
的金额。责令停止生产、销售，没收违法生产、销售的产品，
责令改正等非金额后果不在本专题结论内；构成犯罪依法追究
刑事责任不在本专题内。
-/

namespace CnLaw.Semantics.Economic.ProductQuality.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 第49至53条共同结果：罚款区间、没收违法所得触发与
情节严重吊销营业执照触发。 -/
@[legal_model] structure GoodsPenaltyResult where
  fine : Option FineRange
  confiscateGains : FactStatus
  revokeLicence : FactStatus
  deriving DecidableEq, Repr

/-! ## 第49条：不符合安全标准的产品 -/

/-- 第49条：生产、销售不符合保障人体健康和人身、财产
安全的国家标准、行业标准的产品的，并处违法生产、销售
产品货值金额等值以上三倍以下的罚款；有违法所得的，并处
没收违法所得；情节严重的，吊销营业执照。 -/
@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat →
      GoodsPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 49, "1"⟩,
        "生产、销售不符合保障人体健康和人身、财产安全的国家标准、行业标准的产品的，责令停止生产、销售，没收违法生产、销售的产品，并处违法生产、销售产品（包括已售出和未售出的产品，下同）货值金额等值以上三倍以下的罚款；有违法所得的，并处没收违法所得；情节严重的，吊销营业执照；构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "生产、销售不符合保障人体健康和人身、财产安全的国家标准、行业标准的产品确立时，罚款为货值金额等值至三倍；有违法所得确立时没收违法所得成立，情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第49条罚款幅度、没收违法所得与吊销营业执照触发；责令停止生产、销售、没收违法产品与刑事责任不在本结论内；不符合标准、违法所得与情节严重认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否生产、销售不符合保障人体健康和人身、财产安全的国家标准、行业标准的产品",
       "是否有违法所得",
       "是否属于本法第四十九条所称情节严重",
       "违法生产、销售产品货值金额（整数分，按本法第七十二条核定）"] },
   fun violation hasGains serious goodsValueCents =>
     { fine :=
         match violation with
         | .established => some ⟨goodsValueCents, 3 * goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains
       revokeLicence := violation.and serious }⟩

theorem article49_established (goodsValueCents : Nat) :
    article49.expected .established .established .established
        goodsValueCents =
      { fine := some ⟨goodsValueCents, 3 * goodsValueCents⟩
        confiscateGains := .established
        revokeLicence := .established } := rfl

theorem article49_gates_independent (goodsValueCents : Nat) :
    (article49.expected .established .negated .undetermined
        goodsValueCents).confiscateGains = .negated ∧
      (article49.expected .established .negated .undetermined
        goodsValueCents).revokeLicence = .undetermined ∧
      (article49.expected .established .undetermined .negated
        goodsValueCents).fine =
        some ⟨goodsValueCents, 3 * goodsValueCents⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article49_negated_undetermined (goodsValueCents : Nat) :
    article49.expected .negated .established .established
        goodsValueCents =
        { fine := none
          confiscateGains := .negated
          revokeLicence := .negated } ∧
      (article49.expected .undetermined .established .established
        goodsValueCents).fine = none ∧
      (article49.expected .undetermined .established .established
        goodsValueCents).confiscateGains = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem article49_floor_le_ceiling (goodsValueCents : Nat)
    (range : FineRange)
    (h : (article49.expected .established .negated .negated
      goodsValueCents).fine = some range) :
    range.floorCents ≤ range.ceilingCents := by
  simp only [article49] at h
  cases h
  dsimp only
  omega

/-! ## 第50条：掺杂掺假、以假充真、以次充好、以不合格冒充合格 -/

/-- 第50条：在产品中掺杂、掺假，以假充真，以次充好，
或者以不合格产品冒充合格产品的，并处违法生产、销售产品
货值金额百分之五十以上三倍以下的罚款；有违法所得的，
并处没收违法所得；情节严重的，吊销营业执照。四类行为
并列独立入参。下限为不低于货值金额百分之五十的最小
整数分。 -/
@[legal_model] def article50 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → Nat → GoodsPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 50, "1"⟩,
        "在产品中掺杂、掺假，以假充真，以次充好，或者以不合格产品冒充合格产品的，责令停止生产、销售，没收违法生产、销售的产品，并处违法生产、销售产品货值金额百分之五十以上三倍以下的罚款；有违法所得的，并处没收违法所得；情节严重的，吊销营业执照；构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "掺杂掺假、以假充真、以次充好、以不合格产品冒充合格产品任一确立时，罚款下限为不低于货值金额百分之五十的最小整数分，上限为货值金额三倍；有违法所得确立时没收违法所得成立，情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第50条罚款幅度、没收违法所得与吊销营业执照触发；责令停止生产、销售、没收违法产品与刑事责任不在本结论内；四类行为、违法所得与情节严重认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否在产品中掺杂、掺假",
       "是否以假充真", "是否以次充好",
       "是否以不合格产品冒充合格产品",
       "是否有违法所得",
       "是否属于本法第五十条所称情节严重",
       "违法生产、销售产品货值金额（整数分，按本法第七十二条核定）"] },
   fun adulterate fake inferior unqualified hasGains serious
       goodsValueCents =>
     let violation := ((adulterate.or fake).or inferior).or unqualified
     { fine :=
         match violation with
         | .established =>
             some ⟨(goodsValueCents + 1) / 2, 3 * goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains
       revokeLicence := violation.and serious }⟩

theorem article50_each_conduct_independent (goodsValueCents : Nat) :
    (article50.expected .established .undetermined .undetermined
        .undetermined .negated .negated goodsValueCents).fine =
        some ⟨(goodsValueCents + 1) / 2, 3 * goodsValueCents⟩ ∧
      (article50.expected .undetermined .established .undetermined
        .undetermined .negated .negated goodsValueCents).fine =
        some ⟨(goodsValueCents + 1) / 2, 3 * goodsValueCents⟩ ∧
      (article50.expected .undetermined .undetermined .established
        .undetermined .negated .negated goodsValueCents).fine =
        some ⟨(goodsValueCents + 1) / 2, 3 * goodsValueCents⟩ ∧
      (article50.expected .undetermined .undetermined .undetermined
        .established .negated .negated goodsValueCents).fine =
        some ⟨(goodsValueCents + 1) / 2, 3 * goodsValueCents⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article50_negated_undetermined (goodsValueCents : Nat) :
    (article50.expected .negated .negated .negated .negated
        .established .established goodsValueCents).fine = none ∧
      (article50.expected .negated .negated .negated .negated
        .established .established goodsValueCents).confiscateGains =
        .negated ∧
      (article50.expected .undetermined .negated .negated .negated
        .established .negated goodsValueCents).fine = none ∧
      (article50.expected .undetermined .negated .negated .negated
        .established .negated goodsValueCents).confiscateGains =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 百分之五十下限的整数分刻画：下限的二倍不低于货值
金额，且下限减一分的二倍低于货值金额（货值金额为正时），
即下限是不低于货值金额百分之五十的最小整数分。 -/
theorem article50_floor_is_least_half (goodsValueCents : Nat)
    (h : 0 < goodsValueCents) (range : FineRange)
    (hrange : (article50.expected .established .negated .negated .negated
      .negated .negated goodsValueCents).fine = some range) :
    goodsValueCents ≤ 2 * range.floorCents ∧
      2 * (range.floorCents - 1) < goodsValueCents := by
  simp only [article50] at hrange
  cases hrange
  dsimp only
  omega

theorem article50_odd_cent_boundary :
    (article50.expected .established .negated .negated .negated
        .negated .negated 101).fine = some ⟨51, 303⟩ ∧
      (article50.expected .established .negated .negated .negated
        .negated .negated 100).fine = some ⟨50, 300⟩ := by
  exact ⟨rfl, rfl⟩

theorem article50_floor_le_ceiling (goodsValueCents : Nat)
    (range : FineRange)
    (h : (article50.expected .established .negated .negated .negated
      .negated .negated goodsValueCents).fine = some range) :
    range.floorCents ≤ range.ceilingCents := by
  simp only [article50] at h
  cases h
  dsimp only
  omega

theorem article50_ceiling_matches_article49 (goodsValueCents : Nat) :
    (article50.expected .established .negated .negated .negated
        .negated .negated goodsValueCents).fine.map
        FineRange.ceilingCents =
      (article49.expected .established .negated .negated
        goodsValueCents).fine.map FineRange.ceilingCents ∧
      (goodsValueCents + 1) / 2 ≤ goodsValueCents := by
  constructor
  · rfl
  · omega

/-! ## 第51条：国家明令淘汰的产品 -/

/-- 第51条：生产国家明令淘汰的产品的，销售国家明令淘汰
并停止销售的产品的，并处违法生产、销售产品货值金额等值
以下的罚款；有违法所得的，并处没收违法所得；情节严重的，
吊销营业执照。生产与销售两类行为并列独立入参，条文未设
罚款下限。 -/
@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Nat → GoodsPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 51, "1"⟩,
        "生产国家明令淘汰的产品的，销售国家明令淘汰并停止销售的产品的，责令停止生产、销售，没收违法生产、销售的产品，并处违法生产、销售产品货值金额等值以下的罚款；有违法所得的，并处没收违法所得；情节严重的，吊销营业执照"⟩
     methods := [.literal]
     conclusion := "生产国家明令淘汰的产品或者销售国家明令淘汰并停止销售的产品任一确立时，罚款上限为货值金额等值，条文未设正的下限；有违法所得确立时没收违法所得成立，情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第51条罚款上限、没收违法所得与吊销营业执照触发；责令停止生产、销售与没收违法产品不在本结论内；淘汰目录、停止销售状态、违法所得与情节严重认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否生产国家明令淘汰的产品",
       "是否销售国家明令淘汰并停止销售的产品",
       "是否有违法所得",
       "是否属于本法第五十一条所称情节严重",
       "违法生产、销售产品货值金额（整数分，按本法第七十二条核定）"] },
   fun produce sell hasGains serious goodsValueCents =>
     let violation := produce.or sell
     { fine :=
         match violation with
         | .established => some ⟨0, goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains
       revokeLicence := violation.and serious }⟩

theorem article51_each_conduct_independent (goodsValueCents : Nat) :
    (article51.expected .established .undetermined .negated .negated
        goodsValueCents).fine = some ⟨0, goodsValueCents⟩ ∧
      (article51.expected .undetermined .established .established
        .undetermined goodsValueCents).fine =
        some ⟨0, goodsValueCents⟩ ∧
      (article51.expected .undetermined .established .established
        .undetermined goodsValueCents).confiscateGains =
        .established := by
  exact ⟨rfl, rfl, rfl⟩

theorem article51_negated_undetermined (goodsValueCents : Nat) :
    (article51.expected .negated .negated .established .established
        goodsValueCents).fine = none ∧
      (article51.expected .negated .negated .established .established
        goodsValueCents).revokeLicence = .negated ∧
      (article51.expected .undetermined .negated .negated .established
        goodsValueCents).fine = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article51_ceiling_meets_article49_floor
    (goodsValueCents : Nat) :
    (article51.expected .established .negated .negated .negated
        goodsValueCents).fine.map FineRange.ceilingCents =
      (article49.expected .established .negated .negated
        goodsValueCents).fine.map FineRange.floorCents := rfl

/-! ## 第52条：销售失效、变质的产品 -/

/-- 第52条：销售失效、变质的产品的，并处违法销售产品
货值金额二倍以下的罚款；有违法所得的，并处没收违法所得；
情节严重的，吊销营业执照。失效与变质并列独立入参，条文
未设罚款下限。 -/
@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Nat → GoodsPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 52, "1"⟩,
        "销售失效、变质的产品的，责令停止销售，没收违法销售的产品，并处违法销售产品货值金额二倍以下的罚款；有违法所得的，并处没收违法所得；情节严重的，吊销营业执照；构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "销售失效或者变质的产品任一确立时，罚款上限为违法销售产品货值金额二倍，条文未设正的下限；有违法所得确立时没收违法所得成立，情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第52条罚款上限、没收违法所得与吊销营业执照触发；责令停止销售、没收违法产品与刑事责任不在本结论内；失效、变质、违法所得与情节严重认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否销售失效的产品", "是否销售变质的产品",
       "是否有违法所得",
       "是否属于本法第五十二条所称情节严重",
       "违法销售产品货值金额（整数分，按本法第七十二条核定）"] },
   fun expired deteriorated hasGains serious goodsValueCents =>
     let violation := expired.or deteriorated
     { fine :=
         match violation with
         | .established => some ⟨0, 2 * goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains
       revokeLicence := violation.and serious }⟩

theorem article52_each_conduct_independent (goodsValueCents : Nat) :
    (article52.expected .established .undetermined .negated .negated
        goodsValueCents).fine = some ⟨0, 2 * goodsValueCents⟩ ∧
      (article52.expected .undetermined .established .negated .negated
        goodsValueCents).fine = some ⟨0, 2 * goodsValueCents⟩ := by
  exact ⟨rfl, rfl⟩

theorem article52_negated_undetermined (goodsValueCents : Nat) :
    (article52.expected .negated .negated .established .established
        goodsValueCents).fine = none ∧
      (article52.expected .undetermined .negated .established .negated
        goodsValueCents).fine = none ∧
      (article52.expected .undetermined .negated .established .negated
        goodsValueCents).confiscateGains = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem article52_ceiling_between_51_and_49 (goodsValueCents : Nat) :
    (article51.expected .established .negated .negated .negated
        goodsValueCents).fine.map FineRange.ceilingCents =
        some goodsValueCents ∧
      (article52.expected .established .negated .negated .negated
        goodsValueCents).fine.map FineRange.ceilingCents =
        some (2 * goodsValueCents) ∧
      (article49.expected .established .negated .negated
        goodsValueCents).fine.map FineRange.ceilingCents =
        some (3 * goodsValueCents) ∧
      goodsValueCents ≤ 2 * goodsValueCents ∧
      2 * goodsValueCents ≤ 3 * goodsValueCents := by
  exact ⟨rfl, rfl, rfl, by omega, by omega⟩

/-! ## 第53条：伪造产地、厂名厂址、质量标志 -/

/-- 第53条：伪造产品产地的，伪造或者冒用他人厂名、厂址
的，伪造或者冒用认证标志等质量标志的，并处违法生产、销售
产品货值金额等值以下的罚款；有违法所得的，并处没收违法
所得；情节严重的，吊销营业执照。三类行为并列独立入参，
条文未设罚款下限。 -/
@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Nat → GoodsPenaltyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 53, "1"⟩,
        "伪造产品产地的，伪造或者冒用他人厂名、厂址的，伪造或者冒用认证标志等质量标志的，责令改正，没收违法生产、销售的产品，并处违法生产、销售产品货值金额等值以下的罚款；有违法所得的，并处没收违法所得；情节严重的，吊销营业执照"⟩
     methods := [.literal]
     conclusion := "伪造产品产地、伪造或者冒用他人厂名厂址、伪造或者冒用认证标志等质量标志任一确立时，罚款上限为货值金额等值，条文未设正的下限；有违法所得确立时没收违法所得成立，情节严重确立时吊销营业执照成立。"
     scopeNote := "只核第53条罚款上限、没收违法所得与吊销营业执照触发；责令改正与没收违法产品不在本结论内；三类行为、违法所得与情节严重认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否伪造产品产地",
       "是否伪造或者冒用他人厂名、厂址",
       "是否伪造或者冒用认证标志等质量标志",
       "是否有违法所得",
       "是否属于本法第五十三条所称情节严重",
       "违法生产、销售产品货值金额（整数分，按本法第七十二条核定）"] },
   fun origin nameAddress qualityMark hasGains serious
       goodsValueCents =>
     let violation := (origin.or nameAddress).or qualityMark
     { fine :=
         match violation with
         | .established => some ⟨0, goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains
       revokeLicence := violation.and serious }⟩

theorem article53_each_conduct_independent (goodsValueCents : Nat) :
    (article53.expected .established .undetermined .undetermined
        .negated .negated goodsValueCents).fine =
        some ⟨0, goodsValueCents⟩ ∧
      (article53.expected .undetermined .established .undetermined
        .negated .negated goodsValueCents).fine =
        some ⟨0, goodsValueCents⟩ ∧
      (article53.expected .undetermined .undetermined .established
        .negated .negated goodsValueCents).fine =
        some ⟨0, goodsValueCents⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem article53_negated_undetermined (goodsValueCents : Nat) :
    (article53.expected .negated .negated .negated .established
        .established goodsValueCents).fine = none ∧
      (article53.expected .negated .negated .undetermined .established
        .negated goodsValueCents).fine = none ∧
      (article53.expected .negated .negated .undetermined .established
        .negated goodsValueCents).confiscateGains = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem article53_ceiling_matches_article51 (goodsValueCents : Nat) :
    (article53.expected .established .negated .negated .negated .negated
        goodsValueCents).fine =
      (article51.expected .established .negated .negated .negated
        goodsValueCents).fine := rfl

/-! ## 第55条：销售者从轻或者减轻处罚的资格 -/

/-- 第55条：销售者销售本法第四十九条至第五十三条规定
禁止销售的产品，有充分证据证明其不知道该产品为禁止销售
的产品并如实说明其进货来源的，可以从轻或者减轻处罚。
本模型只核资格条件：销售禁止销售产品、不知情有充分证据
证明、如实说明进货来源三项合取；「可以」属裁量，资格
成立不保证实际从轻或者减轻。 -/
@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 55, "1"⟩,
        "销售者销售本法第四十九条至第五十三条规定禁止销售的产品，有充分证据证明其不知道该产品为禁止销售的产品并如实说明其进货来源的，可以从轻或者减轻处罚"⟩
     methods := [.literal]
     conclusion := "销售者销售第49条至第53条规定禁止销售的产品、有充分证据证明其不知道该产品为禁止销售的产品、如实说明进货来源三项均确立时，具备从轻或者减轻处罚的资格；任一项被否定时不具备该资格；资格成立不保证实际从轻或者减轻。"
     scopeNote := "只核第55条从轻或者减轻处罚的资格条件；是否实际从轻或者减轻及减轻幅度属裁量，不在本结论内；禁止销售产品范围限于第49条至第53条，证据充分性与进货来源真实性属外部事实。"
     externalFacts := ["销售者是否销售本法第四十九条至第五十三条规定禁止销售的产品",
       "是否有充分证据证明销售者不知道该产品为禁止销售的产品",
       "销售者是否如实说明其进货来源"] },
   fun sellsProhibited evidenceOfIgnorance sourceDisclosed =>
     (sellsProhibited.and evidenceOfIgnorance).and sourceDisclosed⟩

theorem article55_all_established :
    article55.expected .established .established .established =
      .established := rfl

theorem article55_each_negated_blocks :
    article55.expected .negated .established .established = .negated ∧
      article55.expected .established .negated .established = .negated ∧
      article55.expected .established .established .negated = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem article55_undetermined_propagates :
    article55.expected .undetermined .established .established =
        .undetermined ∧
      article55.expected .established .undetermined .established =
        .undetermined ∧
      article55.expected .established .established .undetermined =
        .undetermined ∧
      article55.expected .undetermined .negated .undetermined =
        .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第56条：拒绝接受监督检查 -/

/-- 第56条结果：警告责令改正、停业整顿与吊销营业执照
三项梯度后果分别给出。 -/
@[legal_model] structure InspectionResult where
  warning : FactStatus
  suspension : FactStatus
  revokeLicence : FactStatus
  deriving DecidableEq, Repr

/-- 第56条：拒绝接受依法进行的产品质量监督检查的，
给予警告，责令改正；拒不改正的，责令停业整顿；情节特别
严重的，吊销营业执照。 -/
@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      InspectionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 56, "1"⟩,
        "拒绝接受依法进行的产品质量监督检查的，给予警告，责令改正；拒不改正的，责令停业整顿；情节特别严重的，吊销营业执照"⟩
     methods := [.literal]
     conclusion := "拒绝接受依法进行的产品质量监督检查确立时警告责令改正成立；在此基础上拒不改正确立时停业整顿成立，情节特别严重确立时吊销营业执照成立。"
     scopeNote := "只核第56条三项梯度后果触发；检查是否依法进行、拒不改正与情节特别严重认定属外部事实；情节特别严重是否以拒不改正为前提条文未明示，本模型不附加该门控，待法学复核。"
     externalFacts := ["是否拒绝接受依法进行的产品质量监督检查",
       "是否拒不改正",
       "是否属于本法第五十六条所称情节特别严重"] },
   fun refusal refuseCorrection particularlySerious =>
     { warning := refusal
       suspension := refusal.and refuseCorrection
       revokeLicence := refusal.and particularlySerious }⟩

theorem article56_refusal_only :
    article56.expected .established .negated .negated =
      { warning := .established
        suspension := .negated
        revokeLicence := .negated } := rfl

theorem article56_escalation_independent :
    article56.expected .established .established .undetermined =
        { warning := .established
          suspension := .established
          revokeLicence := .undetermined } ∧
      article56.expected .established .undetermined .established =
        { warning := .established
          suspension := .undetermined
          revokeLicence := .established } := by
  exact ⟨rfl, rfl⟩

theorem article56_no_refusal_no_consequence :
    article56.expected .negated .established .established =
        { warning := .negated
          suspension := .negated
          revokeLicence := .negated } ∧
      (article56.expected .undetermined .established .established).warning =
        .undetermined ∧
      (article56.expected .undetermined .established
        .established).suspension = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第57条第1款：检验、认证机构伪造结果或者虚假证明 -/

/-- 第57条第1款结果：单位罚款、个人罚款、没收违法所得
与取消检验、认证资格分别给出。 -/
@[legal_model] structure InstitutionResult where
  unitFine : Option FineRange
  personFine : Option FineRange
  confiscateGains : FactStatus
  cancelQualification : FactStatus
  deriving DecidableEq, Repr

/-- 第57条第1款：产品质量检验机构、认证机构伪造检验
结果或者出具虚假证明的，对单位处五万元以上十万元以下的
罚款，对直接负责的主管人员和其他直接责任人员处一万元
以上五万元以下的罚款；有违法所得的，并处没收违法所得；
情节严重的，取消其检验资格、认证资格。主体类别、伪造
检验结果与出具虚假证明分别入参。 -/
@[legal_model] def article57Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → InstitutionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 57, "1"⟩,
        "产品质量检验机构、认证机构伪造检验结果或者出具虚假证明的，责令改正，对单位处五万元以上十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一万元以上五万元以下的罚款；有违法所得的，并处没收违法所得；情节严重的，取消其检验资格、认证资格；构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "产品质量检验机构或者认证机构伪造检验结果或者出具虚假证明确立时，单位罚款为五万元至十万元，直接负责的主管人员和其他直接责任人员罚款为一万元至五万元；有违法所得确立时没收违法所得成立，情节严重确立时取消检验、认证资格成立。"
     scopeNote := "只核第57条第1款单位与个人罚款幅度、没收违法所得与取消资格触发；责令改正与刑事责任不在本结论内；主体类别、两类行为、违法所得与情节严重认定属外部事实。"
     externalFacts := ["行为主体是否为产品质量检验机构或者认证机构",
       "是否伪造检验结果", "是否出具虚假证明",
       "是否有违法所得",
       "是否属于本法第五十七条第一款所称情节严重"] },
   fun subject forgeResult falseCertificate hasGains serious =>
     let violation := subject.and (forgeResult.or falseCertificate)
     { unitFine :=
         match violation with
         | .established => some ⟨5000000, 10000000⟩
         | _ => none
       personFine :=
         match violation with
         | .established => some ⟨1000000, 5000000⟩
         | _ => none
       confiscateGains := violation.and hasGains
       cancelQualification := violation.and serious }⟩

theorem article57Paragraph1_each_conduct_independent :
    (article57Paragraph1.expected .established .established .undetermined
        .negated .negated).unitFine = some ⟨5000000, 10000000⟩ ∧
      (article57Paragraph1.expected .established .undetermined .established
        .negated .negated).personFine = some ⟨1000000, 5000000⟩ := by
  exact ⟨rfl, rfl⟩

theorem article57Paragraph1_unit_floor_meets_person_ceiling :
    (article57Paragraph1.expected .established .established .negated
        .negated .negated).unitFine.map FineRange.floorCents =
      (article57Paragraph1.expected .established .established .negated
        .negated .negated).personFine.map FineRange.ceilingCents := rfl

theorem article57Paragraph1_gates :
    (article57Paragraph1.expected .negated .established .established
        .established .established).unitFine = none ∧
      (article57Paragraph1.expected .negated .established .established
        .established .established).cancelQualification = .negated ∧
      (article57Paragraph1.expected .established .negated .negated
        .established .established).personFine = none ∧
      (article57Paragraph1.expected .established .undetermined .negated
        .established .negated).unitFine = none ∧
      (article57Paragraph1.expected .established .established .negated
        .undetermined .established).confiscateGains = .undetermined ∧
      (article57Paragraph1.expected .established .established .negated
        .undetermined .established).cancelQualification =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 第61条：提供便利条件或者制假生产技术 -/

/-- 第61条结果：没收全部收入触发与罚款区间。 -/
@[legal_model] structure FacilitationResult where
  confiscateIncome : FactStatus
  fine : Option FineRange
  deriving DecidableEq, Repr

/-- 第61条：知道或者应当知道属于本法规定禁止生产、销售
的产品而为其提供运输、保管、仓储等便利条件的，或者为
以假充真的产品提供制假生产技术的，没收全部运输、保管、
仓储或者提供制假生产技术的收入，并处违法收入百分之五十
以上三倍以下的罚款。明知、应知只门控提供便利条件一支，
提供制假生产技术一支条文未附加明知或者应知门控。下限为
不低于违法收入百分之五十的最小整数分。 -/
@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      Nat → FacilitationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 61, "1"⟩,
        "知道或者应当知道属于本法规定禁止生产、销售的产品而为其提供运输、保管、仓储等便利条件的，或者为以假充真的产品提供制假生产技术的，没收全部运输、保管、仓储或者提供制假生产技术的收入，并处违法收入百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任"⟩
     methods := [.literal]
     conclusion := "知道或者应当知道属于禁止生产、销售的产品而提供运输、保管、仓储等便利条件确立，或者为以假充真的产品提供制假生产技术确立时，没收全部相应收入成立，罚款下限为不低于违法收入百分之五十的最小整数分，上限为违法收入三倍。"
     scopeNote := "只核第61条没收收入触发与罚款幅度；刑事责任不在本结论内；明知、应知、两类行为与违法收入核定属外部事实；提供制假生产技术一支是否另需明知或者应知条文未明示，本模型不附加该门控，待法学复核。"
     externalFacts := ["是否知道属于本法规定禁止生产、销售的产品",
       "是否应当知道属于本法规定禁止生产、销售的产品",
       "是否为禁止生产、销售的产品提供运输、保管、仓储等便利条件",
       "是否为以假充真的产品提供制假生产技术",
       "违法收入金额（整数分）"] },
   fun knowing shouldKnow convenience fakeTechnology incomeCents =>
     let trigger :=
       ((knowing.or shouldKnow).and convenience).or fakeTechnology
     { confiscateIncome := trigger
       fine :=
         match trigger with
         | .established =>
             some ⟨(incomeCents + 1) / 2, 3 * incomeCents⟩
         | _ => none }⟩

theorem article61_convenience_branch (incomeCents : Nat) :
    (article61.expected .established .undetermined .established
        .undetermined incomeCents).fine =
        some ⟨(incomeCents + 1) / 2, 3 * incomeCents⟩ ∧
      (article61.expected .undetermined .established .established
        .negated incomeCents).confiscateIncome = .established := by
  exact ⟨rfl, rfl⟩

theorem article61_technology_branch_without_knowledge
    (incomeCents : Nat) :
    (article61.expected .negated .negated .negated .established
        incomeCents).fine =
        some ⟨(incomeCents + 1) / 2, 3 * incomeCents⟩ ∧
      (article61.expected .negated .negated .established .negated
        incomeCents).fine = none ∧
      (article61.expected .negated .negated .established .negated
        incomeCents).confiscateIncome = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem article61_undetermined_propagates (incomeCents : Nat) :
    (article61.expected .undetermined .negated .established .negated
        incomeCents).fine = none ∧
      (article61.expected .undetermined .negated .established .negated
        incomeCents).confiscateIncome = .undetermined ∧
      (article61.expected .negated .negated .negated .undetermined
        incomeCents).fine = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article61_zero_income :
    (article61.expected .negated .negated .negated .established 0).fine =
      some ⟨0, 0⟩ := rfl

/-! ## 第63条：隐匿、转移、变卖、损毁查封扣押物品 -/

/-- 第63条结果：罚款区间与没收违法所得触发。 -/
@[legal_model] structure SeizureResult where
  fine : Option FineRange
  confiscateGains : FactStatus
  deriving DecidableEq, Repr

/-- 第63条：隐匿、转移、变卖、损毁被市场监督管理部门
查封、扣押的物品的，处被隐匿、转移、变卖、损毁物品货值
金额等值以上三倍以下的罚款；有违法所得的，并处没收违法
所得。四类行为并列独立入参。 -/
@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → Nat → SeizureResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 63, "1"⟩,
        "隐匿、转移、变卖、损毁被市场监督管理部门查封、扣押的物品的，处被隐匿、转移、变卖、损毁物品货值金额等值以上三倍以下的罚款；有违法所得的，并处没收违法所得"⟩
     methods := [.literal]
     conclusion := "隐匿、转移、变卖、损毁被市场监督管理部门查封、扣押的物品任一确立时，罚款为该物品货值金额等值至三倍；有违法所得确立时没收违法所得成立。"
     scopeNote := "只核第63条罚款幅度与没收违法所得触发；四类行为、查封扣押状态、违法所得认定属外部事实，货值金额按第72条核定。"
     externalFacts := ["是否隐匿被市场监督管理部门查封、扣押的物品",
       "是否转移被市场监督管理部门查封、扣押的物品",
       "是否变卖被市场监督管理部门查封、扣押的物品",
       "是否损毁被市场监督管理部门查封、扣押的物品",
       "是否有违法所得",
       "被隐匿、转移、变卖、损毁物品货值金额（整数分，按本法第七十二条核定）"] },
   fun conceal transfer sell destroy hasGains goodsValueCents =>
     let violation := ((conceal.or transfer).or sell).or destroy
     { fine :=
         match violation with
         | .established => some ⟨goodsValueCents, 3 * goodsValueCents⟩
         | _ => none
       confiscateGains := violation.and hasGains }⟩

theorem article63_each_conduct_independent (goodsValueCents : Nat) :
    (article63.expected .established .undetermined .undetermined
        .undetermined .negated goodsValueCents).fine =
        some ⟨goodsValueCents, 3 * goodsValueCents⟩ ∧
      (article63.expected .undetermined .established .undetermined
        .undetermined .negated goodsValueCents).fine =
        some ⟨goodsValueCents, 3 * goodsValueCents⟩ ∧
      (article63.expected .undetermined .undetermined .established
        .undetermined .negated goodsValueCents).fine =
        some ⟨goodsValueCents, 3 * goodsValueCents⟩ ∧
      (article63.expected .undetermined .undetermined .undetermined
        .established .established goodsValueCents).confiscateGains =
        .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article63_negated_undetermined (goodsValueCents : Nat) :
    (article63.expected .negated .negated .negated .negated
        .established goodsValueCents).fine = none ∧
      (article63.expected .negated .negated .negated .negated
        .established goodsValueCents).confiscateGains = .negated ∧
      (article63.expected .undetermined .negated .negated .negated
        .established goodsValueCents).fine = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article63_range_matches_article49 (goodsValueCents : Nat) :
    (article63.expected .established .negated .negated .negated .negated
        goodsValueCents).fine =
      (article49.expected .established .negated .negated
        goodsValueCents).fine := rfl

/-! ## 第64条：民事赔偿责任优先 -/

/-- 第64条结果：民事赔偿实际支付额与罚款、罚金实际
支付额，均以整数分计。 -/
@[legal_model] structure PaymentAllocation where
  civilPaidCents : Nat
  finePaidCents : Nat
  deriving DecidableEq, Repr

/-- 第64条：违反本法规定，应当承担民事赔偿责任和缴纳
罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任。
财产足以同时支付时两项全额支付；不足时先支付民事赔偿，
剩余财产再支付罚款、罚金。 -/
@[legal_model] def article64 :
    LegalModel (FactStatus → Nat → Nat → Nat →
      Option PaymentAllocation) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 64, "1"⟩,
        "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付时，先承担民事赔偿责任"⟩
     methods := [.literal]
     conclusion := "应当承担民事赔偿责任和缴纳罚款、罚金确立时，财产足以同时支付的两项全额支付；财产不足以同时支付的，先支付民事赔偿，剩余财产再支付罚款、罚金。"
     scopeNote := "只核第64条两项支付的先后与金额分配；民事赔偿责任、罚款罚金数额与可供支付财产核定属外部事实；执行程序与未付部分后续追缴不在本结论内。"
     externalFacts := ["是否违反本法规定应当承担民事赔偿责任和缴纳罚款、罚金",
       "可供支付财产金额（整数分）",
       "民事赔偿责任金额（整数分）",
       "罚款、罚金金额（整数分）"] },
   fun liable propertyCents civilCents fineCents =>
     match liable with
     | .established =>
         some ⟨min propertyCents civilCents,
           min (propertyCents - min propertyCents civilCents) fineCents⟩
     | _ => none⟩

theorem article64_sufficient_pays_both
    (propertyCents civilCents fineCents : Nat)
    (h : civilCents + fineCents ≤ propertyCents) :
    article64.expected .established propertyCents civilCents fineCents =
      some ⟨civilCents, fineCents⟩ := by
  simp only [article64, Nat.min_eq_right (by omega : civilCents ≤ propertyCents),
    Nat.min_eq_right (by omega : fineCents ≤ propertyCents - civilCents)]

theorem article64_exactly_sufficient (civilCents fineCents : Nat) :
    article64.expected .established (civilCents + fineCents)
        civilCents fineCents = some ⟨civilCents, fineCents⟩ :=
  article64_sufficient_pays_both _ _ _ (Nat.le_refl _)

theorem article64_insufficient_civil_first
    (propertyCents civilCents fineCents : Nat)
    (h : propertyCents < civilCents) :
    article64.expected .established propertyCents civilCents fineCents =
      some ⟨propertyCents, 0⟩ := by
  simp only [article64, Nat.min_eq_left (by omega : propertyCents ≤ civilCents),
    Nat.sub_self, Nat.zero_min]

theorem article64_partial_fine_after_civil
    (propertyCents civilCents fineCents : Nat)
    (h1 : civilCents ≤ propertyCents)
    (h2 : propertyCents < civilCents + fineCents) :
    article64.expected .established propertyCents civilCents fineCents =
      some ⟨civilCents, propertyCents - civilCents⟩ := by
  simp only [article64, Nat.min_eq_right h1,
    Nat.min_eq_left (by omega : propertyCents - civilCents ≤ fineCents)]

theorem article64_conservation
    (propertyCents civilCents fineCents : Nat)
    (allocation : PaymentAllocation)
    (h : article64.expected .established propertyCents civilCents
      fineCents = some allocation) :
    allocation.civilPaidCents + allocation.finePaidCents =
        min propertyCents (civilCents + fineCents) ∧
      allocation.civilPaidCents ≤ civilCents ∧
      allocation.finePaidCents ≤ fineCents := by
  simp only [article64] at h
  cases h
  dsimp only
  omega

theorem article64_fine_paid_implies_civil_full
    (propertyCents civilCents fineCents : Nat)
    (allocation : PaymentAllocation)
    (h : article64.expected .established propertyCents civilCents
      fineCents = some allocation)
    (hpos : 0 < allocation.finePaidCents) :
    allocation.civilPaidCents = civilCents := by
  simp only [article64] at h
  cases h
  dsimp only at hpos ⊢
  omega

theorem article64_negated_undetermined
    (propertyCents civilCents fineCents : Nat) :
    article64.expected .negated propertyCents civilCents fineCents =
        none ∧
      article64.expected .undetermined propertyCents civilCents
        fineCents = none := by
  exact ⟨rfl, rfl⟩

/-! ## 第72条：货值金额的计算基准 -/

/-- 第72条：本法第四十九条至第五十四条、第六十二条、
第六十三条所规定的货值金额以违法生产、销售产品的标价
计算；没有标价的，按照同类产品的市场价格计算。有标价
时市场价格不参与计算，没有标价时标价数值不参与计算。 -/
@[legal_model] def article72 :
    LegalModel (FactStatus → Nat → Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_013", "2018-12-29", 72, "1"⟩,
        "本法第四十九条至第五十四条、第六十二条、第六十三条所规定的货值金额以违法生产、销售产品的标价计算；没有标价的，按照同类产品的市场价格计算"⟩
     methods := [.literal]
     conclusion := "第49条至第54条、第62条、第63条所规定的货值金额，有标价时以违法生产、销售产品的标价计算，没有标价时按照同类产品的市场价格计算。"
     scopeNote := "只核第72条货值金额计算基准的选择；标价与同类产品市场价格的核定属外部事实；本条列举范围外的货值金额计算不在本结论内。"
     externalFacts := ["违法生产、销售产品是否有标价",
       "违法生产、销售产品标价金额（整数分）",
       "同类产品市场价格金额（整数分）"] },
   fun hasPriceTag taggedValueCents marketValueCents =>
     match hasPriceTag with
     | .established => some taggedValueCents
     | .negated => some marketValueCents
     | .undetermined => none⟩

theorem article72_tagged_and_untagged
    (taggedValueCents marketValueCents : Nat) :
    article72.expected .established taggedValueCents marketValueCents =
        some taggedValueCents ∧
      article72.expected .negated taggedValueCents marketValueCents =
        some marketValueCents ∧
      article72.expected .undetermined taggedValueCents marketValueCents =
        none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article72_irrelevant_value_ignored
    (tagged1 tagged2 market1 market2 : Nat) :
    article72.expected .established tagged1 market1 =
        article72.expected .established tagged1 market2 ∧
      article72.expected .negated tagged1 market1 =
        article72.expected .negated tagged2 market1 := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.ProductQuality.PenaltyTiers
