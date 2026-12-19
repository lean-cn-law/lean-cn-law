import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反洗钱法》第52、53、54、55、56条 ·
金融机构罚款档次、涉及金额门槛与责任人员罚款

2024-11-08 修订通过，2025-01-01 施行，全法共65条。原文逐字
核对仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S039，
锚点 lexifina/china-law@8cfb75cfc5）。

本专题只核五处罚则的罚款区间结构：第52条内控制度类情形
情节较重与情节严重或者逾期未改正两档；第53条客户尽职调查
等四类行为的基准档与情节严重或者逾期未改正档；第54条
身份不明客户等行为的基准档与情节严重档；第55条有第53、
54条行为致使犯罪所得及其收益被掩饰、隐瞒或者致使恐怖
主义融资后果发生时，以涉及金额一千万元为界的两档；
第56条第1、2款责任人员罚款及第3款勤勉尽责可以不予处罚。

既有登记第29、30、32、34、43、44、45条（客户尽职调查
触发、保存、监测、调查与临时冻结）不重证。第51条工作人员
处分、第57至62条其他主体罚则与裁量基准、刑事责任不在
本专题内；第65条施行属明示效力条款，按仓库规范应经共享
效力事件登记建模，本专题不另设本地日期比较。

金额约定：涉及金额以整数分输入；罚款区间界限以分计的
精确有理数给出（第55条百分之二十界限可能不足一分，
不预设舍入规则，实际罚款为整数分且须落入区间）。
条文只写「以下」而未写下限的档次，下限记为无（none），
不虚构零下限。警告、限制或者禁止开展相关业务、取消任职
资格等非罚款处罚属裁量事项，只在范围说明中标明，不建模
为必然结论。事实未定时按强克莱尼三值语义传播：未定只在
可能影响档次时使罚款区间无结果，已有档次确立或者已有
合取项被否定而恒定结果时不污染结果。条文不适用的情形
返回无结果，不编码为零罚款或者结论否定。
-/

namespace CnLaw.Semantics.Economic.AntiMoneyLaundering.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限（条文未写下限时为 none）与上限，
均以分计的精确有理数表示。 -/
@[legal_model] structure FineRange where
  floorCents : Option Rat
  ceilingCents : Rat
  deriving DecidableEq

/-- 机构罚则结果：责令限期改正的触发状态与罚款区间。 -/
@[legal_model] structure InstitutionPenalty where
  correctionOrder : FactStatus
  fineRange : Option FineRange
  deriving DecidableEq

/-- 第52条：金融机构有本条列举情形之一的，责令限期改正；
情节较重的，给予警告或者处二十万元以下罚款；情节严重
或者逾期未改正的，处二十万元以上二百万元以下罚款。
情节较重与情节严重或者逾期未改正为并列档次条件，各自
独立入参；两档同时确立属输入矛盾，不产生罚款区间，
待法学复核何档优先。 -/
@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      InstitutionPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 52, "1"⟩,
        "金融机构有下列情形之一的，由国务院反洗钱行政主管部门或者其设区的市级以上派出机构责令限期改正；情节较重的，给予警告或者处二十万元以下罚款；情节严重或者逾期未改正的，处二十万元以上二百万元以下罚款，可以根据情形在职责范围内或者建议有关金融管理部门限制或者禁止其开展相关业务"⟩
     methods := [.literal]
     conclusion := "有第52条列举情形之一即责令限期改正；情节较重档罚款上限二十万元，情节严重或者逾期未改正档罚款二十万元以上二百万元以下。"
     scopeNote := "只核第52条责令限期改正与两档罚款区间；警告、限制或者禁止开展相关业务属裁量事项不建模为必然结论；列举情形的具体认定属外部事实。"
     externalFacts := ["金融机构是否有本法第五十二条列举情形之一",
       "情节是否较重",
       "情节是否严重",
       "是否逾期未改正"] },
   fun violation heavier severe overdue =>
     ⟨violation,
      match violation with
      | .established =>
        match heavier, severe.or overdue with
        | .established, .negated =>
          some ⟨none, 20000000⟩
        | .negated, .established =>
          some ⟨some 20000000, 200000000⟩
        | .undetermined, .established =>
          some ⟨some 20000000, 200000000⟩
        | _, _ => none
      | .negated => none
      | .undetermined => none⟩⟩

theorem article52_correction_iff
    (violation heavier severe overdue : FactStatus) :
    (article52.expected violation heavier severe overdue).correctionOrder =
        .established ↔
      violation = .established := by
  simp only [article52]

theorem article52_heavier_tier
    (severe overdue : FactStatus)
    (h : severe.or overdue = .negated) :
    (article52.expected .established .established severe overdue).fineRange =
      some ⟨none, 20000000⟩ := by
  simp only [article52]
  rw [h]

theorem article52_severe_tier (heavier : FactStatus)
    (h : heavier ≠ .established) (severe overdue : FactStatus)
    (h2 : severe.or overdue = .established) :
    (article52.expected .established heavier severe overdue).fineRange =
      some ⟨some 20000000, 200000000⟩ := by
  cases heavier with
  | established => exact absurd rfl h
  | negated => simp only [article52]; rw [h2]
  | undetermined => simp only [article52]; rw [h2]

theorem article52_severe_or_overdue_independent :
    (article52.expected .established .negated .established
        .undetermined).fineRange =
        some ⟨some 20000000, 200000000⟩ ∧
      (article52.expected .established .negated .undetermined
        .established).fineRange =
        some ⟨some 20000000, 200000000⟩ ∧
      (article52.expected .established .negated .undetermined
        .negated).fineRange = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article52_both_tiers_conflict :
    (article52.expected .established .established .established
        .negated).fineRange = none ∧
      (article52.expected .established .established .negated
        .established).fineRange = none := by
  exact ⟨rfl, rfl⟩

theorem article52_undetermined_or_absent_none
    (heavier severe overdue : FactStatus) :
    (article52.expected .undetermined heavier severe overdue).fineRange =
        none ∧
      (article52.expected .negated heavier severe overdue).fineRange =
        none := by
  exact ⟨rfl, rfl⟩

theorem article52_no_tier_no_fine :
    (article52.expected .established .negated .negated .negated).fineRange =
        none ∧
      (article52.expected .established .undetermined .negated
        .negated).fineRange = none ∧
      (article52.expected .established .established .undetermined
        .negated).fineRange = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第53条：金融机构有本条列举行为之一的，责令限期改正，
可以给予警告或者处二十万元以下罚款；情节严重或者逾期
未改正的，处二十万元以上二百万元以下罚款。基准档不以
情节较重为条件；情节严重与逾期未改正并列独立入参。 -/
@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      InstitutionPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 53, "1"⟩,
        "金融机构有下列行为之一的，由国务院反洗钱行政主管部门或者其设区的市级以上派出机构责令限期改正，可以给予警告或者处二十万元以下罚款；情节严重或者逾期未改正的，处二十万元以上二百万元以下罚款"⟩
     methods := [.literal]
     conclusion := "有第53条列举行为之一即责令限期改正，基准档罚款上限二十万元；情节严重或者逾期未改正档罚款二十万元以上二百万元以下。"
     scopeNote := "只核第53条责令限期改正与两档罚款区间；警告属裁量事项不建模为必然结论；列举行为的具体认定属外部事实。"
     externalFacts := ["金融机构是否有本法第五十三条列举行为之一",
       "情节是否严重",
       "是否逾期未改正"] },
   fun violation severe overdue =>
     ⟨violation,
      match violation, severe.or overdue with
      | .established, .negated => some ⟨none, 20000000⟩
      | .established, .established =>
        some ⟨some 20000000, 200000000⟩
      | _, _ => none⟩⟩

theorem article53_correction_iff
    (violation severe overdue : FactStatus) :
    (article53.expected violation severe overdue).correctionOrder =
        .established ↔
      violation = .established := by
  simp only [article53]

theorem article53_base_tier (severe overdue : FactStatus)
    (h : severe.or overdue = .negated) :
    (article53.expected .established severe overdue).fineRange =
      some ⟨none, 20000000⟩ := by
  simp only [article53]
  rw [h]

theorem article53_severe_tier (severe overdue : FactStatus)
    (h : severe.or overdue = .established) :
    (article53.expected .established severe overdue).fineRange =
      some ⟨some 20000000, 200000000⟩ := by
  simp only [article53]
  rw [h]

theorem article53_severe_or_overdue_independent :
    (article53.expected .established .established .undetermined).fineRange =
        some ⟨some 20000000, 200000000⟩ ∧
      (article53.expected .established .undetermined .established).fineRange =
        some ⟨some 20000000, 200000000⟩ ∧
      (article53.expected .established .undetermined .negated).fineRange =
        none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article53_undetermined_or_absent_none
    (severe overdue : FactStatus) :
    (article53.expected .undetermined severe overdue).fineRange = none ∧
      (article53.expected .negated severe overdue).fineRange = none := by
  exact ⟨rfl, rfl⟩

/-- 第54条：金融机构有本条列举行为之一的，责令限期改正，
处五十万元以下罚款；情节严重的，处五十万元以上五百万元
以下罚款。基准档罚款为应当处（无「可以」），与第53条
基准档的裁量表述不同，区间结构相同但触发强度不同，
见范围说明。 -/
@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → InstitutionPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 54, "1"⟩,
        "金融机构有下列行为之一的，由国务院反洗钱行政主管部门或者其设区的市级以上派出机构责令限期改正，处五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，可以根据情形在职责范围内或者建议有关金融管理部门限制或者禁止其开展相关业务"⟩
     methods := [.literal]
     conclusion := "有第54条列举行为之一即责令限期改正，基准档罚款上限五十万元；情节严重档罚款五十万元以上五百万元以下。"
     scopeNote := "只核第54条责令限期改正与两档罚款区间；限制或者禁止开展相关业务属裁量事项不建模为必然结论；列举行为的具体认定属外部事实。"
     externalFacts := ["金融机构是否有本法第五十四条列举行为之一",
       "情节是否严重"] },
   fun violation severe =>
     ⟨violation,
      match violation, severe with
      | .established, .negated => some ⟨none, 50000000⟩
      | .established, .established =>
        some ⟨some 50000000, 500000000⟩
      | _, _ => none⟩⟩

theorem article54_correction_iff (violation severe : FactStatus) :
    (article54.expected violation severe).correctionOrder =
        .established ↔
      violation = .established := by
  simp only [article54]

theorem article54_tiers :
    (article54.expected .established .negated).fineRange =
        some ⟨none, 50000000⟩ ∧
      (article54.expected .established .established).fineRange =
        some ⟨some 50000000, 500000000⟩ ∧
      (article54.expected .established .undetermined).fineRange = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem article54_undetermined_or_absent_none (severe : FactStatus) :
    (article54.expected .undetermined severe).fineRange = none ∧
      (article54.expected .negated severe).fineRange = none := by
  exact ⟨rfl, rfl⟩

/-- 第55条：金融机构有本法第五十三条、第五十四条规定的
行为，致使犯罪所得及其收益通过本机构得以掩饰、隐瞒的，
或者致使恐怖主义融资后果发生的，责令限期改正；涉及
金额不足一千万元的，处五十万元以上一千万元以下罚款；
涉及金额一千万元以上的，处涉及金额百分之二十以上二倍
以下罚款。涉及金额以整数分输入，负数属非法输入不产生
结果；百分之二十界限以精确有理数分给出，不预设舍入。 -/
@[legal_model] def article55 :
    LegalModel (FactStatus → Int → InstitutionPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 55, "1"⟩,
        "金融机构有本法第五十三条、第五十四条规定的行为，致使犯罪所得及其收益通过本机构得以掩饰、隐瞒的，或者致使恐怖主义融资后果发生的，由国务院反洗钱行政主管部门或者其设区的市级以上派出机构责令限期改正，涉及金额不足一千万元的，处五十万元以上一千万元以下罚款；涉及金额一千万元以上的，处涉及金额百分之二十以上二倍以下罚款"⟩
     methods := [.literal]
     conclusion := "有第53、54条行为并致使犯罪所得及其收益被掩饰、隐瞒或者致使恐怖主义融资后果发生的，涉及金额不足一千万元档罚款五十万元以上一千万元以下，一千万元以上档罚款为涉及金额百分之二十以上二倍以下。"
     scopeNote := "只核第55条责令限期改正与以涉及金额一千万元为界的两档罚款区间；情节严重时的限制、禁止业务、停业整顿、吊销经营许可证属裁量事项不建模为必然结论；涉及金额的认定口径属外部事实。"
     externalFacts := ["金融机构是否有本法第五十三条、第五十四条规定的行为并致使犯罪所得及其收益通过本机构得以掩饰、隐瞒，或者致使恐怖主义融资后果发生",
       "涉及金额（整数分）"] },
   fun violation involvedCents =>
     ⟨violation,
      match violation with
      | .established =>
        if involvedCents < 0 then none
        else if involvedCents < 1000000000 then
          some ⟨some 50000000, 1000000000⟩
        else
          some ⟨some ((involvedCents : Rat) / 5),
            2 * (involvedCents : Rat)⟩
      | .negated => none
      | .undetermined => none⟩⟩

theorem article55_correction_iff (violation : FactStatus)
    (involvedCents : Int) :
    (article55.expected violation involvedCents).correctionOrder =
        .established ↔
      violation = .established := by
  simp only [article55]

theorem article55_below_threshold (involvedCents : Int)
    (h0 : 0 ≤ involvedCents) (h : involvedCents < 1000000000) :
    (article55.expected .established involvedCents).fineRange =
      some ⟨some 50000000, 1000000000⟩ := by
  simp only [article55]
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem article55_at_or_above_threshold (involvedCents : Int)
    (h : 1000000000 ≤ involvedCents) :
    (article55.expected .established involvedCents).fineRange =
      some ⟨some ((involvedCents : Rat) / 5),
        2 * (involvedCents : Rat)⟩ := by
  simp only [article55]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem article55_threshold_boundary :
    (article55.expected .established 999999999).fineRange =
        some ⟨some 50000000, 1000000000⟩ ∧
      (article55.expected .established 1000000000).fineRange =
        some ⟨some 200000000, 2000000000⟩ ∧
      (article55.expected .established 0).fineRange =
        some ⟨some 50000000, 1000000000⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [article55]
  grind

theorem article55_invalid_amount_none (involvedCents : Int)
    (h : involvedCents < 0) :
    (article55.expected .established involvedCents).fineRange = none := by
  simp only [article55, h, ↓reduceIte]

theorem article55_undetermined_or_absent_none (involvedCents : Int) :
    (article55.expected .undetermined involvedCents).fineRange = none ∧
      (article55.expected .negated involvedCents).fineRange = none := by
  exact ⟨rfl, rfl⟩

theorem article55_range_ordered (involvedCents : Int)
    (range : FineRange)
    (h : (article55.expected .established involvedCents).fineRange =
      some range) :
    ∃ floor : Rat, range.floorCents = some floor ∧
      floor ≤ range.ceilingCents := by
  by_cases hneg : involvedCents < 0
  · rw [article55_invalid_amount_none involvedCents hneg] at h
    simp at h
  · by_cases hbelow : involvedCents < 1000000000
    · rw [article55_below_threshold involvedCents (by omega) hbelow] at h
      injection h with h'
      subst h'
      exact ⟨50000000, rfl, by grind⟩
    · rw [article55_at_or_above_threshold involvedCents (by omega)] at h
      injection h with h'
      subst h'
      refine ⟨(involvedCents : Rat) / 5, rfl, ?_⟩
      have hrat : (0 : Rat) ≤ (involvedCents : Rat) :=
        Rat.intCast_nonneg.mpr (by omega)
      grind

/-- 责任人员罚则结果：可以不予处罚的可用状态与罚款区间。 -/
@[legal_model] structure ResponsiblePersonPenalty where
  exemptionAvailable : FactStatus
  fineRange : Option FineRange
  deriving DecidableEq

/-- 第56条第1款与第3款：依照本法第五十二条至第五十四条
规定对金融机构进行处罚的，还可以根据情形对负有责任的
董事、监事、高级管理人员或者其他直接责任人员，给予
警告或者处二十万元以下罚款；该等人员能够证明自己已经
勤勉尽责采取反洗钱措施的，可以不予处罚。机构处罚的
条款来源限定为第52至54条，责任人员身份与勤勉尽责证明
各自独立入参。 -/
@[legal_model] def article56Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      ResponsiblePersonPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 56, "1"⟩,
        "国务院反洗钱行政主管部门或者其设区的市级以上派出机构依照本法第五十二条至第五十四条规定对金融机构进行处罚的，还可以根据情形对负有责任的董事、监事、高级管理人员或者其他直接责任人员，给予警告或者处二十万元以下罚款；情节严重的，可以根据情形在职责范围内实施或者建议有关金融管理部门实施取消其任职资格、禁止其从事有关金融行业工作等处罚"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_039", "2025-01-01", 56, "3"⟩,
       "前两款规定的金融机构董事、监事、高级管理人员或者其他直接责任人员能够证明自己已经勤勉尽责采取反洗钱措施的，可以不予处罚"⟩,
       .relatedProvision, "能够证明已经勤勉尽责采取反洗钱措施的责任人员，可以不予处罚。"⟩]
     conclusion := "机构依照第52至54条被处罚且人员负有责任、未证明勤勉尽责时，责任人员罚款上限二十万元；证明勤勉尽责时可以不予处罚。"
     scopeNote := "只核第56条第1款责任人员罚款区间与第3款可以不予处罚的可用状态；警告、取消任职资格、禁止从事有关金融行业工作属裁量事项不建模为必然结论。"
     externalFacts := ["金融机构是否依照本法第五十二条至第五十四条规定被处罚",
       "该人员是否为负有责任的董事、监事、高级管理人员或者其他直接责任人员",
       "该人员是否能够证明自己已经勤勉尽责采取反洗钱措施"] },
   fun punished responsible diligent =>
     ⟨(punished.and responsible).and diligent,
      match punished, responsible, diligent with
      | .established, .established, .negated =>
        some ⟨none, 20000000⟩
      | _, _, _ => none⟩⟩

theorem article56Paragraph1_fine_iff
    (punished responsible diligent : FactStatus) :
    (article56Paragraph1.expected punished responsible diligent).fineRange =
        some ⟨none, 20000000⟩ ↔
      punished = .established ∧ responsible = .established ∧
        diligent = .negated := by
  cases punished <;> cases responsible <;> cases diligent <;> decide

theorem article56Paragraph1_exemption_iff
    (punished responsible diligent : FactStatus) :
    (article56Paragraph1.expected punished responsible diligent).exemptionAvailable =
        .established ↔
      punished = .established ∧ responsible = .established ∧
        diligent = .established := by
  simp only [article56Paragraph1]
  cases punished <;> cases responsible <;> cases diligent <;> decide

theorem article56Paragraph1_undetermined :
    (article56Paragraph1.expected .established .established
        .undetermined).fineRange = none ∧
      (article56Paragraph1.expected .established .undetermined
        .negated).fineRange = none ∧
      (article56Paragraph1.expected .negated .undetermined
        .undetermined).exemptionAvailable = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第56条第2款与第3款：依照本法第五十五条规定对金融
机构进行处罚的，还可以根据情形对负有责任的董事、监事、
高级管理人员或者其他直接责任人员，处二十万元以上
一百万元以下罚款；勤勉尽责证明成立时可以不予处罚。
机构处罚的条款来源限定为第55条，与第1款来源互不替代。 -/
@[legal_model] def article56Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      ResponsiblePersonPenalty) :=
  ⟨{ source := ⟨⟨.registered "cn_05_039", "2025-01-01", 56, "2"⟩,
        "国务院反洗钱行政主管部门或者其设区的市级以上派出机构依照本法第五十五条规定对金融机构进行处罚的，还可以根据情形对负有责任的董事、监事、高级管理人员或者其他直接责任人员，处二十万元以上一百万元以下罚款；情节严重的，可以根据情形在职责范围内实施或者建议有关金融管理部门实施取消其任职资格、禁止其从事有关金融行业工作等处罚"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_039", "2025-01-01", 56, "3"⟩,
       "前两款规定的金融机构董事、监事、高级管理人员或者其他直接责任人员能够证明自己已经勤勉尽责采取反洗钱措施的，可以不予处罚"⟩,
       .relatedProvision, "能够证明已经勤勉尽责采取反洗钱措施的责任人员，可以不予处罚。"⟩]
     conclusion := "机构依照第55条被处罚且人员负有责任、未证明勤勉尽责时，责任人员罚款二十万元以上一百万元以下；证明勤勉尽责时可以不予处罚。"
     scopeNote := "只核第56条第2款责任人员罚款区间与第3款可以不予处罚的可用状态；取消任职资格、禁止从事有关金融行业工作属裁量事项不建模为必然结论。"
     externalFacts := ["金融机构是否依照本法第五十五条规定被处罚",
       "该人员是否为负有责任的董事、监事、高级管理人员或者其他直接责任人员",
       "该人员是否能够证明自己已经勤勉尽责采取反洗钱措施"] },
   fun punished responsible diligent =>
     ⟨(punished.and responsible).and diligent,
      match punished, responsible, diligent with
      | .established, .established, .negated =>
        some ⟨some 20000000, 100000000⟩
      | _, _, _ => none⟩⟩

theorem article56Paragraph2_fine_iff
    (punished responsible diligent : FactStatus) :
    (article56Paragraph2.expected punished responsible diligent).fineRange =
        some ⟨some 20000000, 100000000⟩ ↔
      punished = .established ∧ responsible = .established ∧
        diligent = .negated := by
  cases punished <;> cases responsible <;> cases diligent <;> decide

theorem article56Paragraph2_exemption_iff
    (punished responsible diligent : FactStatus) :
    (article56Paragraph2.expected punished responsible diligent).exemptionAvailable =
        .established ↔
      punished = .established ∧ responsible = .established ∧
        diligent = .established := by
  simp only [article56Paragraph2]
  cases punished <;> cases responsible <;> cases diligent <;> decide

theorem article56Paragraph2_undetermined :
    (article56Paragraph2.expected .established .established
        .undetermined).fineRange = none ∧
      (article56Paragraph2.expected .undetermined .established
        .negated).fineRange = none ∧
      (article56Paragraph2.expected .established .negated
        .undetermined).exemptionAvailable = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第56条两款罚款区间不重叠于下限以下：第1款上限
二十万元恰为第2款下限，机构处罚来源不同则责任人员
罚款档次不同。 -/
theorem article56_tiers_meet_at_twenty_wan :
    (article56Paragraph1.expected .established .established
        .negated).fineRange = some ⟨none, 20000000⟩ ∧
      (article56Paragraph2.expected .established .established
        .negated).fineRange = some ⟨some 20000000, 100000000⟩ := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.AntiMoneyLaundering.PenaltyTiers
