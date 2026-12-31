import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十七条：刑事责任年龄

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十七条：

已满十六周岁的人犯罪，应当负刑事责任。

已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。

已满十二周岁不满十四周岁的人，犯故意杀人、故意伤害罪，致人死亡或者以特别残忍手段致人重伤造成严重残疾，情节恶劣，经最高人民检察院核准追诉的，应当负刑事责任。

对依照前三款规定追究刑事责任的不满十八周岁的人，应当从轻或者减轻处罚。

因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。

本模块按「年龄区间 + 条件 → 法律后果」核验第17条五款：
第一款：已满十六周岁（16 ≤ 年龄）∧ 犯罪 → 应当负刑事责任；
第二款：已满十四周岁不满十六周岁（14 ≤ 年龄 < 16）∧ 犯八类罪之一 → 应当负刑事责任；
第三款：已满十二周岁不满十四周岁（12 ≤ 年龄 < 14）∧ 犯故意杀人、故意伤害罪 ∧ 致人死亡或者以特别残忍手段致人重伤造成严重残疾 ∧ 情节恶劣 ∧ 经最高人民检察院核准追诉 → 应当负刑事责任；
第四款：依照前三款规定追究刑事责任 ∧ 不满十八周岁（年龄 < 18）→ 应当从轻或者减轻处罚；
第五款：因不满十六周岁（年龄 < 16）不予刑事处罚 → 责令管教；∧ 在必要的时候 → 依法进行专门矫治教育。

本模块不认定立法缺陷。“故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪”“特别残忍手段”“严重残疾”“情节恶劣”“最高人民检察院核准追诉”“父母或者其他监护人”“必要的时候”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAgeOfCriminalResponsibility

open CnLaw CnLaw.Organization

/-! ## 一、第17条第一款：已满十六周岁的人犯罪 -/

@[legal_model] structure AgeAndCrimeFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 犯罪。 -/
  commitsCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para1Liability :
    LegalModel (AgeAndCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "1"
       "已满十六周岁的人犯罪，应当负刑事责任。"
     methods := [.literal]
     conclusion := "已满十六周岁（16 ≤ 年龄）∧ 犯罪的，第17条第一款应当负刑事责任；二要件之一不成立的不适用。"
     scopeNote := "只核第17条第一款“已满十六周岁的人犯罪”：“犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否犯罪。"] },
   fun f => f.commitsCrime.and (FactStatus.ofBool (decide (16 ≤ f.ageYears)))⟩

theorem art17_para1_iff (f : AgeAndCrimeFacts) :
    art17Para1Liability.expected f = .established ↔
      f.commitsCrime = .established ∧ 16 ≤ f.ageYears := by
  unfold art17Para1Liability
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_para1_negated_iff (f : AgeAndCrimeFacts) :
    art17Para1Liability.expected f = .negated ↔
      f.commitsCrime = .negated ∨ f.ageYears < 16 := by
  unfold art17Para1Liability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para1_edges :
    art17Para1Liability.expected ⟨15, .established⟩ = .negated ∧
    art17Para1Liability.expected ⟨16, .established⟩ = .established ∧
    art17Para1Liability.expected ⟨17, .established⟩ = .established ∧
    art17Para1Liability.expected ⟨16, .negated⟩ = .negated ∧
    art17Para1Liability.expected ⟨16, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第17条第二款：已满十四周岁不满十六周岁犯八类罪 -/

@[legal_model] structure Age14To16Facts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪之一。 -/
  commitsListedCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para2Liability :
    LegalModel (Age14To16Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "2"
       "已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。"
     methods := [.literal]
     conclusion := "已满十四周岁不满十六周岁（14 ≤ 年龄 < 16）∧ 犯八类罪之一的，第17条第二款应当负刑事责任；二要件之一不成立的不适用。"
     scopeNote := "只核第17条第二款“已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪”：“犯罪”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否犯所列八类罪之一。"] },
   fun f =>
     f.commitsListedCrime.and
       (FactStatus.ofBool (decide (14 ≤ f.ageYears ∧ f.ageYears < 16)))⟩

theorem art17_para2_iff (f : Age14To16Facts) :
    art17Para2Liability.expected f = .established ↔
      f.commitsListedCrime = .established ∧ (14 ≤ f.ageYears ∧ f.ageYears < 16) := by
  unfold art17Para2Liability
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_para2_negated_iff (f : Age14To16Facts) :
    art17Para2Liability.expected f = .negated ↔
      f.commitsListedCrime = .negated ∨ (f.ageYears < 14 ∨ 16 ≤ f.ageYears) := by
  unfold art17Para2Liability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para2_edges :
    art17Para2Liability.expected ⟨13, .established⟩ = .negated ∧
    art17Para2Liability.expected ⟨14, .established⟩ = .established ∧
    art17Para2Liability.expected ⟨15, .established⟩ = .established ∧
    art17Para2Liability.expected ⟨16, .established⟩ = .negated ∧
    art17Para2Liability.expected ⟨14, .negated⟩ = .negated := by
  decide

/-! ## 三、第17条第三款：已满十二周岁不满十四周岁犯故意杀人、故意伤害罪经核准追诉 -/

@[legal_model] structure Age12To14Facts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 犯故意杀人、故意伤害罪。 -/
  commitsIntentionalHomicideOrInjury : FactStatus
  /-- 致人死亡或者以特别残忍手段致人重伤造成严重残疾。 -/
  causesDeathOrSevereDisabilityByCruelMeans : FactStatus
  /-- 情节恶劣。 -/
  heinousCircumstances : FactStatus
  /-- 经最高人民检察院核准追诉。 -/
  approvedBySupremePeopleProcuratorate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para3Liability :
    LegalModel (Age12To14Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "3"
       "已满十二周岁不满十四周岁的人，犯故意杀人、故意伤害罪，致人死亡或者以特别残忍手段致人重伤造成严重残疾，情节恶劣，经最高人民检察院核准追诉的，应当负刑事责任。"
     methods := [.literal]
     conclusion := "已满十二周岁不满十四周岁（12 ≤ 年龄 < 14）∧ 犯故意杀人、故意伤害罪 ∧ 致人死亡或者以特别残忍手段致人重伤造成严重残疾 ∧ 情节恶劣 ∧ 经最高人民检察院核准追诉的，第17条第三款应当负刑事责任；五要件之一不成立的不适用。"
     scopeNote := "只核第17条第三款的要件：“故意杀人、故意伤害罪”“特别残忍手段”“严重残疾”“情节恶劣”“最高人民检察院核准追诉”的认定由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否犯故意杀人、故意伤害罪，是否致人死亡或者以特别残忍手段致人重伤造成严重残疾，是否情节恶劣，是否经最高人民检察院核准追诉。"] },
   fun f =>
     ((((f.commitsIntentionalHomicideOrInjury.and
        f.causesDeathOrSevereDisabilityByCruelMeans).and
       f.heinousCircumstances).and
      f.approvedBySupremePeopleProcuratorate).and
      (FactStatus.ofBool (decide (12 ≤ f.ageYears ∧ f.ageYears < 14))))⟩

theorem art17_para3_iff (f : Age12To14Facts) :
    art17Para3Liability.expected f = .established ↔
      (f.commitsIntentionalHomicideOrInjury = .established ∧
        f.causesDeathOrSevereDisabilityByCruelMeans = .established ∧
        f.heinousCircumstances = .established ∧
        f.approvedBySupremePeopleProcuratorate = .established ∧
        (12 ≤ f.ageYears ∧ f.ageYears < 14)) := by
  unfold art17Para3Liability
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art17_para3_negated_iff (f : Age12To14Facts) :
    art17Para3Liability.expected f = .negated ↔
      (f.commitsIntentionalHomicideOrInjury = .negated ∨
        f.causesDeathOrSevereDisabilityByCruelMeans = .negated ∨
        f.heinousCircumstances = .negated ∨
        f.approvedBySupremePeopleProcuratorate = .negated ∨
        (f.ageYears < 12 ∨ 14 ≤ f.ageYears)) := by
  unfold art17Para3Liability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para3_edges :
    art17Para3Liability.expected ⟨11, .established, .established, .established, .established⟩ = .negated ∧
    art17Para3Liability.expected ⟨12, .established, .established, .established, .established⟩ = .established ∧
    art17Para3Liability.expected ⟨13, .established, .established, .established, .established⟩ = .established ∧
    art17Para3Liability.expected ⟨14, .established, .established, .established, .established⟩ = .negated ∧
    art17Para3Liability.expected ⟨12, .negated, .established, .established, .established⟩ = .negated ∧
    art17Para3Liability.expected ⟨12, .established, .established, .established, .negated⟩ = .negated := by
  decide

/-! ## 四、第17条第四款：不满十八周岁的人从轻或者减轻处罚 -/

@[legal_model] structure AgeUnder18Facts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 依照前三款规定追究刑事责任。 -/
  heldLiableUnderParagraphsOneToThree : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para4Leniency :
    LegalModel (AgeUnder18Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "4"
       "对依照前三款规定追究刑事责任的不满十八周岁的人，应当从轻或者减轻处罚。"
     methods := [.literal]
     conclusion := "依照前三款规定追究刑事责任 ∧ 不满十八周岁（年龄 < 18）的，第17条第四款应当从轻或者减轻处罚；二要件之一不成立的不适用。"
     scopeNote := "只核第17条第四款“依照前三款规定追究刑事责任的不满十八周岁的人”：“依照前三款规定追究刑事责任”与从轻或者减轻处罚的具体裁量由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否依照前三款规定追究刑事责任。"] },
   fun f =>
     f.heldLiableUnderParagraphsOneToThree.and
       (FactStatus.ofBool (decide (f.ageYears < 18)))⟩

theorem art17_para4_iff (f : AgeUnder18Facts) :
    art17Para4Leniency.expected f = .established ↔
      f.heldLiableUnderParagraphsOneToThree = .established ∧ f.ageYears < 18 := by
  unfold art17Para4Leniency
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_para4_negated_iff (f : AgeUnder18Facts) :
    art17Para4Leniency.expected f = .negated ↔
      f.heldLiableUnderParagraphsOneToThree = .negated ∨ 18 ≤ f.ageYears := by
  unfold art17Para4Leniency
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para4_edges :
    art17Para4Leniency.expected ⟨17, .established⟩ = .established ∧
    art17Para4Leniency.expected ⟨18, .established⟩ = .negated ∧
    art17Para4Leniency.expected ⟨17, .negated⟩ = .negated ∧
    art17Para4Leniency.expected ⟨19, .established⟩ = .negated := by
  decide

/-! ## 五、第17条第五款：因不满十六周岁不予刑事处罚的管教与专门矫治教育 -/

@[legal_model] structure AgeUnder16NotPunishedFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 不予刑事处罚。 -/
  notPunishedCriminally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para5DisciplineOrder :
    LegalModel (AgeUnder16NotPunishedFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "5"
       "因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。"
     methods := [.literal]
     conclusion := "因不满十六周岁（年龄 < 16）不予刑事处罚的，第17条第五款责令其父母或者其他监护人加以管教；二要件之一不成立的不适用。"
     scopeNote := "只核第17条第五款“因不满十六周岁不予刑事处罚”的责令管教要件：“父母或者其他监护人”的认定与管教的具体方式由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否不予刑事处罚。"] },
   fun f =>
     f.notPunishedCriminally.and
       (FactStatus.ofBool (decide (f.ageYears < 16)))⟩

theorem art17_para5_discipline_order_iff (f : AgeUnder16NotPunishedFacts) :
    art17Para5DisciplineOrder.expected f = .established ↔
      f.notPunishedCriminally = .established ∧ f.ageYears < 16 := by
  unfold art17Para5DisciplineOrder
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art17_para5_discipline_order_negated_iff (f : AgeUnder16NotPunishedFacts) :
    art17Para5DisciplineOrder.expected f = .negated ↔
      f.notPunishedCriminally = .negated ∨ 16 ≤ f.ageYears := by
  unfold art17Para5DisciplineOrder
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para5_discipline_order_edges :
    art17Para5DisciplineOrder.expected ⟨15, .established⟩ = .established ∧
    art17Para5DisciplineOrder.expected ⟨16, .established⟩ = .negated ∧
    art17Para5DisciplineOrder.expected ⟨15, .negated⟩ = .negated := by
  decide

@[legal_model] structure AgeUnder16NecessaryFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  /-- 不予刑事处罚。 -/
  notPunishedCriminally : FactStatus
  /-- 在必要的时候。 -/
  whenNecessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Para5SpecialCorrection :
    LegalModel (AgeUnder16NecessaryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "5"
       "因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。"
     methods := [.literal]
     conclusion := "因不满十六周岁（年龄 < 16）不予刑事处罚 ∧ 在必要的时候的，第17条第五款依法进行专门矫治教育；三要件之一不成立的不适用。"
     scopeNote := "只核第17条第五款“在必要的时候，依法进行专门矫治教育”的要件：“在必要的时候”与专门矫治教育的具体实施由外部事实或有权解释核定。"
     externalFacts := ["年龄（周岁），是否不予刑事处罚，是否在必要的时候。"] },
   fun f =>
     (f.notPunishedCriminally.and (FactStatus.ofBool (decide (f.ageYears < 16)))).and
       f.whenNecessary⟩

theorem art17_para5_special_correction_iff (f : AgeUnder16NecessaryFacts) :
    art17Para5SpecialCorrection.expected f = .established ↔
      f.notPunishedCriminally = .established ∧ f.ageYears < 16 ∧
        f.whenNecessary = .established := by
  unfold art17Para5SpecialCorrection
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art17_para5_special_correction_negated_iff (f : AgeUnder16NecessaryFacts) :
    art17Para5SpecialCorrection.expected f = .negated ↔
      f.notPunishedCriminally = .negated ∨ 16 ≤ f.ageYears ∨
        f.whenNecessary = .negated := by
  unfold art17Para5SpecialCorrection
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art17_para5_special_correction_edges :
    art17Para5SpecialCorrection.expected ⟨15, .established, .established⟩ = .established ∧
    art17Para5SpecialCorrection.expected ⟨16, .established, .established⟩ = .negated ∧
    art17Para5SpecialCorrection.expected ⟨15, .established, .negated⟩ = .negated ∧
    art17Para5SpecialCorrection.expected ⟨15, .negated, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17Para1Liability.reading.source.provision.article.base,
        art17Para1Liability.reading.source.provision.paragraph),
      (art17Para2Liability.reading.source.provision.article.base,
        art17Para2Liability.reading.source.provision.paragraph),
      (art17Para3Liability.reading.source.provision.article.base,
        art17Para3Liability.reading.source.provision.paragraph),
      (art17Para4Leniency.reading.source.provision.article.base,
        art17Para4Leniency.reading.source.provision.paragraph),
      (art17Para5DisciplineOrder.reading.source.provision.article.base,
        art17Para5DisciplineOrder.reading.source.provision.paragraph),
      (art17Para5SpecialCorrection.reading.source.provision.article.base,
        art17Para5SpecialCorrection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1"), (17, "2"), (17, "3"), (17, "4"), (17, "5"), (17, "5")] := rfl

end CnLaw.Semantics.CriminalAgeOfCriminalResponsibility
