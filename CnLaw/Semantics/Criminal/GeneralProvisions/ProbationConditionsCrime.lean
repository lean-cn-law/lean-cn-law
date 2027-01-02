import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十二条：缓刑适用条件

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十二条：

对于被判处拘役、三年以下有期徒刑的犯罪分子，同时符合下列条件的，可以宣告缓刑，对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑：

（一）犯罪情节较轻；

（二）有悔罪表现；

（三）没有再犯罪的危险；

（四）宣告缓刑对所居住社区没有重大不良影响。

本模块按「缓刑条件 → 可以/应当宣告缓刑」核验第72条：
缓刑条件为“被判处拘役、三年以下有期徒刑 ∧ 犯罪情节较轻 ∧ 有悔罪表现 ∧ 没有再犯罪的危险 ∧ 宣告缓刑对所居住社区没有重大不良影响”；
符合以上条件且属于“不满十八周岁的人、怀孕的妇女、已满七十五周岁的人”的，应当宣告缓刑；符合条件但不属于上述三类人员的，可以宣告缓刑（两档互斥）。
第二款禁止令、第三款附加刑、第73条考验期限、第74条排除情形（累犯和犯罪集团的首要分子）不在本模型。

本模块不认定立法缺陷。“犯罪情节较轻”“有悔罪表现”“没有再犯罪的危险”“对所居住社区没有重大不良影响”
“不满十八周岁”“怀孕的妇女”“已满七十五周岁”的认定、缓刑考验期限与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProbationConditions

open CnLaw CnLaw.Organization

/-! ## 一、第72条第一款：缓刑适用条件 -/

@[legal_model] structure ProbationConditionFacts where
  /-- 被判处拘役、三年以下有期徒刑。 -/
  sentencedDetentionOrUpToThreeYears : FactStatus
  /-- 犯罪情节较轻。 -/
  minorCircumstances : FactStatus
  /-- 有悔罪表现。 -/
  showsRemorse : FactStatus
  /-- 没有再犯罪的危险。 -/
  noReoffenseRisk : FactStatus
  /-- 宣告缓刑对所居住社区没有重大不良影响。 -/
  noMajorCommunityImpact : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72ProbationConditions :
    LegalModel (ProbationConditionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
       "对于被判处拘役、三年以下有期徒刑的犯罪分子，同时符合下列条件的，可以宣告缓刑，对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑：（一）犯罪情节较轻；（二）有悔罪表现；（三）没有再犯罪的危险；（四）宣告缓刑对所居住社区没有重大不良影响。"
     methods := [.literal]
     conclusion := "被判处拘役、三年以下有期徒刑 ∧ 犯罪情节较轻 ∧ 有悔罪表现 ∧ 没有再犯罪的危险 ∧ 宣告缓刑对所居住社区没有重大不良影响的，第72条第一款缓刑适用条件成立；任一条件不成立的不成立。"
     scopeNote := "只核第72条第一款缓刑适用条件的五要件合取；第74条排除情形、第73条考验期限与第二款禁止令、第三款附加刑不在本模型。"
     externalFacts := ["是否被判处拘役、三年以下有期徒刑，是否犯罪情节较轻，是否有悔罪表现，是否没有再犯罪的危险，是否对所居住社区没有重大不良影响。"] },
   fun f =>
     ((((f.sentencedDetentionOrUpToThreeYears.and f.minorCircumstances).and
       f.showsRemorse).and f.noReoffenseRisk).and f.noMajorCommunityImpact)⟩

theorem art72_conditions_iff (f : ProbationConditionFacts) :
    art72ProbationConditions.expected f = .established ↔
      (f.sentencedDetentionOrUpToThreeYears = .established ∧
        f.minorCircumstances = .established ∧
        f.showsRemorse = .established ∧
        f.noReoffenseRisk = .established ∧
        f.noMajorCommunityImpact = .established) := by
  unfold art72ProbationConditions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art72_conditions_negated_iff (f : ProbationConditionFacts) :
    art72ProbationConditions.expected f = .negated ↔
      (f.sentencedDetentionOrUpToThreeYears = .negated ∨
        f.minorCircumstances = .negated ∨
        f.showsRemorse = .negated ∨
        f.noReoffenseRisk = .negated ∨
        f.noMajorCommunityImpact = .negated) := by
  unfold art72ProbationConditions
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art72_conditions_edges :
    art72ProbationConditions.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art72ProbationConditions.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art72ProbationConditions.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art72ProbationConditions.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art72ProbationConditions.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art72ProbationConditions.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art72ProbationConditions.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art72ProbationConditions.expected ⟨.established, .established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第72条第一款：可以宣告缓刑与应当宣告缓刑两档 -/

@[legal_model] structure ProbationDispositionFacts where
  /-- 第72条第一款缓刑适用条件成立。 -/
  conditionsSatisfied : FactStatus
  /-- 属于不满十八周岁的人、怀孕的妇女或者已满七十五周岁的人。 -/
  isMinorPregnantOrElderly : FactStatus
  deriving DecidableEq, Repr

/-- 第72条第一款两档处分分量：第一分量为“可以宣告缓刑”（符合条件且不属于三类人员），
第二分量为“应当宣告缓刑”（符合条件且属于三类人员）（两档互斥）。 -/
@[legal_model] def art72DispositionTiers :
    LegalModel (ProbationDispositionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
       "可以宣告缓刑，对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
         "对于被判处拘役、三年以下有期徒刑的犯罪分子，同时符合下列条件的",
         .relatedProvision,
         "第72条第一款以“同时符合下列条件”为前提，其后区分“可以宣告缓刑”与“应当宣告缓刑”两档处分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "缓刑适用条件成立且不属于不满十八周岁的人、怀孕的妇女、已满七十五周岁的人的，可以宣告缓刑；属于上述三类人员的，应当宣告缓刑。"
     scopeNote := "只核第72条第一款“可以宣告缓刑”与“应当宣告缓刑”两档处分的选择；第74条排除情形、第73条考验期限与宣告刑裁量由外部核定。"
     externalFacts := ["第72条第一款缓刑适用条件是否成立，是否属于不满十八周岁的人、怀孕的妇女或者已满七十五周岁的人。"] },
   fun f =>
     (f.conditionsSatisfied.and f.isMinorPregnantOrElderly.not,
      f.conditionsSatisfied.and f.isMinorPregnantOrElderly)⟩

theorem art72_disposition_tiers_iff (f : ProbationDispositionFacts) :
    ((art72DispositionTiers.expected f).1 = .established ↔
      f.conditionsSatisfied = .established ∧ f.isMinorPregnantOrElderly = .negated) ∧
    ((art72DispositionTiers.expected f).2 = .established ↔
      f.conditionsSatisfied = .established ∧ f.isMinorPregnantOrElderly = .established) := by
  unfold art72DispositionTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art72_disposition_tiers_negated_iff (f : ProbationDispositionFacts) :
    ((art72DispositionTiers.expected f).1 = .negated ↔
      f.conditionsSatisfied = .negated ∨ f.isMinorPregnantOrElderly = .established) ∧
    ((art72DispositionTiers.expected f).2 = .negated ↔
      f.conditionsSatisfied = .negated ∨ f.isMinorPregnantOrElderly = .negated) := by
  unfold art72DispositionTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art72_disposition_tiers_exclusive (f : ProbationDispositionFacts) :
    ¬ ((art72DispositionTiers.expected f).1 = .established ∧
        (art72DispositionTiers.expected f).2 = .established) := by
  cases f with
  | mk c s => cases c <;> cases s <;> decide

theorem art72_disposition_tiers_edges :
    (art72DispositionTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art72DispositionTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art72DispositionTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art72DispositionTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art72DispositionTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art72DispositionTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art72DispositionTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art72DispositionTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第72条第一款数值门槛：三年以下有期徒刑区间与年龄阈值 -/

@[legal_model] structure ProbationSentenceRangeFacts where
  /-- 原判有期徒刑刑期（月，1 年 = 12 个月）；被判处拘役者不在本模型的数值域内。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art72SentenceRange :
    LegalModel (ProbationSentenceRangeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
       "对于被判处拘役、三年以下有期徒刑的犯罪分子"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第72条第一款“三年以下有期徒刑”对应有期徒刑月数 6 至 36 个月（含本数）；拘役不在本模型。"
     scopeNote := "只核第72条第一款“三年以下有期徒刑”的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["原判有期徒刑刑期月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art72_sentence_range_iff (f : ProbationSentenceRangeFacts) :
    art72SentenceRange.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art72SentenceRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art72_sentence_range_negated_iff (f : ProbationSentenceRangeFacts) :
    art72SentenceRange.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art72SentenceRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art72_sentence_range_edges :
    art72SentenceRange.expected ⟨5⟩ = .negated ∧
    art72SentenceRange.expected ⟨6⟩ = .established ∧
    art72SentenceRange.expected ⟨36⟩ = .established ∧
    art72SentenceRange.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] structure ProbationAgeFacts where
  /-- 年龄（周岁）。 -/
  ageYears : Nat
  deriving DecidableEq, Repr

/-- 第72条第一款年龄阈值分量：第一分量为“不满十八周岁”，第二分量为“已满七十五周岁”。 -/
@[legal_model] def art72AgeThresholds :
    LegalModel (ProbationAgeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
       "对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑"
     methods := [.literal, .systematic]
     conclusion := "年龄不满十八周岁的属于“不满十八周岁的人”；年龄已满七十五周岁的属于“已满七十五周岁的人”；两者互斥。"
     scopeNote := "只核第72条第一款年龄阈值“不满十八周岁”与“已满七十五周岁”；“怀孕的妇女”不在本模型的年龄阈值内。"
     externalFacts := ["行为人年龄（周岁）。"] },
   fun f =>
     (FactStatus.ofBool (decide (f.ageYears < 18)),
      FactStatus.ofBool (decide (75 ≤ f.ageYears)))⟩

theorem art72_age_thresholds_iff (f : ProbationAgeFacts) :
    ((art72AgeThresholds.expected f).1 = .established ↔ f.ageYears < 18) ∧
    ((art72AgeThresholds.expected f).2 = .established ↔ 75 ≤ f.ageYears) := by
  unfold art72AgeThresholds
  simp [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art72_age_thresholds_negated_iff (f : ProbationAgeFacts) :
    ((art72AgeThresholds.expected f).1 = .negated ↔ 18 ≤ f.ageYears) ∧
    ((art72AgeThresholds.expected f).2 = .negated ↔ f.ageYears < 75) := by
  unfold art72AgeThresholds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art72_age_thresholds_exclusive (f : ProbationAgeFacts) :
    ¬ ((art72AgeThresholds.expected f).1 = .established ∧
        (art72AgeThresholds.expected f).2 = .established) := by
  unfold art72AgeThresholds
  rintro ⟨h1, h2⟩
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq] at h1 h2
  omega

theorem art72_age_thresholds_edges :
    (art72AgeThresholds.expected ⟨17⟩).1 = .established ∧
    (art72AgeThresholds.expected ⟨17⟩).2 = .negated ∧
    (art72AgeThresholds.expected ⟨18⟩).1 = .negated ∧
    (art72AgeThresholds.expected ⟨18⟩).2 = .negated ∧
    (art72AgeThresholds.expected ⟨74⟩).1 = .negated ∧
    (art72AgeThresholds.expected ⟨74⟩).2 = .negated ∧
    (art72AgeThresholds.expected ⟨75⟩).1 = .negated ∧
    (art72AgeThresholds.expected ⟨75⟩).2 = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art72ProbationConditions.reading.source.provision.article.base,
        art72ProbationConditions.reading.source.provision.paragraph),
      (art72DispositionTiers.reading.source.provision.article.base,
        art72DispositionTiers.reading.source.provision.paragraph),
      (art72SentenceRange.reading.source.provision.article.base,
        art72SentenceRange.reading.source.provision.paragraph),
      (art72AgeThresholds.reading.source.provision.article.base,
        art72AgeThresholds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(72, "1"), (72, "1"), (72, "1"), (72, "1")] := rfl

-- 核对档次模型内的辅助法源（同条第一款前提）。
example : art72DispositionTiers.supporting.map
    (fun s => s.provision.article.base) = [72] := rfl
example : art72SentenceRange.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalProbationConditions
