import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 顶替入学与让人代考的停考依据

《教育法》2021-04-29 修正，2021-04-30 施行，第77条第2至4款、第79条第4项。
先对同一个人的行为分别取证，再核对各自的停考依据。仅比较明文后果，
不将某款没有列举停考当成零年处罚，也不计算并罚或推断案情轻重。
-/

namespace CnLaw.Semantics.Education.Admission
open CnLaw CnLaw.Organization

@[legal_source] def directText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", ⟨77, 0⟩, "2"⟩
  quotation := "盗用、冒用他人身份，顶替他人取得的入学资格的，由教育行政部门或者其他有关行政部门责令撤销入学资格，并责令停止参加相关国家教育考试二年以上五年以下；"

/-- 一次核验只看一个人的行为。分开记录本人顶替他人、出借本人资格及组织指使行为。 -/
@[legal_model] structure Conduct where
  misusedIdentity : FactStatus
  displacedOther : FactStatus
  colluded : FactStatus
  allowedUseOfOwnIdentity : FactStatus
  ownPlaceTaken : FactStatus
  organizedSubstitution : FactStatus
  directedSubstitution : FactStatus

/-- 第2款的撤销入学资格命令与停考命令共享这一触发条件。 -/
@[legal_model] def direct (c : Conduct) : FactStatus :=
  c.misusedIdentity.and c.displacedOther

@[legal_model] def directRule : LegalModel (Conduct → FactStatus) :=
  ⟨{ source := directText
     methods := [.literal]
     conclusion := "本人盗用或冒用身份并顶替他人入学资格，触发撤销资格和二至五年停考命令。"
     scopeNote := "本项不处理已获证书、公职或其他后果。"
     externalFacts := ["身份盗用或冒用及其与实际顶替之间的对应关系。"] },
   direct⟩

theorem direct_iff (c : Conduct) :
    direct c = .established ↔
      c.misusedIdentity = .established ∧ c.displacedOther = .established :=
  FactStatus.and_eq_established_iff _ _

@[legal_source] def lenderText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", ⟨77, 0⟩, "3"⟩
  quotation := "与他人串通，允许他人冒用本人身份，顶替本人取得的入学资格的，由教育行政部门或者其他有关行政部门责令停止参加相关国家教育考试一年以上三年以下；有违法所得的，没收违法所得；"

/-- 两项依次为本款停考与没收条件，违法所得须来自该行为。 -/
@[legal_model] def lender (c : Conduct) (gain : FactStatus) : FactStatus × FactStatus :=
  let acted := c.colluded.and (c.allowedUseOfOwnIdentity.and c.ownPlaceTaken)
  (acted, acted.and gain)

@[legal_model] def lenderRule : LegalModel (Conduct → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := lenderText
     methods := [.literal]
     conclusion := "串通允许冒用并被顶替，责令停考一至三年。只有没收另以有违法所得为前提。"
     scopeNote := "区分被冒用与串通出借，不据顶替事实倒推本人同意。"
     externalFacts := ["串通、同意冒用和本人入学资格被顶替的关联事实，相关违法所得。"] },
   lender⟩

theorem lender_iff (c : Conduct) (g : FactStatus) :
    ((lender c g).1 = .established ↔ c.colluded = .established ∧
      c.allowedUseOfOwnIdentity = .established ∧ c.ownPlaceTaken = .established) ∧
    ((lender c g).2 = .established ↔ (lender c g).1 = .established ∧ g = .established) := by
  simp only [lender, FactStatus.and_eq_established_iff, and_self, iff_self]

@[legal_source] def organizerText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", ⟨77, 0⟩, "4"⟩
  quotation := "组织、指使盗用或者冒用他人身份，顶替他人取得的入学资格的，有违法所得的，没收违法所得；属于公职人员的，依法给予处分；"

/-- 组织、指使均指本款完整的顶替入学行为，不能仅据一般组织活动认定。
返回该款的没收条件、处分条件，公职身份与违法所得各自查明。 -/
@[legal_model] def organizer (c : Conduct) (gain official : FactStatus) : FactStatus × FactStatus :=
  let acted := c.organizedSubstitution.or c.directedSubstitution
  (acted.and gain, acted.and official)

@[legal_model] def organizerRule :
    LegalModel (Conduct → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := organizerText
     methods := [.literal]
     conclusion := "组织或指使顶替的，违法所得须没收，公职人员须处分。两条件相互独立。"
     scopeNote := "不从本款推断有停考命令，不排除其他法律责任。"
     externalFacts := ["是否组织或指使所述顶替行为，本行为违法所得及公职身份。"] },
   organizer⟩

theorem organizer_iff (c : Conduct) (g p : FactStatus) :
    let acts := c.organizedSubstitution = .established ∨ c.directedSubstitution = .established
    ((organizer c g p).1 = .established ↔ acts ∧ g = .established) ∧
    ((organizer c g p).2 = .established ↔ acts ∧ p = .established) := by
  have h (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp [organizer, FactStatus.and_eq_established_iff, h]

@[legal_source] def examText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", ⟨79, 0⟩, "1"⟩
  quotation := "组织考试的教育考试机构可以取消其相关考试资格或者考试成绩；情节严重的，由教育行政部门责令停止参加相关国家教育考试一年以上三年以下；"

@[legal_source] def proxyText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", ⟨79, 0⟩, "1"⟩
  quotation := "（四）让他人代替自己参加考试的；"

/-- 第一项为取消资格或成绩的裁量入口，第二项为教育行政部门责令停考的条件。 -/
@[legal_model] def exam (candidate usedProxy serious : FactStatus) : FactStatus × FactStatus :=
  let cheating := candidate.and usedProxy
  (cheating, cheating.and serious)

@[legal_model] def examRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := examText
     methods := [.literal]
     supporting := [⟨proxyText, .relatedProvision, "只选取同条第（四）项的行为。"⟩]
     conclusion := "在国家教育考试中让人代考，考试机构有取消资格或成绩的裁量，责令停考另需情节严重。"
     scopeNote := "评价让人代考的考生，不评价代考人及本条其他行为。"
     externalFacts := ["国家教育考试中的考生身份、让人代考行为及该行为的严重性。"] },
   exam⟩

theorem exam_iff (k x s : FactStatus) :
    ((exam k x s).1 = .established ↔ k = .established ∧ x = .established) ∧
    ((exam k x s).2 = .established ↔
      (k = .established ∧ x = .established) ∧ s = .established) := by
  simp [exam, FactStatus.and_eq_established_iff]

/-- 校验拟议停考年限，年数用分子、分母精确表示。分母为零不作任何期限推断。
三项依次核第77条第2款、同条第3款和第79条第4项各自的范围。 -/
@[legal_model] def duration (c : Conduct) (candidate usedProxy serious : FactStatus)
    (num den : Nat) : FactStatus × FactStatus × FactStatus :=
  if den = 0 then (.undetermined, .undetermined, .undetermined)
  else
    let longer := FactStatus.ofBool (decide (2 * den ≤ num ∧ num ≤ 5 * den))
    let shorter := FactStatus.ofBool (decide (den ≤ num ∧ num ≤ 3 * den))
    ((direct c).and longer, (lender c .undetermined).1.and shorter,
      (exam candidate usedProxy serious).2.and shorter)

@[legal_model] def durationRule : LegalModel (Conduct → FactStatus → FactStatus → FactStatus →
    Nat → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := directText
     methods := [.literal, .systematic]
     supporting := [⟨lenderText, .relatedProvision, "同条出借行为有独立期限。"⟩,
       ⟨organizerText, .relatedProvision, "第4款未明列停考，不向该款移用其他款的区间。"⟩,
       ⟨examText, .relatedProvision, "第79条严重情节有独立期限。"⟩,
       ⟨proxyText, .relatedProvision, "限定为让他人代考的行为。"⟩]
     conclusion := "分别检验三处停考明文的触发与闭区间。仅组织指使本身不提供上述任何一项依据。"
     scopeNote := "只比较拟议年数是否落入明文区间，不判断期限粒度、起算日、竞合和实际执行。"
     externalFacts := ["各行为与主体、严重性须独立取证，年数按非负有理数输入。"] },
   duration⟩

/-- 第2款与第3款的端点由不同的下限和上限控制。 -/
theorem direct_duration (c : Conduct) (k x s : FactStatus) (n d : Nat) :
    (duration c k x s n d).1 = .established ↔
      d ≠ 0 ∧ direct c = .established ∧ 2 * d ≤ n ∧ n ≤ 5 * d := by
  by_cases h : d = 0
  · simp [duration, h]
  · have yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
    simp [duration, h, FactStatus.and_eq_established_iff, yes]

theorem lender_duration (c : Conduct) (k x s : FactStatus) (n d : Nat) :
    (duration c k x s n d).2.1 = .established ↔
      d ≠ 0 ∧ (lender c .undetermined).1 = .established ∧ d ≤ n ∧ n ≤ 3 * d := by
  by_cases h : d = 0
  · simp [duration, h]
  · have yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
    simp [duration, h, FactStatus.and_eq_established_iff, yes]

theorem exam_duration (c : Conduct) (k x s : FactStatus) (n d : Nat) :
    (duration c k x s n d).2.2 = .established ↔
      d ≠ 0 ∧ (exam k x s).2 = .established ∧ d ≤ n ∧ n ≤ 3 * d := by
  by_cases h : d = 0
  · simp [duration, h]
  · have yes (v : Bool) : FactStatus.ofBool v = .established ↔ v = true := by cases v <;> decide
    simp [duration, h, FactStatus.and_eq_established_iff, yes]

/-- 否定另外两种入学行为时，第79条的该项停考依据仅随代考行为的严重性变化。 -/
theorem independent_exam_ground (c : Conduct)
    (hd : direct c = .negated) (hl : (lender c .undetermined).1 = .negated)
    (s : FactStatus) :
    duration c .established .established s 1 1 = (.negated, .negated, s) := by
  cases s <;> simp [duration, hd, hl, exam, FactStatus.ofBool, FactStatus.and]

/-- 把组织行为单独确立，不推出顶替、出借或让人代考。三种行为均排除时，
得到下列三个区间均不适用的见证。没收违法所得仍有独立依据。 -/
theorem organizer_witness (n d : Nat) (h : d ≠ 0) :
    let c : Conduct := ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated⟩
    organizer c .established .negated = (.established, .negated) ∧
    duration c .established .negated .undetermined n d = (.negated, .negated, .negated) := by
  simp [organizer, duration, h, direct, lender, exam, FactStatus.and, FactStatus.or]

/-- 有组织行为不排除亲自顶替。只替换一个入学事实就改变第2款结论。 -/
example :
    let c : Conduct := ⟨.established, .undetermined, .negated, .negated, .negated, .established, .negated⟩
    (duration c .established .negated .negated 2 1).1 = .undetermined ∧
    (duration { c with displacedOther := .established } .established .negated .negated 2 1).1 =
      .established ∧
    (duration c .established .negated .negated 199 100).1 = .negated := by decide

example :
    let c : Conduct := ⟨.negated, .negated, .established, .established, .established, .negated, .negated⟩
    (lender c .undetermined) = (.established, .undetermined) ∧
    (duration c .negated .negated .negated 3 1).2.1 = .established ∧
    (duration c .negated .negated .negated 301 100).2.1 = .negated ∧
    duration c .negated .negated .negated 1 0 = (.undetermined, .undetermined, .undetermined) := by decide

end CnLaw.Semantics.Education.Admission
