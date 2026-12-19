import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-
# 中华人民共和国标准化法：标准编号义务与撤销编号衔接（第24、34、39、40、42条）

法源：中华人民共和国标准化法（2017年11月4日修订，2018年1月1日起施行；全国骨架
law_id `cn_05_007`，`CnLawNational.S.Economic.S007`）。公开官方来源：国家法律法规数据库
https://flk.npc.gov.cn/ ，核对日期 2026-12-15。

本模块依次核验：
- 第24条：标准应当按编号规则编号，编号规则由国务院标准化行政主管部门制定并公布；
- 第34条：有关行政主管部门未依法编号、复审、备案时，由国务院标准化行政主管部门要求说明情况并限期改正；
- 第39条第2款：社会团体、企业制定的标准违反第21条第1款、第22条第1款时的限期改正与废止后果；
- 第40条第1款：有关行政主管部门未依法编号、备案且未按第34条改正时，撤销编号或者公告废止未备案标准；
- 第42条：社会团体、企业未依法对团体标准、企业标准编号时的责令限期改正、撤销相关标准编号与公示。

共用口径：义务与后果触发事实以三值 `FactStatus` 表示，未知事实不强行肯定或否定；
“撤销相关标准编号”以符号 `revocationObjectPresent` 表示是否存在可被撤销的编号。全部候选解释
使用 `Interpretation.Candidate` 且状态均为 `unverified`，不进入现行规则集。

未建模边界：不判断“标准”技术内容、不判断编号规则具体内容、不计算罚款金额、不判断具体
机关现实职权归属；其他法律、行政法规或地方性法规是否另设后果属外部事实，不在本条模型内。
待法学复核：第42条对从未编号情形撤销编号无标的的衔接线索（d3d44b7017e4）。
-/
namespace CnLaw.Semantics.Standardization
open CnLaw CnLaw.Organization

/-! ## 第24条：标准编号义务与编号规则 -/

@[legal_source] def art24 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2018-01-01", 24, "1"⟩
  quotation := "标准应当按照编号规则进行编号。标准的编号规则由国务院标准化行政主管部门制定并公布。"

/-- 第24条核验输入：标准是否存在、主管部门是否具备规则制定公布职权均属外部核定事实。 -/
@[legal_model] structure NumberingRuleCase where
  standardExists : FactStatus
  ruleAuthority : FactStatus

/-- 第24条输出：编号义务与规则制定公布义务分别列出，不把标准存在直接推成已依法编号。 -/
@[legal_model] structure NumberingRuleOutcome where
  dutyToNumber : FactStatus
  ruleMakingDuty : FactStatus

@[legal_model] def numberingRule (c : NumberingRuleCase) : NumberingRuleOutcome :=
  { dutyToNumber := c.standardExists
    ruleMakingDuty := c.ruleAuthority }

@[legal_model] def numberingRuleBinding : LegalModel (NumberingRuleCase → NumberingRuleOutcome) :=
  ⟨{ source := art24, methods := [.literal]
     conclusion := "标准存在即触发按编号规则编号的义务；规则制定公布义务只由国务院标准化行政主管部门承担（第24条第一款第一句、第二句）。"
     scopeNote := "仅判断两项义务的触发，不判断是否已实际编号或编号规则是否已公布。"
     externalFacts := ["标准存在、主体是否国务院标准化行政主管部门。"] },
   numberingRule⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem numberingRule_iff (c : NumberingRuleCase) :
    ((numberingRule c).dutyToNumber = .established ↔ c.standardExists = .established) ∧
    ((numberingRule c).ruleMakingDuty = .established ↔ c.ruleAuthority = .established) := by
  rcases c with ⟨s, a⟩
  cases s <;> cases a <;> decide

/-! ## 第34条：编号、复审、备案缺失时的限期改正 -/

@[legal_source] def art34 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2018-01-01", 34, "1"⟩
  quotation := "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号、复审或者备案的，国务院标准化行政主管部门应当要求其说明情况，并限期改正。"

/-- 第34条输入：主体为国务院有关行政主管部门或设区的市级以上地方标准化行政主管部门。 -/
@[legal_model] structure Art34Case where
  agencySubject : FactStatus
  failedNumbering : FactStatus
  failedReview : FactStatus
  failedFiling : FactStatus

/-- 第34条输出：只有三项欠缺之一成立且主体适格时才要求说明情况并限期改正。 -/
@[legal_model] def explainAndCorrect (c : Art34Case) : FactStatus :=
  FactStatus.and c.agencySubject
    (FactStatus.or c.failedNumbering (FactStatus.or c.failedReview c.failedFiling))

@[legal_model] def explainAndCorrectBinding : LegalModel (Art34Case → FactStatus) :=
  ⟨{ source := art34, methods := [.literal]
     conclusion := "国务院标准化行政主管部门对三类未依法履行编号、复审或备案职责的机关，应当要求说明情况并限期改正。"
     scopeNote := "仅判断第34条触发，不判断后续第40条撤销编号或废止标准。"
     externalFacts := ["主体范围、编号/复审/备案各欠缺事实。"] },
   explainAndCorrect⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem explainAndCorrect_iff (c : Art34Case) :
    explainAndCorrect c = .established ↔
      c.agencySubject = .established ∧
        (c.failedNumbering = .established ∨ c.failedReview = .established ∨
          c.failedFiling = .established) := by
  rcases c with ⟨s, n, r, f⟩
  cases s <;> cases n <;> cases r <;> cases f <;> decide

/-! ## 第39条第2款：团体标准、企业标准实质违法的废止后果 -/

@[legal_source] def art39p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2018-01-01", 39, "2"⟩
  quotation := "社会团体、企业制定的标准不符合本法第二十一条第一款、第二十二条第一款规定的，由标准化行政主管部门责令限期改正；逾期不改正的，由省级以上人民政府标准化行政主管部门废止相关标准，并在标准信息公共服务平台上公示。"

/-- 第39条第2款输入：标准属于社会团体或企业制定，且不符合第21条第1款或第22条第1款。 -/
@[legal_model] structure Art39Case where
  groupOrEnterpriseStandard : FactStatus
  substantiveViolation : FactStatus
  orderedToCorrect : FactStatus
  deadlineExpired : FactStatus
  corrected : FactStatus

/-- 第39条第2款输出：责令改正与逾期废止、公示分开，废止针对“相关标准”而非编号。 -/
@[legal_model] structure Art39Outcome where
  orderDue : FactStatus
  abolitionDue : FactStatus
  publicNoticeDue : FactStatus

@[legal_model] def standardAbolition (c : Art39Case) : Art39Outcome :=
  let orderDue := FactStatus.and c.groupOrEnterpriseStandard c.substantiveViolation
  let abolitionDue :=
    FactStatus.and
      (FactStatus.and (FactStatus.and orderDue c.orderedToCorrect) c.deadlineExpired)
      (FactStatus.not c.corrected)
  { orderDue := orderDue
    abolitionDue := abolitionDue
    publicNoticeDue := abolitionDue }

@[legal_model] def standardAbolitionBinding :
    LegalModel (Art39Case → Art39Outcome) :=
  ⟨{ source := art39p2, methods := [.literal]
     conclusion := "团体标准、企业标准不符合第21条第1款或第22条第1款，先责令限期改正；逾期不改正即由省级以上部门废止相关标准并公示。"
     scopeNote := "仅判断第39条第2款，不把本款废止标准移植到第42条编号欠缺情形。"
     externalFacts := ["标准制定主体、是否符合第21条第1款/第22条第1款、是否已责令及改正情况。"] },
   standardAbolition⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem standardAbolition_iff (c : Art39Case) :
    (standardAbolition c).abolitionDue = .established ↔
      c.groupOrEnterpriseStandard = .established ∧ c.substantiveViolation = .established ∧
      c.orderedToCorrect = .established ∧ c.deadlineExpired = .established ∧
      c.corrected = .negated := by
  rcases c with ⟨g, v, o, d, k⟩
  cases g <;> cases v <;> cases o <;> cases d <;> cases k <;> decide

/-! ## 第40条第1款：机关标准未编号或备案的撤销编号与废止替代 -/

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2018-01-01", 40, "1"⟩
  quotation := "国务院有关行政主管部门、设区的市级以上地方人民政府标准化行政主管部门未依照本法规定对标准进行编号或者备案，又未依照本法第三十四条的规定改正的，由国务院标准化行政主管部门撤销相关标准编号或者公告废止未备案标准；对负有责任的领导人员和直接责任人员依法给予处分。"

/-- 第40条第1款输入：区分“未编号”与“未备案”，因后者对应公告废止未备案标准的替代路径。 -/
@[legal_model] structure Art40Case where
  agencySubject : FactStatus
  failedNumbering : FactStatus
  failedFiling : FactStatus
  correctedUnderArt34 : FactStatus
  hasNumber : FactStatus

/-- 第40条第1款输出：并列两种法定处理路径，并保留处分触发。 -/
@[legal_model] structure Art40Outcome where
  condition : FactStatus
  revokeNumberRoute : FactStatus
  abolishUnfiledRoute : FactStatus
  disciplineDue : FactStatus
  revokeExecutable : FactStatus

@[legal_model] def agencyStandardRemedy (c : Art40Case) : Art40Outcome :=
  let failure := FactStatus.or c.failedNumbering c.failedFiling
  let condition := FactStatus.and
    (FactStatus.and c.agencySubject failure) (FactStatus.not c.correctedUnderArt34)
  { condition := condition
    revokeNumberRoute := condition
    abolishUnfiledRoute := FactStatus.and condition c.failedFiling
    disciplineDue := condition
    revokeExecutable := FactStatus.and condition c.hasNumber }

@[legal_model] def agencyStandardRemedyBinding :
    LegalModel (Art40Case → Art40Outcome) :=
  ⟨{ source := art40p1, methods := [.literal, .systematic]
     supporting := [⟨art34, .relatedProvision, "改正前置指向第34条要求说明情况并限期改正。"⟩]
     conclusion := "未依法编号或者备案且未按第34条改正时，国务院标准化行政主管部门可撤销相关标准编号或者公告废止未备案标准；责任人员依法处分。"
     scopeNote := "仅判断第40条第1款，尤其保留未备案标准公告废止替代路径，不与第42条混同。"
     externalFacts := ["机关主体适格、未编号/未备案事实、第34条改正情况、是否存在编号。"] },
   agencyStandardRemedy⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem agencyStandardRemedy_iff (c : Art40Case) :
    (agencyStandardRemedy c).abolishUnfiledRoute = .established ↔
      c.agencySubject = .established ∧
        (c.failedNumbering = .established ∨ c.failedFiling = .established) ∧
        c.correctedUnderArt34 = .negated ∧ c.failedFiling = .established := by
  rcases c with ⟨s, n, f, k, h⟩
  cases s <;> cases n <;> cases f <;> cases k <;> cases h <;> decide

/-! ## 第42条：社会团体、企业标准未依法编号的撤销编号与解释候选 -/

@[legal_source] def art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_007", "2018-01-01", 42, "1"⟩
  quotation := "社会团体、企业未依照本法规定对团体标准或者企业标准进行编号的，由标准化行政主管部门责令限期改正；逾期不改正的，由省级以上人民政府标准化行政主管部门撤销相关标准编号，并在标准信息公共服务平台上公示。"

/-- 第42条输入。`hasNumber` 与 `irregularNumber` 分开，以区分“从未编号”与“有编号但不合规”。 -/
@[legal_model] structure NumberingCase where
  /-- 该标准属于社会团体、企业制定的团体标准或者企业标准。 -/
  coveredStandard : FactStatus
  /-- 已由主管部门责令限期改正。 -/
  orderedToCorrect : FactStatus
  /-- 限期已经届满。 -/
  deadlineExpired : FactStatus
  /-- 在限期内已改正。 -/
  corrected : FactStatus
  /-- 该标准存在可被撤销的编号。 -/
  hasNumber : FactStatus
  /-- 存在编号但编号不符合编号规则。 -/
  irregularNumber : FactStatus

/-- 第42条输出。`noObjectBranch` 是规范触发状态标记：撤销条件成立但不存在编号标的；
不是缺陷定性结论。`abolitionRoute` 仅记录本条文义是否给出废止标准替代路径。 -/
@[legal_model] structure NumberingOutcome where
  orderDue : FactStatus
  revocationDue : FactStatus
  revocationObjectPresent : FactStatus
  revocationExecutable : FactStatus
  noObjectBranch : FactStatus
  publicNoticeDue : FactStatus
  abolitionRouteInArt42 : FactStatus

/-- `broad = false`：把“未依照本法规定编号”限缩解释为从未编号；
`broad = true`：把有编号但不合编号规则也纳入。两种读法均保留，不默认择一。 -/
@[legal_model] def numberRevocation (broad : Bool) (c : NumberingCase) : NumberingOutcome :=
  let unlawful :=
    if broad then
      FactStatus.and c.coveredStandard
        (FactStatus.or (FactStatus.not c.hasNumber) c.irregularNumber)
    else FactStatus.and c.coveredStandard (FactStatus.not c.hasNumber)
  let overdueUncorrected :=
    FactStatus.and (FactStatus.and c.orderedToCorrect c.deadlineExpired)
      (FactStatus.not c.corrected)
  let revocationDue := FactStatus.and unlawful overdueUncorrected
  { orderDue := unlawful
    revocationDue := revocationDue
    revocationObjectPresent := c.hasNumber
    revocationExecutable := FactStatus.and revocationDue c.hasNumber
    noObjectBranch := FactStatus.and revocationDue (FactStatus.not c.hasNumber)
    publicNoticeDue := revocationDue
    abolitionRouteInArt42 := .negated }

@[legal_model] def numberRevocationBinding :
    LegalModel (Bool → NumberingCase → NumberingOutcome) :=
  ⟨{ source := art42, methods := [.literal, .systematic]
     supporting :=
       [⟨art24, .relatedProvision, "第24条要求按编号规则编号，故“未依法编号”存在从未编号与编号不合规两种理解。"⟩,
        ⟨art40p1, .relatedProvision, "机关标准未编号或未备案的法条并列撤销编号与公告废止未备案标准，可供体系对照。"⟩,
        ⟨art39p2, .relatedProvision, "团体、企业标准实体违法时第39条第2款直接规定废止相关标准。"⟩]
     conclusion := "第42条先责令限期改正，逾期不改正由省级以上部门撤销相关标准编号并公示；条文以编号存在为撤销标的，未列公告废止标准替代路径。"
     scopeNote := "只判断第42条义务与后果触发状态，不判断其他法律、行政法规或地方性法规是否另设后果，也不把 noObjectBranch 作为缺陷定性。"
     assumptions := ["broad 参数仅区分两类候选文义读法，不代表有权解释。"]
     externalFacts := ["标准属于团体标准或企业标准、编号是否存在、编号是否合规、责令与限期改正事实。"] },
   numberRevocation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem numberRevocation_iff (broad : Bool) (c : NumberingCase) :
    (numberRevocation broad c).revocationDue = .established ↔
      (if broad then c.coveredStandard.and (c.hasNumber.not.or c.irregularNumber)
       else c.coveredStandard.and c.hasNumber.not) = .established ∧
      c.orderedToCorrect = .established ∧ c.deadlineExpired = .established ∧
      c.corrected = .negated := by
  rcases c with ⟨g, o, d, k, h, ir⟩
  cases g <;> cases o <;> cases d <;> cases k <;> cases h <;> cases ir <;>
    cases broad <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
从未编号且逾期不改正时，撤销条件成立但没有编号标的；第42条文义不提供废止标准路径。 -/
theorem neverNumbered_noObject (c : NumberingCase)
    (hCovered : c.coveredStandard = .established)
    (hNoNumber : c.hasNumber = .negated)
    (hOrder : c.orderedToCorrect = .established)
    (hExpired : c.deadlineExpired = .established)
    (hNotCorrected : c.corrected = .negated) :
    let o := numberRevocation true c
    o.revocationDue = .established ∧ o.revocationObjectPresent = .negated ∧
      o.revocationExecutable = .negated ∧ o.noObjectBranch = .established ∧
      o.abolitionRouteInArt42 = .negated := by
  rcases c with ⟨g, o, d, k, h, ir⟩
  simp only at hCovered hNoNumber hOrder hExpired hNotCorrected
  subst hCovered; subst hNoNumber; subst hOrder; subst hExpired; subst hNotCorrected
  cases ir <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
从未编号且未进入逾期阶段时，不因第42条发生撤销，仍保留限期改正义务。 -/
theorem neverNumbered_beforeDeadline (c : NumberingCase)
    (hCovered : c.coveredStandard = .established)
    (hNoNumber : c.hasNumber = .negated)
    (hExpired : c.deadlineExpired = .negated) :
    (numberRevocation true c).orderDue = .established ∧
      (numberRevocation true c).revocationDue = .negated := by
  rcases c with ⟨g, o, d, k, h, ir⟩
  simp only at hCovered hNoNumber hExpired
  subst hCovered; subst hNoNumber; subst hExpired
  cases o <;> cases k <;> cases ir <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。
两种候选文义在“有编号但不合规则”情形产生分歧：宽读法撤销条件成立，窄读法不成立。 -/
theorem readings_diverge_on_irregular :
    (numberRevocation false
      ⟨.established, .established, .established, .negated, .established, .established⟩).revocationDue =
        .negated ∧
    (numberRevocation true
      ⟨.established, .established, .established, .negated, .established, .established⟩).revocationDue =
        .established := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：分别改变编号存在、限期届满和改正事实，核对撤销与无标的触发的临界响应。 -/
theorem numberRevocation_examples :
    let base : NumberingCase :=
      ⟨.established, .established, .established, .negated, .negated, .negated⟩
    (numberRevocation true base).noObjectBranch = .established ∧
    (numberRevocation true { base with hasNumber := .established }).noObjectBranch = .negated ∧
    (numberRevocation true { base with hasNumber := .established, irregularNumber := .established }).revocationExecutable =
      .established ∧
    (numberRevocation true { base with deadlineExpired := .negated }).revocationDue = .negated ∧
    (numberRevocation true { base with corrected := .established }).revocationDue = .negated ∧
    (numberRevocation true { base with hasNumber := .undetermined }).noObjectBranch = .undetermined ∧
    (numberRevocation true { base with coveredStandard := .negated }).orderDue = .negated := by
  decide

/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

@[legal_model] def narrowNumberingCandidate : Interpretation.Candidate NumberingCase :=
  { id := "std-numbering-narrow"
    provisionId := "cn_05_007:2018-01-01:42.1"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国标准化法第42条文义"
               effectiveDate := some 20180101
               scopeNote := "仅用于候选解释对照，不等同于有权解释。" }
    status := .unverified
    applies := fun c => c.coveredStandard = .established
    holds := fun c => (numberRevocation false c).revocationDue = .established }

@[legal_model] def broadNumberingCandidate : Interpretation.Candidate NumberingCase :=
  { id := "std-numbering-broad"
    provisionId := "cn_05_007:2018-01-01:42.1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国标准化法第42条文义并结合第24条编号规则"
               effectiveDate := some 20180101
               scopeNote := "把有编号但不合编号规则纳入“未依法编号”的候选读法，尚未核定。" }
    status := .unverified
    applies := fun c => c.coveredStandard = .established
    holds := fun c => (numberRevocation true c).revocationDue = .established }

@[legal_model] def abolitionProposalCandidate : Interpretation.Candidate NumberingCase :=
  { id := "std-numbering-abolition-proposal"
    provisionId := "cn_05_007:2018-01-01:42.1"
    methods := [.purposive, .systematic]
    basis := { kind := .counterfactualOrDraft
               sourceTitle := "待法学复核的废止标准替代路径假设"
               scopeNote := "非现行规则，不主张第42条已经规定废止标准；仅提出与第39、40条衔接的复核问题。" }
    status := .unverified
    applies := fun c => c.coveredStandard = .established ∧ c.hasNumber = .negated
    holds := fun c => (numberRevocation true c).noObjectBranch = .established }

/-- 三种候选读法：狭义的从未编号、广义的未依法编号、以及待核证的废止标准补位方案。
全部登记为 `unverified`，不表示任何有权解释已经采纳。 -/
@[legal_model] def numberInterpretationCandidates :
    List (Interpretation.Candidate NumberingCase) :=
  [narrowNumberingCandidate, broadNumberingCandidate, abolitionProposalCandidate]

@[legal_model] def numberCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate NumberingCase)) :=
  ⟨{ source := art42, methods := [.literal, .systematic, .purposive]
     supporting :=
       [⟨art24, .relatedProvision, "编号规则义务为“未依法编号”的文义边界提供体系背景。"⟩,
        ⟨art39p2, .relatedProvision, "实体违法情形规定废止标准，供对照研究但非移植依据。"⟩]
     conclusion := "第42条“未依法编号”和“撤销相关标准编号”存在狭义与广义理解，且从未编号时撤销标的缺失；是否应补充废止标准路径须由法学复核判断。"
     scopeNote := "候选列表仅用于争点登记，全部 unverified，不进入现行规则集，不作缺陷定性。"
     externalFacts := ["是否有权解释、配套规范或修法动向，均未在本模型内核定。"] },
   fun _ => numberInterpretationCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
三个候选解释全部为 unverified，均不进入现行规则集。 -/
theorem candidates_all_unverified :
    numberInterpretationCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
窄读法与宽读法在“有编号但不合规”的同一事实上作出相反撤销判断。 -/
theorem candidate_interpretations_disagree :
    Interpretation.DisagreeOn
      (fun c : NumberingCase => c.coveredStandard = .established ∧
        c.hasNumber = .established ∧ c.irregularNumber = .established ∧
        c.orderedToCorrect = .established ∧ c.deadlineExpired = .established ∧
        c.corrected = .negated)
      narrowNumberingCandidate.holds broadNumberingCandidate.holds := by
  refine ⟨⟨.established, .established, .established, .negated, .established, .established⟩, ?_, ?_⟩
  · decide
  · right
    constructor
    · simp only [broadNumberingCandidate, numberRevocation]
      decide
    · simp only [narrowNumberingCandidate, numberRevocation]
      decide

end CnLaw.Semantics.Standardization
