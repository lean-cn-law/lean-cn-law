import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 民办教育促进法第29至31条 教师的任教资格、学校培训与教职工保障
2018-12-29 第三次修正施行。2026-12-30 核对修正文本及主席令第二十四号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html
https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml

固定同一所学校、同一人和核查期间。输出区分义务缺口和鼓励范围，不推算金额或救济。
-/

namespace CnLaw.Semantics.Administrative.PrivateEducation.TeacherAndStaffSafeguards
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive StaffRule where
  | appointment
  | training
  | security
  | supplement
  deriving Repr, DecidableEq

@[legal_model] def appointmentClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 29) "1"
       "民办学校聘任的教师，应当具有国家规定的任教资格。"
     methods := [.literal]
     conclusion := "民办学校聘任的教师应具备国家规定的任教资格。"
     scopeNote := "资格要求针对所聘教师，不给其他工作人员增设教师资格条件。" },
    [.appointment]⟩

@[legal_model] def appointmentMapping : LegalModel.EnumerationMapping appointmentClause :=
  appointmentClause.mapSingleExplicit
    "民办学校聘任的教师，应当具有国家规定的任教资格" [.appointment]

@[norm_projection] def appointmentProjection :
    LegalModel.EnumerationProjection appointmentClause :=
  appointmentMapping.statement .duty "民办学校聘任的教师"
    (decode := appointmentMapping.decodeExact
      "应当具有国家规定的任教资格"
      "民办学校聘任的教师，应当具有国家规定的任教资格")
    (wrongActors := ["其他工作人员"])

@[legal_model] def trainingClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 30) "1"
       "民办学校应当对教师进行思想品德教育和业务培训。"
     methods := [.literal]
     conclusion := "对教师的教育和培训均由民办学校承担。"
     scopeNote := "不以教师持证代替学校对教师的教育培训。" },
    [.training]⟩

@[legal_model] def trainingMapping : LegalModel.EnumerationMapping trainingClause :=
  trainingClause.mapSingleExplicit
    "民办学校应当对教师进行思想品德教育和业务培训" [.training]

@[norm_projection] def trainingProjection :
    LegalModel.EnumerationProjection trainingClause :=
  trainingMapping.statement .duty "民办学校"
    (decode := trainingMapping.decodeExact
      "应当对教师进行思想品德教育和业务培训"
      "民办学校应当对教师进行思想品德教育和业务培训")
    (wrongActors := ["教师本人"])

@[legal_model] def securityClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 31) "1"
       "民办学校应当依法保障教职工的工资、福利待遇和其他合法权益，并为教职工缴纳社会保险费。"
     methods := [.literal]
     conclusion := "学校须依法保障教职工的待遇和其他合法权益，并为其缴纳社会保险费。"
     scopeNote := "不从补充养老安排推断法定缴费已履行。" },
    [.security]⟩

@[legal_model] def securityMapping : LegalModel.EnumerationMapping securityClause :=
  securityClause.mapSingleExplicit
    "民办学校应当依法保障教职工的工资、福利待遇和其他合法权益，并为教职工缴纳社会保险费" [.security]

@[norm_projection] def securityProjection :
    LegalModel.EnumerationProjection securityClause :=
  securityMapping.statement .duty "民办学校"
    (decode := securityMapping.decodeExact
      "依法保障教职工的工资、福利待遇和其他合法权益，并为教职工缴纳社会保险费"
      "民办学校应当依法保障教职工的工资、福利待遇和其他合法权益，并为教职工缴纳社会保险费")
    (prerequisites := ["依法"])
    (wrongActors := ["学生家长"])

@[legal_model] def supplementClause : LegalModel (List StaffRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 31) "2"
       "国家鼓励民办学校按照国家规定为教职工办理补充养老保险。"
     methods := [.literal]
     conclusion := "国家鼓励学校按国家规定为教职工办理补充养老保险。"
     scopeNote := "本款不直接设定必须办理的义务。" },
    [.supplement]⟩

@[legal_model] def supplementMapping : LegalModel.EnumerationMapping supplementClause :=
  supplementClause.mapSingleExplicit
    "国家鼓励民办学校按照国家规定为教职工办理补充养老保险" [.supplement]

@[norm_projection] def supplementProjection :
    LegalModel.EnumerationProjection supplementClause :=
  supplementMapping.statement .other "国家"
    (decode := supplementMapping.decodeExact
      "鼓励民办学校按照国家规定为教职工办理补充养老保险"
      "国家鼓励民办学校按照国家规定为教职工办理补充养老保险")
    (wrongActors := ["社会保险经办机构"])

example :
    [appointmentClause.expected, trainingClause.expected, securityClause.expected,
     supplementClause.expected].flatten =
     [.appointment, .training, .security, .supplement] := rfl

/-! ## 任教资格与学校的教育培训义务 -/

@[legal_model] structure Roster where
  privateSchool : FactStatus
  teacher : FactStatus
  otherStaff : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def qualificationGap : LegalModel (Roster → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := appointmentClause.reading.source
     methods := [.literal]
     conclusion := "本校聘任的教师不具有国家规定的任教资格时，该任教资格要求未满足。"
     scopeNote := "仅判断此项缺口，不宣告聘任无效。"
     externalFacts := ["民办学校性质、本校教师身份、学校聘任事实、对应该岗位的国家规定资格。"] },
    fun r appointed qualified =>
      r.privateSchool.and (r.teacher.and (appointed.and qualified.not))⟩

theorem qualification_gap_iff (r : Roster) (a q : FactStatus) :
    (qualificationGap.expected r a q = .established ↔
      r.privateSchool = .established ∧ r.teacher = .established ∧
      a = .established ∧ q = .negated) ∧
    (qualificationGap.expected r a q = .negated ↔
      r.privateSchool = .negated ∨ r.teacher = .negated ∨
      a = .negated ∨ q = .established) := by
  simp only [qualificationGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def trainingGap : LegalModel (Roster → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := trainingClause.reading.source
     methods := [.literal]
     conclusion := "对本校教师，思想品德教育或业务培训任一未落实，即有相应缺口。"
     scopeNote := "不另加第29条的聘任证明门槛，不自行规定课时。"
     externalFacts := ["民办学校及本校教师身份、学校对该教师开展思想品德教育和业务培训的事实。"] },
    fun r ethics professional =>
      (r.privateSchool.and r.teacher).and (ethics.and professional).not⟩

theorem training_gap_iff (r : Roster) (m p : FactStatus) :
    (trainingGap.expected r m p = .established ↔
      (r.privateSchool = .established ∧ r.teacher = .established) ∧
      (m = .negated ∨ p = .negated)) ∧
    (trainingGap.expected r m p = .negated ↔
      (r.privateSchool = .negated ∨ r.teacher = .negated) ∨
      (m = .established ∧ p = .established)) := by
  simp only [trainingGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem appointment_pending :
    let r : Roster := ⟨.established, .established, .negated⟩
    qualificationGap.expected r .undetermined .negated = .undetermined ∧
    qualificationGap.expected r .established .undetermined = .undetermined ∧
    trainingGap.expected r .negated .undetermined = .established := by decide

theorem independent_training :
    let r : Roster := ⟨.established, .established, .negated⟩
    qualificationGap.expected r .established .established = .negated ∧
    trainingGap.expected r .established .negated = .established ∧
    trainingGap.expected r .established .undetermined = .undetermined := by decide

/-! ## 依法保障全体教职工，分别核查待遇、其他权益和缴费 -/

@[legal_model] def staffScope : LegalModel (Roster → FactStatus) :=
  ⟨{ source := securityClause.reading.source
     methods := [.literal]
     conclusion := "民办学校教职工包括该校教师和其他教职工。"
     scopeNote := "按同一学校的身份资料判断，不从提供服务直接推定教职工身份。"
     externalFacts := ["民办学校性质、是否为本校教师、是否为本校其他教职工。"] },
    fun r => r.privateSchool.and (r.teacher.or r.otherStaff)⟩

theorem staff_scope_iff (r : Roster) :
    (staffScope.expected r = .established ↔ r.privateSchool = .established ∧
      (r.teacher = .established ∨ r.otherStaff = .established)) ∧
    (staffScope.expected r = .negated ↔ r.privateSchool = .negated ∨
      (r.teacher = .negated ∧ r.otherStaff = .negated)) := by
  simp only [staffScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Treatment where
  wagesSecured : FactStatus
  benefitsSecured : FactStatus
  lawfulInterest : FactStatus
  interestSecured : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def treatmentGap : LegalModel (Roster → Treatment → FactStatus) :=
  ⟨{ source := securityClause.reading.source
     methods := [.literal]
     conclusion := "工资或福利待遇未依法保障，或所查的其他合法权益确未保障，均可形成缺口。"
     scopeNote := "工资、福利各按适用规范核实。其他权益逐项输入，一项排除不代表其他项目都获保障。"
     externalFacts := ["教职工身份、工资和福利保障情况、所查具体其他权益的合法性及保障情况。"] },
    fun r t => (staffScope.expected r).and
      (t.wagesSecured.not.or (t.benefitsSecured.not.or
        (t.lawfulInterest.and t.interestSecured.not)))⟩

theorem treatment_gap_iff (r : Roster) (t : Treatment) :
    treatmentGap.expected r t = .established ↔ staffScope.expected r = .established ∧
      (t.wagesSecured = .negated ∨ t.benefitsSecured = .negated ∨
       (t.lawfulInterest = .established ∧ t.interestSecured = .negated)) := by
  simp only [treatmentGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem treatment_gap_excluded (r : Roster) (t : Treatment) :
    treatmentGap.expected r t = .negated ↔ staffScope.expected r = .negated ∨
      (t.wagesSecured = .established ∧ t.benefitsSecured = .established ∧
       (t.lawfulInterest = .negated ∨ t.interestSecured = .established)) := by
  simp only [treatmentGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem nonteaching_staff :
    let r : Roster := ⟨.established, .negated, .established⟩
    trainingGap.expected r .negated .negated = .negated ∧
    treatmentGap.expected r ⟨.established, .negated, .undetermined, .undetermined⟩ = .established ∧
    treatmentGap.expected r ⟨.established, .established, .undetermined, .negated⟩ = .undetermined ∧
    treatmentGap.expected r ⟨.established, .established, .negated, .negated⟩ = .negated := by decide

@[legal_model] def premiumGap : LegalModel (Roster → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := securityClause.reading.source
     methods := [.literal]
     conclusion := "对本校教职工，本期法定应缴且到期的社会保险费未按要求缴纳，构成该项缺口。"
     scopeNote := "核查特定险种和期间，不从没有缴费凭证推定欠缴。"
     externalFacts := ["教职工身份、本项费用是否依法应缴且已到期、民办学校是否依法缴纳该笔费用。"] },
    fun r due paid => (staffScope.expected r).and (due.and paid.not)⟩

theorem premium_gap_iff (r : Roster) (d p : FactStatus) :
    (premiumGap.expected r d p = .established ↔ staffScope.expected r = .established ∧
      d = .established ∧ p = .negated) ∧
    (premiumGap.expected r d p = .negated ↔ staffScope.expected r = .negated ∨
      d = .negated ∨ p = .established) := by
  simp only [premiumGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem premium_evidence :
    let r : Roster := ⟨.established, .negated, .established⟩
    premiumGap.expected r .negated .negated = .negated ∧
    premiumGap.expected r .undetermined .negated = .undetermined ∧
    premiumGap.expected r .established .undetermined = .undetermined := by decide

@[legal_model] def encouragedPension : LegalModel (Roster → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supplementClause.reading.source
     supporting := [⟨securityClause.reading.source, .relatedProvision, "两款的教职工范围一致。"⟩]
     methods := [.literal]
     conclusion := "学校按国家规定为本校教职工办理的补充养老保险落入国家鼓励范围。"
     scopeNote := "未办理仅排除此项安排，不能据此认定违反第一款的缴费义务。"
     externalFacts := ["教职工身份、学校为其办理补充养老保险的事实、是否符合国家规定。"] },
    fun r arranged compliant => (staffScope.expected r).and (arranged.and compliant)⟩

theorem encouraged_pension_iff (r : Roster) (a c : FactStatus) :
    (encouragedPension.expected r a c = .established ↔ staffScope.expected r = .established ∧
      a = .established ∧ c = .established) ∧
    (encouragedPension.expected r a c = .negated ↔ staffScope.expected r = .negated ∨
      a = .negated ∨ c = .negated) := by
  simp only [encouragedPension, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

theorem no_offset :
    let r : Roster := ⟨.established, .negated, .established⟩
    encouragedPension.expected r .established .established = .established ∧
    premiumGap.expected r .established .negated = .established ∧
    encouragedPension.expected r .negated .undetermined = .negated ∧
    premiumGap.expected r .established .established = .negated ∧
    encouragedPension.expected r .established .undetermined = .undetermined := by decide

theorem staff_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_040", "2018-12-29", ArticleId.ordinary n, p⟩
    [appointmentClause.reading, trainingClause.reading, securityClause.reading,
      supplementClause.reading].map (·.source.provision) =
      [ref 29 "1", ref 30 "1", ref 31 "1", ref 31 "2"] ∧
    encouragedPension.reading.supporting.map (·.source.provision) = [ref 31 "1"] :=
  And.intro rfl rfl

end CnLaw.Semantics.Administrative.PrivateEducation.TeacherAndStaffSafeguards
