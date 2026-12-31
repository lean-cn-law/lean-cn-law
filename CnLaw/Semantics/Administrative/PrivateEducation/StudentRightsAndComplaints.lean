import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 民办教育促进法第33、43条 受教育者权益、学籍奖惩与申诉处理
2018-12-29 第三次修正并施行。2026-12-30 核对第33、43、67条及主席令第二十四号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html
https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml

对同一受教育者及同一争议，分别核实学校行为、权益侵害、申诉权和有关部门的处理。
-/

namespace CnLaw.Semantics.Administrative.PrivateEducation.StudentRightsAndComplaints
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive SafeguardRule where
  | interests
  | management
  | infringement
  | petition
  | handling
  deriving Repr, DecidableEq

@[legal_model] def interestsClause : LegalModel (List SafeguardRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 33) "1"
       "民办学校依法保障受教育者的合法权益。"
     methods := [.literal]
     conclusion := "民办学校依法保障受教育者的合法权益。"
     scopeNote := "须查明学校与受教育者关系及侵害事实，不能由处分本身推出侵害。" },
    [.interests]⟩

@[legal_model] def interestsMapping : LegalModel.EnumerationMapping interestsClause :=
  interestsClause.mapSingleExplicit
    "民办学校依法保障受教育者的合法权益" [.interests]

@[norm_projection] def interestsProjection :
    LegalModel.EnumerationProjection interestsClause :=
  interestsMapping.statement .duty "民办学校"
    (decode := interestsMapping.decodeExact
      "依法保障受教育者的合法权益"
      "民办学校依法保障受教育者的合法权益")
    (prerequisites := ["依法"])
    (wrongActors := ["受教育者"])

@[legal_model] def managementClause : LegalModel (List SafeguardRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 33) "2"
       "民办学校按照国家规定建立学籍管理制度，对受教育者实施奖励或者处分。"
     methods := [.literal]
     conclusion := "民办学校按国家规定建立学籍管理制度，对受教育者实施奖励或者处分。"
     scopeNote := "分别核实制度建设与具体奖惩行为，不要求每人均受奖惩。" },
    [.management]⟩

@[legal_model] def managementMapping : LegalModel.EnumerationMapping managementClause :=
  managementClause.mapSingleExplicit
    "民办学校按照国家规定建立学籍管理制度，对受教育者实施奖励或者处分" [.management]

@[norm_projection] def managementProjection :
    LegalModel.EnumerationProjection managementClause :=
  managementMapping.statement .duty "民办学校"
    (decode := managementMapping.decodeExact
      "按照国家规定建立学籍管理制度，对受教育者实施奖励或者处分"
      "民办学校按照国家规定建立学籍管理制度，对受教育者实施奖励或者处分")
    (prerequisites := ["按照国家规定"])
    (wrongActors := ["亲属"])

/-- 第43条句首的侵害前提在国家法库中存于申诉权记录的条件栏。
此处逐字映射前提，后文用同一前提核对申诉权，不把前提当作独立的规范结论。 -/
@[legal_model] def infringementClause : LegalModel (List SafeguardRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 43) "1"
       "民办学校侵犯受教育者的合法权益"
     methods := [.literal]
     conclusion := "民办学校侵犯受教育者的合法权益是本条申诉权的前提。"
     scopeNote := "区分权益侵害与当事人已经提出的侵权主张。" },
    [.infringement]⟩

@[legal_model] def infringementMapping : LegalModel.EnumerationMapping infringementClause :=
  infringementClause.mapSingleExplicit
    "民办学校侵犯受教育者的合法权益" [.infringement]

@[legal_model] def petitionClause : LegalModel (List SafeguardRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 43) "1"
       "受教育者及其亲属有权向教育行政部门和其他有关部门申诉"
     methods := [.literal]
     conclusion := "民办学校侵犯受教育者合法权益时，受教育者及其亲属可向教育行政部门和其他有关部门申诉。"
     scopeNote := "按同一侵害事项与所涉主体核查，提出申诉与权利成立分别判断。" },
    [.petition]⟩

@[legal_model] def petitionMapping : LegalModel.EnumerationMapping petitionClause :=
  petitionClause.mapSingleExplicit
    "受教育者及其亲属有权向教育行政部门和其他有关部门申诉" [.petition]

@[norm_projection] def petitionProjection :
    LegalModel.EnumerationProjection petitionClause :=
  petitionMapping.statement .right "受教育者及其亲属"
    (decode := petitionMapping.decodeExact
      "向教育行政部门和其他有关部门申诉"
      "受教育者及其亲属有权向教育行政部门和其他有关部门申诉")
    (prerequisites := ["民办学校侵犯受教育者的合法权益"])
    (wrongActors := ["无关人员"])

@[legal_model] def handlingClause : LegalModel (List SafeguardRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (ArticleId.ordinary 43) "1"
       "有关部门应当及时予以处理。"
     methods := [.literal]
     conclusion := "收到本条所涉申诉的有关部门应当及时处理。"
     scopeNote := "按实际提出并到达的申诉核实，不自行设定统一天数。" },
    [.handling]⟩

@[legal_model] def handlingMapping : LegalModel.EnumerationMapping handlingClause :=
  handlingClause.mapSingleExplicit
    "有关部门应当及时予以处理" [.handling]

@[norm_projection] def handlingProjection :
    LegalModel.EnumerationProjection handlingClause :=
  handlingMapping.statement .duty "有关部门"
    (decode := handlingMapping.decodeExact
      "及时予以处理"
      "有关部门应当及时予以处理")
    (prerequisites := ["受教育者及其亲属提出申诉"])
    (wrongActors := ["被申诉学校"])

example :
    [interestsClause.expected, managementClause.expected, infringementClause.expected,
     petitionClause.expected, handlingClause.expected].flatten =
     [.interests, .management, .infringement, .petition, .handling] := rfl

/-! ## 第33条 同一学校、受教育者及所涉事项 -/

@[legal_model] structure Dispute where
  privateSchool : FactStatus
  learnerOfSchool : FactStatus
  infringement : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def rightsGap : LegalModel (Dispute → FactStatus) :=
  ⟨{ source := interestsClause.reading.source
     methods := [.literal]
     conclusion := "民办学校侵害本校受教育者合法权益，构成权益保障缺口。"
     scopeNote := "仅核已发生侵害这一条路径，不穷尽保障义务。"
     externalFacts := ["是否民办学校，受教育者与该校的关系，该校是否侵犯其合法权益。"] },
    fun d => (d.privateSchool.and d.learnerOfSchool).and d.infringement⟩

theorem rights_gap_iff (d : Dispute) :
    rightsGap.expected d = .established ↔
      (d.privateSchool = .established ∧ d.learnerOfSchool = .established) ∧
      d.infringement = .established := by
  simp only [rightsGap, FactStatus.and_eq_established_iff]

theorem rights_gap_excluded (d : Dispute) :
    rightsGap.expected d = .negated ↔
      (d.privateSchool = .negated ∨ d.learnerOfSchool = .negated) ∨
      d.infringement = .negated := by
  simp only [rightsGap, FactStatus.and_eq_negated_iff]

@[legal_model] def registerGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := managementClause.reading.source
     methods := [.literal]
     conclusion := "民办学校未建立学籍管理制度或制度不符合国家规定。"
     scopeNote := "就制度本身核实，具体奖惩是否合法另查。"
     externalFacts := ["是否民办学校，是否建立学籍管理制度，制度是否符合国家规定。"] },
    fun school system conforms => school.and (system.and conforms).not⟩

theorem register_gap_iff (s x c : FactStatus) :
    registerGap.expected s x c = .established ↔
      s = .established ∧ (x = .negated ∨ c = .negated) := by
  simp only [registerGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem register_gap_excluded (s x c : FactStatus) :
    registerGap.expected s x c = .negated ↔
      s = .negated ∨ (x = .established ∧ c = .established) := by
  simp only [registerGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def measureGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := managementClause.reading.source
     methods := [.literal]
     conclusion := "民办学校对本校受教育者实施的一项奖励或处分不符合国家规定。"
     scopeNote := "就具体措施查验，不推导对每一名受教育者均须采取措施。"
     externalFacts := ["是否民办学校，受教育者与该校的关系，所涉措施是否奖励、处分，是否符合国家规定。"] },
    fun school learner reward sanction accords =>
      ((school.and learner).and (reward.or sanction)).and accords.not⟩

theorem measure_gap_iff (s l r p a : FactStatus) :
    measureGap.expected s l r p a = .established ↔
      ((s = .established ∧ l = .established) ∧
        (r = .established ∨ p = .established)) ∧ a = .negated := by
  simp only [measureGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem measure_gap_excluded (s l r p a : FactStatus) :
    measureGap.expected s l r p a = .negated ↔
      ((s = .negated ∨ l = .negated) ∨ (r = .negated ∧ p = .negated)) ∨
      a = .established := by
  simp only [measureGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem management_paths_diverge :
    registerGap.expected .established .negated .undetermined = .established ∧
    measureGap.expected .established .established .negated .negated .undetermined = .negated ∧
    registerGap.expected .established .established .established = .negated ∧
    measureGap.expected .established .established .established .negated .negated =
      .established ∧
    measureGap.expected .established .established .negated .established .undetermined =
      .undetermined := by decide

/-! ## 第43条 申诉权与接到申诉以后的处理 -/

@[legal_model] structure Route where
  learner : FactStatus
  relative : FactStatus
  educationDepartment : FactStatus
  otherRelevant : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def complaintRight : LegalModel (Dispute → Route → FactStatus) :=
  ⟨{ source := petitionClause.reading.source
     methods := [.literal, .systematic]
     conclusion := "学校侵害受教育者合法权益时，本人或其亲属可向教育行政部门或其他有关部门申诉。"
     scopeNote := "评价选定的申诉人和部门，不以已经提出申诉为条件，不排除其他法律规定的救济。"
     externalFacts := ["第33条所涉学校、受教育者关系和侵害事实，申诉人是否本人或其亲属，部门身份与职掌。"] },
    fun d r => (rightsGap.expected d).and
      ((r.learner.or r.relative).and (r.educationDepartment.or r.otherRelevant))⟩

theorem complaint_right_iff (d : Dispute) (r : Route) :
    complaintRight.expected d r = .established ↔
      ((d.privateSchool = .established ∧ d.learnerOfSchool = .established) ∧
        d.infringement = .established) ∧
      ((r.learner = .established ∨ r.relative = .established) ∧
        (r.educationDepartment = .established ∨ r.otherRelevant = .established)) := by
  simp only [complaintRight, rightsGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem complaint_right_excluded (d : Dispute) (r : Route) :
    complaintRight.expected d r = .negated ↔
      ((d.privateSchool = .negated ∨ d.learnerOfSchool = .negated) ∨
        d.infringement = .negated) ∨
      ((r.learner = .negated ∧ r.relative = .negated) ∨
        (r.educationDepartment = .negated ∧ r.otherRelevant = .negated)) := by
  simp only [complaintRight, rightsGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff]

@[legal_model] def handlingGap :
    LegalModel (Dispute → Route → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := handlingClause.reading.source
     methods := [.literal, .systematic]
     conclusion := "有关部门接到本条所涉申诉后未及时处理。"
     scopeNote := "按所提侵权申诉核查处理，不以事先查明侵害为门槛，不预判处理结果或设定固定日数。"
     externalFacts := ["民办学校和受教育者关系，申诉人及部门身份，针对该校侵害其权益的申诉是否已提出并到达。",
       "结合具体适用的程序和证据，处理是否及时。"] },
    fun d r received timely =>
      ((d.privateSchool.and d.learnerOfSchool).and
        ((r.learner.or r.relative).and (r.educationDepartment.or r.otherRelevant))).and
        (received.and timely.not)⟩

theorem handling_gap_iff (d : Dispute) (r : Route) (f t : FactStatus) :
    handlingGap.expected d r f t = .established ↔
      ((d.privateSchool = .established ∧ d.learnerOfSchool = .established) ∧
        ((r.learner = .established ∨ r.relative = .established) ∧
         (r.educationDepartment = .established ∨ r.otherRelevant = .established))) ∧
      (f = .established ∧ t = .negated) := by
  simp only [handlingGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem handling_gap_excluded (d : Dispute) (r : Route) (f t : FactStatus) :
    handlingGap.expected d r f t = .negated ↔
      ((d.privateSchool = .negated ∨ d.learnerOfSchool = .negated) ∨
        ((r.learner = .negated ∧ r.relative = .negated) ∨
         (r.educationDepartment = .negated ∧ r.otherRelevant = .negated))) ∨
      (f = .negated ∨ t = .established) := by
  simp only [handlingGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem handling_independent_of_merits (d : Dispute) (r : Route) (f t x y : FactStatus) :
    handlingGap.expected { d with infringement := x } r f t =
      handlingGap.expected { d with infringement := y } r f t := rfl

theorem sanction_and_pending_merits :
    let d : Dispute := ⟨.established, .established, .undetermined⟩
    let r : Route := ⟨.established, .negated, .established, .negated⟩
    measureGap.expected .established .established .negated .established .negated = .established ∧
    complaintRight.expected d r = .undetermined ∧
    handlingGap.expected d r .established .negated = .established ∧
    handlingGap.expected d r .established .undetermined = .undetermined := by decide

theorem relative_can_complain_before_filing :
    let d : Dispute := ⟨.established, .established, .established⟩
    let r : Route := ⟨.negated, .established, .negated, .established⟩
    complaintRight.expected d r = .established ∧
    handlingGap.expected d r .negated .negated = .negated ∧
    complaintRight.expected d { r with relative := .negated } = .negated ∧
    complaintRight.expected d { r with otherRelevant := .negated } = .negated ∧
    handlingGap.expected d r .established .established = .negated := by decide

theorem petition_condition_is_infringement :
    petitionProjection.prerequisites = [infringementClause.reading.source.quotation] := rfl

theorem complaint_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_040", "2018-12-29", ArticleId.ordinary n, p⟩
    [interestsClause.reading, managementClause.reading, infringementClause.reading,
     petitionClause.reading, handlingClause.reading].map (·.source.provision) =
      [ref 33 "1", ref 33 "2", ref 43 "1", ref 43 "1", ref 43 "1"] := rfl

end CnLaw.Semantics.Administrative.PrivateEducation.StudentRightsAndComplaints
