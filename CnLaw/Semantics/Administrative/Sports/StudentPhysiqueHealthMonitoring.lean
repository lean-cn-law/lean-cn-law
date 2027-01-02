import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十条：学生体质健康检查与监测评估

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十条：

学校应当建立学生体质健康检查制度。教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。

本模块核验第30条：学校建立学生体质健康检查制度 ∧ 教育、体育和卫生健康行政部门加强对学生体质的监测和评估 → 第30条要求成立。
制度内容与监测评估的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring

open CnLaw CnLaw.Organization

@[legal_model] structure StudentPhysiqueHealthMonitoringFacts where
  /-- 学校应当建立学生体质健康检查制度。 -/
  schoolsEstablishStudentPhysiqueHealthExaminationSystem : FactStatus
  /-- 教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。 -/
  departmentsStrengthenMonitoringAndEvaluationOfStudentPhysique : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30StudentPhysiqueHealthMonitoring :
    LegalModel (StudentPhysiqueHealthMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 30 "1"
       "学校应当建立学生体质健康检查制度。教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。"
     methods := [.literal]
     conclusion := "学校建立学生体质健康检查制度 ∧ 教育、体育和卫生健康行政部门加强对学生体质的监测和评估的，第30条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第30条两要件：健康检查制度及监测评估的认定由外部事实或有权解释核定。"
     externalFacts := ["是否学校建立学生体质健康检查制度，是否教育、体育和卫生健康行政部门加强对学生体质的监测和评估。"] },
   fun f =>
     f.schoolsEstablishStudentPhysiqueHealthExaminationSystem.and
       f.departmentsStrengthenMonitoringAndEvaluationOfStudentPhysique⟩

theorem art30_student_physique_health_monitoring_iff (f : StudentPhysiqueHealthMonitoringFacts) :
    art30StudentPhysiqueHealthMonitoring.expected f = .established ↔
      (f.schoolsEstablishStudentPhysiqueHealthExaminationSystem = .established ∧
        f.departmentsStrengthenMonitoringAndEvaluationOfStudentPhysique = .established) := by
  unfold art30StudentPhysiqueHealthMonitoring
  simp only [FactStatus.and_eq_established_iff]

theorem art30_student_physique_health_monitoring_negated_iff (f : StudentPhysiqueHealthMonitoringFacts) :
    art30StudentPhysiqueHealthMonitoring.expected f = .negated ↔
      (f.schoolsEstablishStudentPhysiqueHealthExaminationSystem = .negated ∨
        f.departmentsStrengthenMonitoringAndEvaluationOfStudentPhysique = .negated) := by
  unfold art30StudentPhysiqueHealthMonitoring
  simp only [FactStatus.and_eq_negated_iff]

theorem art30_student_physique_health_monitoring_edges :
    art30StudentPhysiqueHealthMonitoring.expected ⟨.established, .established⟩ = .established ∧
    art30StudentPhysiqueHealthMonitoring.expected ⟨.negated, .established⟩ = .negated ∧
    art30StudentPhysiqueHealthMonitoring.expected ⟨.established, .negated⟩ = .negated ∧
    art30StudentPhysiqueHealthMonitoring.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30StudentPhysiqueHealthMonitoring.reading.source.provision.article.base,
        art30StudentPhysiqueHealthMonitoring.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.StudentPhysiqueHealthMonitoring
