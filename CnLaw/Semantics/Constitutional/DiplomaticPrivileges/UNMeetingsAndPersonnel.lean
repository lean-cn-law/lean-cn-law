import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十四条：联合国及其专门机构会议代表与人员的待遇

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十四条：

来中国参加联合国及其专门机构召开的国际会议的外国代表、临时来中国的联合国及其专门机构的官员和专家、联合国及其专门机构驻中国的代表机构和人员的待遇，按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理。

本模块核验第24条：属于来华参加联合国及其专门机构国际会议的外国代表、临时来华联合国官员专家、联合国驻华代表机构人员之范围 ∧ 待遇按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理 → 第24条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel

open CnLaw CnLaw.Organization

@[legal_model] structure UNMeetingsAndPersonnelFacts where
  /-- 属于来华参加联合国及其专门机构国际会议的外国代表、临时来华联合国官员专家、联合国驻华代表机构人员范围。 -/
  coveredUNRepresentativesOfficialsExpertsOrMissions : FactStatus
  /-- 其待遇按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理。 -/
  treatmentPerInternationalConventionsAndAgreements : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24UNMeetingsAndPersonnel :
    LegalModel (UNMeetingsAndPersonnelFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 24 "1"
       "来中国参加联合国及其专门机构召开的国际会议的外国代表、临时来中国的联合国及其专门机构的官员和专家、联合国及其专门机构驻中国的代表机构和人员的待遇，按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理。"
     methods := [.literal]
     conclusion := "属于第24条列举联合国人员范围 ∧ 其待遇按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理的，第24条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第24条两要件：联合国会议代表、官员专家及驻华代表机构人员的范围与有关国际公约协议适用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于来中国参加联合国及其专门机构国际会议的外国代表、临时来华的联合国官员专家、联合国驻华代表机构和人员，其待遇是否按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理。"] },
   fun f =>
     f.coveredUNRepresentativesOfficialsExpertsOrMissions.and
       f.treatmentPerInternationalConventionsAndAgreements⟩

theorem art24_un_meetings_and_personnel_iff (f : UNMeetingsAndPersonnelFacts) :
    art24UNMeetingsAndPersonnel.expected f = .established ↔
      (f.coveredUNRepresentativesOfficialsExpertsOrMissions = .established ∧
        f.treatmentPerInternationalConventionsAndAgreements = .established) := by
  unfold art24UNMeetingsAndPersonnel
  simp only [FactStatus.and_eq_established_iff]

theorem art24_un_meetings_and_personnel_negated_iff (f : UNMeetingsAndPersonnelFacts) :
    art24UNMeetingsAndPersonnel.expected f = .negated ↔
      (f.coveredUNRepresentativesOfficialsExpertsOrMissions = .negated ∨
        f.treatmentPerInternationalConventionsAndAgreements = .negated) := by
  unfold art24UNMeetingsAndPersonnel
  simp only [FactStatus.and_eq_negated_iff]

theorem art24_un_meetings_and_personnel_edges :
    art24UNMeetingsAndPersonnel.expected ⟨.established, .established⟩ = .established ∧
    art24UNMeetingsAndPersonnel.expected ⟨.negated, .established⟩ = .negated ∧
    art24UNMeetingsAndPersonnel.expected ⟨.established, .negated⟩ = .negated ∧
    art24UNMeetingsAndPersonnel.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24UNMeetingsAndPersonnel.reading.source.provision.article.base,
        art24UNMeetingsAndPersonnel.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel
