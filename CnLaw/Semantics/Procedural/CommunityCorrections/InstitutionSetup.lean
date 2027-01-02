import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第九条：社区矫正机构的设置、审批与司法所委托

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第九条：

县级以上地方人民政府根据需要设置社区矫正机构，负责社区矫正工作的具体实施。社区矫正机构的设置和撤销，由县级以上地方人民政府司法行政部门提出意见，按照规定的权限和程序审批。

司法所根据社区矫正机构的委托，承担社区矫正相关工作。

本模块核验第9条的三组要件：
机构设置与实施：县级以上地方人民政府根据需要 ∧ 设置社区矫正机构 ∧ 负责社区矫正工作的具体实施 → 第9条第一款第一句要求成立；
设置与撤销审批：县级以上地方人民政府司法行政部门就设置和撤销提出意见 ∧ 按照规定的权限和程序审批 → 第9条第一款第二句要求成立；
司法所委托：司法所 ∧ 根据社区矫正机构的委托 ∧ 承担社区矫正相关工作 → 第9条第二款要求成立。
“县级以上地方人民政府”“根据需要”“社区矫正机构”“规定的权限和程序”“司法所”“委托”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.InstitutionSetup

open CnLaw CnLaw.Organization

/-! ## 一、第9条第一款第一句：设置社区矫正机构并负责具体实施 -/

@[legal_model] structure InstitutionSetupFacts where
  /-- 县级以上地方人民政府根据需要。 -/
  localGovernmentAtOrAboveCountyLevelAsNeeded : FactStatus
  /-- 设置社区矫正机构。 -/
  establishesCommunityCorrectionInstitution : FactStatus
  /-- 负责社区矫正工作的具体实施。 -/
  responsibleForSpecificImplementation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9InstitutionSetup :
    LegalModel (InstitutionSetupFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 9 "1"
       "县级以上地方人民政府根据需要设置社区矫正机构，负责社区矫正工作的具体实施。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府根据需要 ∧ 设置社区矫正机构 ∧ 负责社区矫正工作的具体实施的，第9条第一款第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第9条第一款第一句设置机构与具体实施的三要件：“县级以上地方人民政府”“根据需要”“社区矫正机构”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府根据需要，是否设置社区矫正机构，是否负责社区矫正工作的具体实施。"] },
   fun f =>
     (f.localGovernmentAtOrAboveCountyLevelAsNeeded.and
        f.establishesCommunityCorrectionInstitution).and
       f.responsibleForSpecificImplementation⟩

theorem art9_institution_setup_iff (f : InstitutionSetupFacts) :
    art9InstitutionSetup.expected f = .established ↔
      (f.localGovernmentAtOrAboveCountyLevelAsNeeded = .established ∧
        f.establishesCommunityCorrectionInstitution = .established ∧
        f.responsibleForSpecificImplementation = .established) := by
  unfold art9InstitutionSetup
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_institution_setup_negated_iff (f : InstitutionSetupFacts) :
    art9InstitutionSetup.expected f = .negated ↔
      (f.localGovernmentAtOrAboveCountyLevelAsNeeded = .negated ∨
        f.establishesCommunityCorrectionInstitution = .negated ∨
        f.responsibleForSpecificImplementation = .negated) := by
  unfold art9InstitutionSetup
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_institution_setup_edges :
    art9InstitutionSetup.expected ⟨.established, .established, .established⟩ = .established ∧
    art9InstitutionSetup.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art9InstitutionSetup.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art9InstitutionSetup.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art9InstitutionSetup.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第9条第一款第二句：设置和撤销的意见与审批 -/

@[legal_model] structure InstitutionApprovalFacts where
  /-- 县级以上地方人民政府司法行政部门就设置和撤销提出意见。 -/
  justiceDepartmentProposesOpinionOnEstablishmentOrRevocation : FactStatus
  /-- 按照规定的权限和程序审批。 -/
  approvesAccordingToAuthorityAndProcedure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9InstitutionApproval :
    LegalModel (InstitutionApprovalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 9 "1"
       "社区矫正机构的设置和撤销，由县级以上地方人民政府司法行政部门提出意见，按照规定的权限和程序审批。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府司法行政部门就设置和撤销提出意见 ∧ 按照规定的权限和程序审批的，第9条第一款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第9条第一款第二句设置和撤销的意见与审批二要件：“县级以上地方人民政府司法行政部门”“规定的权限和程序”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否县级以上地方人民政府司法行政部门就社区矫正机构的设置和撤销提出意见，是否按照规定的权限和程序审批。"] },
   fun f =>
     f.justiceDepartmentProposesOpinionOnEstablishmentOrRevocation.and
       f.approvesAccordingToAuthorityAndProcedure⟩

theorem art9_institution_approval_iff (f : InstitutionApprovalFacts) :
    art9InstitutionApproval.expected f = .established ↔
      (f.justiceDepartmentProposesOpinionOnEstablishmentOrRevocation = .established ∧
        f.approvesAccordingToAuthorityAndProcedure = .established) := by
  unfold art9InstitutionApproval
  simp only [FactStatus.and_eq_established_iff]

theorem art9_institution_approval_negated_iff (f : InstitutionApprovalFacts) :
    art9InstitutionApproval.expected f = .negated ↔
      (f.justiceDepartmentProposesOpinionOnEstablishmentOrRevocation = .negated ∨
        f.approvesAccordingToAuthorityAndProcedure = .negated) := by
  unfold art9InstitutionApproval
  simp only [FactStatus.and_eq_negated_iff]

theorem art9_institution_approval_edges :
    art9InstitutionApproval.expected ⟨.established, .established⟩ = .established ∧
    art9InstitutionApproval.expected ⟨.negated, .established⟩ = .negated ∧
    art9InstitutionApproval.expected ⟨.established, .negated⟩ = .negated ∧
    art9InstitutionApproval.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第9条第二款：司法所根据委托承担相关工作 -/

@[legal_model] structure JudicialOfficeEntrustmentFacts where
  /-- 司法所。 -/
  isJudicialOffice : FactStatus
  /-- 根据社区矫正机构的委托。 -/
  entrustedByCommunityCorrectionInstitution : FactStatus
  /-- 承担社区矫正相关工作。 -/
  undertakesRelatedWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9JudicialOfficeEntrustment :
    LegalModel (JudicialOfficeEntrustmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 9 "2"
       "司法所根据社区矫正机构的委托，承担社区矫正相关工作。"
     methods := [.literal]
     conclusion := "司法所 ∧ 根据社区矫正机构的委托 ∧ 承担社区矫正相关工作的，第9条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第9条第二款“司法所根据社区矫正机构的委托，承担社区矫正相关工作”的三要件：“司法所”“委托”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否司法所，是否根据社区矫正机构的委托，是否承担社区矫正相关工作。"] },
   fun f =>
     (f.isJudicialOffice.and f.entrustedByCommunityCorrectionInstitution).and
       f.undertakesRelatedWork⟩

theorem art9_judicial_office_entrustment_iff (f : JudicialOfficeEntrustmentFacts) :
    art9JudicialOfficeEntrustment.expected f = .established ↔
      (f.isJudicialOffice = .established ∧
        f.entrustedByCommunityCorrectionInstitution = .established ∧
        f.undertakesRelatedWork = .established) := by
  unfold art9JudicialOfficeEntrustment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_judicial_office_entrustment_negated_iff
    (f : JudicialOfficeEntrustmentFacts) :
    art9JudicialOfficeEntrustment.expected f = .negated ↔
      (f.isJudicialOffice = .negated ∨
        f.entrustedByCommunityCorrectionInstitution = .negated ∨
        f.undertakesRelatedWork = .negated) := by
  unfold art9JudicialOfficeEntrustment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_judicial_office_entrustment_edges :
    art9JudicialOfficeEntrustment.expected ⟨.established, .established, .established⟩ = .established ∧
    art9JudicialOfficeEntrustment.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art9JudicialOfficeEntrustment.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art9JudicialOfficeEntrustment.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art9JudicialOfficeEntrustment.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9InstitutionSetup.reading.source.provision.article.base,
        art9InstitutionSetup.reading.source.provision.paragraph),
      (art9InstitutionApproval.reading.source.provision.article.base,
        art9InstitutionApproval.reading.source.provision.paragraph),
      (art9JudicialOfficeEntrustment.reading.source.provision.article.base,
        art9JudicialOfficeEntrustment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1"), (9, "1"), (9, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.InstitutionSetup
