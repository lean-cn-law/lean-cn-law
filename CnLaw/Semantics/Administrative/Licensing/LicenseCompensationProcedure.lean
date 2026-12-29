import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2009〕20号第十四、十五条：2009-11-09通过，2010-01-04施行。 -/
namespace CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure
open CnLaw CnLaw.Organization

@[legal_model] structure ProcedureFacts where
  changedUnderArt8 : FactStatus
  onlyCompensation : FactStatus
  applied : FactStatus
  noReplyInPeriod : FactStatus
  decision : FactStatus
  dissatisfied : FactStatus

@[legal_model] structure StandardFacts where
  changeOrWithdrawal : FactStatus
  noStandard : FactStatus
  art12Item2 : FactStatus

@[legal_model] def procedure : LegalModel (ProcedureFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 14, "1"⟩
                 quotation := "行政机关依据行政许可法第八条第二款规定变更或者撤回已经生效的行政许可，公民、法人或者其他组织仅主张行政补偿的，应当先向行政机关提出申请；行政机关在法定期限或者合理期限内不予答复或者对行政机关作出的补偿决定不服的，可以依法提起行政诉讼。" }
     methods := [.literal]
     conclusion := "先申请要求及不答复、对决定不服两条诉讼路径。"
     scopeNote := "两路径以先申请为条件，不判断其他起诉条件或并提请求。"
     supporting := [{ source := { provision := ⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩
                                  quotation := "行政许可所依据的法律、法规、规章修改或者废止，或者准予行政许可所依据的客观情况发生重大变化的，为了公共利益的需要，行政机关可以依法变更或者撤回已经生效的行政许可。由此给公民、法人或者其他组织造成财产损失的，行政机关应当依法给予补偿。" }, role := .relatedProvision, scopeNote := "第十四条援引的变更、撤回及补偿。" }]
     externalFacts := ["变更撤回、请求、申请、期限内不答复、决定及不服由外部核定。"] },
   fun f => let scope := f.changedUnderArt8.and f.onlyCompensation
     (scope, scope.and (f.applied.and f.noReplyInPeriod),
       scope.and (f.applied.and (f.decision.and f.dissatisfied)))⟩

@[legal_model] def standards : LegalModel (StandardFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩
                 quotation := "法律、法规、规章或者规范性文件对变更或者撤回行政许可的补偿标准未作规定的，一般在实际损失范围内确定补偿数额；行政许可属于行政许可法第十二条第（二）项规定情形的，一般按照实际投入的损失确定补偿数额。" }
     methods := [.literal]
     conclusion := "无规定标准时区分一般实际损失口径和第十二条第二项实际投入损失口径。"
     scopeNote := "两项均为一般规则，不计算金额，不排除例外；已有标准另行适用。"
     supporting := [{ source := { provision := ⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩
                                  quotation := "有限自然资源开发利用、公共资源配置以及直接关系公共利益的特定行业的市场准入等，需要赋予特定权利的事项；" }, role := .relatedProvision, scopeNote := "第十五条援引的事项范围。" }]
     externalFacts := ["变更撤回、是否存在规定标准及许可事项类别由外部核定。"] },
   fun f => (f.changeOrWithdrawal.and (f.noStandard.and f.art12Item2.not), f.changeOrWithdrawal.and (f.noStandard.and f.art12Item2))⟩

@[legal_model] def combined : LegalModel (ProcedureFacts → StandardFacts → (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := procedure.reading.source
     methods := [.literal]
     conclusion := "组合先申请、两条诉讼路径及两项一般标准口径。"
     scopeNote := "输入分别核定，不推断金额或最终诉讼结果。"
     supporting := [{ source := standards.reading.source, role := .relatedProvision
                      scopeNote := "第十五条完整规定补偿标准。" }] ++
       procedure.reading.supporting ++ standards.reading.supporting
     externalFacts := ["各输入事实由外部核定。"] },
   fun p s => (procedure.expected p, standards.expected s)⟩

theorem combined_components (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established) ∧
    ((combined.expected p s).1.2.1 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established ∧ p.applied = .established ∧ p.noReplyInPeriod = .established) ∧
    ((combined.expected p s).1.2.2 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established ∧ p.applied = .established ∧ p.decision = .established ∧ p.dissatisfied = .established) ∧
    ((combined.expected p s).2.1 = .established ↔ s.changeOrWithdrawal = .established ∧ s.noStandard = .established ∧ s.art12Item2 = .negated) ∧
    ((combined.expected p s).2.2 = .established ↔ s.changeOrWithdrawal = .established ∧ s.noStandard = .established ∧ s.art12Item2 = .established) := by
  simp only [combined, procedure, standards, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated) ∧
    ((combined.expected p s).1.2.1 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated ∨ p.applied = .negated ∨ p.noReplyInPeriod = .negated) ∧
    ((combined.expected p s).1.2.2 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated ∨ p.applied = .negated ∨ p.decision = .negated ∨ p.dissatisfied = .negated) ∧
    ((combined.expected p s).2.1 = .negated ↔ s.changeOrWithdrawal = .negated ∨ s.noStandard = .negated ∨ s.art12Item2 = .established) ∧
    ((combined.expected p s).2.2 = .negated ↔ s.changeOrWithdrawal = .negated ∨ s.noStandard = .negated ∨ s.art12Item2 = .negated) := by
  simp only [combined, procedure, standards, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

example : (procedure.expected ⟨.established, .established, .established, .undetermined, .negated, .undetermined⟩).2.1 = .undetermined := by decide
example : (procedure.expected ⟨.established, .established, .established, .negated, .established, .established⟩).2.2 = .established := by decide
example : (standards.expected ⟨.established, .established, .undetermined⟩) = (.undetermined, .undetermined) := by decide
example : (standards.expected ⟨.established, .negated, .established⟩) = (.negated, .negated) := by decide

example : procedure.reading.source.provision = ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 14, "1"⟩ := rfl
example : standards.reading.source.provision = ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩ := rfl
example : procedure.reading.source.quotation = "行政机关依据行政许可法第八条第二款规定变更或者撤回已经生效的行政许可，公民、法人或者其他组织仅主张行政补偿的，应当先向行政机关提出申请；行政机关在法定期限或者合理期限内不予答复或者对行政机关作出的补偿决定不服的，可以依法提起行政诉讼。" := rfl
example : standards.reading.source.quotation = "法律、法规、规章或者规范性文件对变更或者撤回行政许可的补偿标准未作规定的，一般在实际损失范围内确定补偿数额；行政许可属于行政许可法第十二条第（二）项规定情形的，一般按照实际投入的损失确定补偿数额。" := rfl
example : procedure.reading.source.provision.article ≠ .ordinary 15 := by decide
example : standards.reading.source.provision.article ≠ .ordinary 14 := by decide
example : procedure.reading.source.provision.law ≠ .registered "cn_04_043" := by decide

theorem combined_undetermined (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .undetermined ↔ (combined.expected p s).1.1 ≠ .established ∧ (combined.expected p s).1.1 ≠ .negated) ∧
    ((combined.expected p s).1.2.1 = .undetermined ↔ (combined.expected p s).1.2.1 ≠ .established ∧ (combined.expected p s).1.2.1 ≠ .negated) ∧
    ((combined.expected p s).1.2.2 = .undetermined ↔ (combined.expected p s).1.2.2 ≠ .established ∧ (combined.expected p s).1.2.2 ≠ .negated) ∧
    ((combined.expected p s).2.1 = .undetermined ↔ (combined.expected p s).2.1 ≠ .established ∧ (combined.expected p s).2.1 ≠ .negated) ∧
    ((combined.expected p s).2.2 = .undetermined ↔ (combined.expected p s).2.2 ≠ .established ∧ (combined.expected p s).2.2 ≠ .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h : (combined.expected p s).1.1 <;> simp
  · cases h : (combined.expected p s).1.2.1 <;> simp
  · cases h : (combined.expected p s).1.2.2 <;> simp
  · cases h : (combined.expected p s).2.1 <;> simp
  · cases h : (combined.expected p s).2.2 <;> simp

example : (procedure.reading.supporting.map fun x => x.source.provision) = [⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩] := rfl
example : (standards.reading.supporting.map fun x => x.source.provision) = [⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩] := rfl
example : (procedure.reading.supporting.map fun x => x.source.quotation) = ["行政许可所依据的法律、法规、规章修改或者废止，或者准予行政许可所依据的客观情况发生重大变化的，为了公共利益的需要，行政机关可以依法变更或者撤回已经生效的行政许可。由此给公民、法人或者其他组织造成财产损失的，行政机关应当依法给予补偿。"] := rfl
example : (standards.reading.supporting.map fun x => x.source.quotation) = ["有限自然资源开发利用、公共资源配置以及直接关系公共利益的特定行业的市场准入等，需要赋予特定权利的事项；"] := rfl
example : combined.reading.supporting.length = 3 := rfl

example : (combined.reading.supporting.map fun x => x.source.provision) =
  [⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩,
   ⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩,
   ⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩] := rfl
example : (procedure.expected ⟨.established, .negated, .established, .established, .negated, .negated⟩).1 = .negated := by decide
example : (procedure.expected ⟨.established, .established, .negated, .established, .negated, .negated⟩).2.1 = .negated := by decide
example : (standards.expected ⟨.established, .established, .negated⟩) = (.established, .negated) := by decide
example : (standards.expected ⟨.established, .established, .established⟩) = (.negated, .established) := by decide

end CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure
