import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三条：地域与主体适用范围

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三条：

打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。

境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。

第一款核对活动实施地，或者行为人的中国公民身份与境外实施事实。
第二款核对境外主体及其针对境内实施或提供帮助的事实。两款合并只回答第三条是否有适用路径。
“在中华人民共和国境内实施”“中华人民共和国公民在境外实施”“境外的组织、个人”“提供产品、服务等帮助”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.Scope

open CnLaw CnLaw.Organization

/-! ## 一、第3条第一款：境内活动或者公民境外活动适用本法 -/

@[legal_model] structure ScopeFacts where
  /-- 在境内实施电信网络诈骗活动。 -/
  isTelecomFraudInPrc : FactStatus
  /-- 行为人具有中华人民共和国公民身份。 -/
  isPrcCitizen : FactStatus
  /-- 该行为人在境外实施电信网络诈骗活动。 -/
  commitsTelecomFraudAbroad : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ScopeWithinPrcOrCitizenAbroad :
    LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 3 "1"
       "打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。"
     methods := [.literal]
     conclusion := "境内实施或中国公民在境外实施电信网络诈骗活动，进入第一款。"
     scopeNote := "否定仅排除第一款。仍须核验第二款。"
     externalFacts := ["活动的实施地和行为人的公民身份。"] },
   fun f => f.isTelecomFraudInPrc.or (f.isPrcCitizen.and f.commitsTelecomFraudAbroad)⟩

theorem art3_scope_iff (f : ScopeFacts) :
    art3ScopeWithinPrcOrCitizenAbroad.expected f = .established ↔
      f.isTelecomFraudInPrc = .established ∨
      (f.isPrcCitizen = .established ∧ f.commitsTelecomFraudAbroad = .established) := by
  unfold art3ScopeWithinPrcOrCitizenAbroad
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art3_scope_negated_iff (f : ScopeFacts) :
    art3ScopeWithinPrcOrCitizenAbroad.expected f = .negated ↔
      f.isTelecomFraudInPrc = .negated ∧
      (f.isPrcCitizen = .negated ∨ f.commitsTelecomFraudAbroad = .negated) := by
  unfold art3ScopeWithinPrcOrCitizenAbroad
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art3_scope_edges :
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .established, .established⟩ = .established ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.negated, .undetermined, .established⟩ = .undetermined ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art3ScopeWithinPrcOrCitizenAbroad.expected ⟨.established, .undetermined, .established⟩ = .established := by decide

/-! ## 二、第二款所指的境外组织、个人 -/

@[legal_model] structure OutsidePartyFacts where
  /-- 主体位于境外。中国公民也可能在境外，不能仅凭国籍判定。 -/
  organizationOrIndividualOutsidePrc : FactStatus
  /-- 针对境内实施电信网络诈骗活动。 -/
  targetsPrc : FactStatus
  /-- 为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助。 -/
  assistsFraudTargetingPrc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3OutsidePartyRoute :
    LegalModel (OutsidePartyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 3 "2"
       "境外的组织、个人针对中华人民共和国境内实施电信网络诈骗活动的，或者为他人针对境内实施电信网络诈骗活动提供产品、服务等帮助的，依照本法有关规定处理和追究责任。"
     methods := [.literal]
     conclusion := "境外组织、个人针对境内实施电信网络诈骗活动，或为他人针对境内实施该活动提供帮助，依照本法有关规定处理和追究责任。"
     scopeNote := "仅核对进入第二款的前提。具体责任另按相关条款认定。"
     externalFacts := ["境外主体身份、针对境内的行为及帮助事实。"] },
   fun f => f.organizationOrIndividualOutsidePrc.and (f.targetsPrc.or f.assistsFraudTargetingPrc)⟩

theorem art3_outside_party_iff (f : OutsidePartyFacts) :
    art3OutsidePartyRoute.expected f = .established ↔
      f.organizationOrIndividualOutsidePrc = .established ∧
      (f.targetsPrc = .established ∨ f.assistsFraudTargetingPrc = .established) := by
  unfold art3OutsidePartyRoute
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art3_outside_party_negated_iff (f : OutsidePartyFacts) :
    art3OutsidePartyRoute.expected f = .negated ↔
      f.organizationOrIndividualOutsidePrc = .negated ∨
      (f.targetsPrc = .negated ∧ f.assistsFraudTargetingPrc = .negated) := by
  unfold art3OutsidePartyRoute
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art3_outside_party_edges :
    art3OutsidePartyRoute.expected ⟨.established, .established, .negated⟩ = .established ∧
    art3OutsidePartyRoute.expected ⟨.established, .negated, .established⟩ = .established ∧
    art3OutsidePartyRoute.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art3OutsidePartyRoute.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3OutsidePartyRoute.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art3OutsidePartyRoute.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art3OutsidePartyRoute.expected ⟨.undetermined, .negated, .negated⟩ = .negated := by decide

/-! ## 三、合并两款的适用路径 -/

@[legal_model] structure Article3Facts where
  /-- 同一事件的第一款事实。 -/
  activity : ScopeFacts
  /-- 同一事件的第二款事实。 -/
  party : OutsidePartyFacts
  deriving DecidableEq, Repr

@[legal_model] def art3OverallScope :
    LegalModel (Article3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 3 "1"
       "打击治理在中华人民共和国境内实施的电信网络诈骗活动或者中华人民共和国公民在境外实施的电信网络诈骗活动，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "第一款或第二款有一款成立，就存在第三条规定的适用路径。"
     scopeNote := "两款都排除才能排除本条。存在路径不能据此直接认定个案应受何种处罚或负刑事责任。"
     supporting := [{ source := art3OutsidePartyRoute.reading.source, role := .relatedProvision,
                      scopeNote := "第二款另规定境外组织、个人的处理和追责路径。" }]
     assumptions := ["把适用本法与依照本法有关规定处理和追究责任合并查询，仅用于判断是否进入本条。"]
     externalFacts := ["同一事件中两款各自要求的事实。"] },
   fun f => (art3ScopeWithinPrcOrCitizenAbroad.expected f.activity).or
       (art3OutsidePartyRoute.expected f.party)⟩

theorem art3_overall_scope_iff (f : Article3Facts) :
    art3OverallScope.expected f = .established ↔
      art3ScopeWithinPrcOrCitizenAbroad.expected f.activity = .established ∨
      art3OutsidePartyRoute.expected f.party = .established := by
  unfold art3OverallScope
  simp only [FactStatus.or_eq_established_iff]

theorem art3_overall_scope_negated_iff (f : Article3Facts) :
    art3OverallScope.expected f = .negated ↔
      art3ScopeWithinPrcOrCitizenAbroad.expected f.activity = .negated ∧
      art3OutsidePartyRoute.expected f.party = .negated := by
  unfold art3OverallScope
  simp only [FactStatus.or_eq_negated_iff]

theorem art3_after_first_excluded (f : Article3Facts)
    (h : art3ScopeWithinPrcOrCitizenAbroad.expected f.activity = .negated) :
    art3OverallScope.expected f = art3OutsidePartyRoute.expected f.party := by
  change (art3ScopeWithinPrcOrCitizenAbroad.expected f.activity).or _ = _
  rw [h]
  cases art3OutsidePartyRoute.expected f.party <;> rfl

-- 前两例是境外仅提供帮助的个人，改变中国公民身份不影响第二款的地域判断。
theorem art3_overall_scope_edges :
    art3OverallScope.expected ⟨⟨.negated, .established, .negated⟩, ⟨.established, .negated, .established⟩⟩ = .established ∧
    art3OverallScope.expected ⟨⟨.negated, .negated, .negated⟩, ⟨.established, .negated, .established⟩⟩ = .established ∧
    art3OverallScope.expected ⟨⟨.negated, .established, .negated⟩, ⟨.established, .negated, .undetermined⟩⟩ = .undetermined ∧
    art3OverallScope.expected ⟨⟨.negated, .established, .negated⟩, ⟨.undetermined, .negated, .established⟩⟩ = .undetermined ∧
    art3OverallScope.expected ⟨⟨.negated, .established, .negated⟩, ⟨.negated, .negated, .established⟩⟩ = .negated ∧
    art3OverallScope.expected ⟨⟨.negated, .established, .established⟩, ⟨.negated, .negated, .negated⟩⟩ = .established ∧
    art3OverallScope.expected ⟨⟨.established, .negated, .negated⟩, ⟨.undetermined, .negated, .negated⟩⟩ = .established ∧
    art3OverallScope.expected ⟨⟨.undetermined, .negated, .negated⟩, ⟨.established, .negated, .established⟩⟩ = .established ∧
    art3OverallScope.expected ⟨⟨.undetermined, .established, .negated⟩, ⟨.undetermined, .negated, .negated⟩⟩ = .undetermined := by decide

example :
    [art3ScopeWithinPrcOrCitizenAbroad.reading.source,
     art3OutsidePartyRoute.reading.source,
     art3OverallScope.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(3, "1"), (3, "2"), (3, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.Scope
