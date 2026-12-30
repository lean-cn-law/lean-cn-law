import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十六条：主犯与犯罪集团

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二十六条：

第一款：组织、领导犯罪集团进行犯罪活动的或者在共同犯罪中起主要作用的，是主犯。

第二款：三人以上为共同实施犯罪而组成的较为固定的犯罪组织，是犯罪集团。

第三款：对组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚。

第四款：对于第三款规定以外的主犯，应当按照其所参与的或者组织、指挥的全部犯罪处罚。

本模块按「主犯 → 犯罪集团 → 处罚范围档次」核验第26条：
主犯要件为“组织、领导犯罪集团进行犯罪活动 ∨ 在共同犯罪中起主要作用”；
犯罪集团要件为“成员三人以上 ∧ 为共同实施犯罪而组成 ∧ 较为固定的犯罪组织”；
处罚范围分两档（互斥）：组织、领导犯罪集团的首要分子按集团所犯的全部罪行处罚；第三款规定以外的主犯按其所参与的或者组织、指挥的全部犯罪处罚。
第27条至第29条（从犯、胁从犯、教唆犯）不在本模型。

本模块不认定立法缺陷。“组织、领导犯罪集团”“在共同犯罪中起主要作用”“较为固定的犯罪组织”“全部罪行”的认定、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPrincipalOffender

open CnLaw CnLaw.Organization

/-! ## 一、第26条第一款：主犯 -/

@[legal_model] structure PrincipalFacts where
  /-- 组织、领导犯罪集团进行犯罪活动。 -/
  organizesOrLeadsCriminalGroup : FactStatus
  /-- 在共同犯罪中起主要作用。 -/
  playsMajorRoleInJointCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Principal :
    LegalModel (PrincipalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 26 "1"
       "组织、领导犯罪集团进行犯罪活动的或者在共同犯罪中起主要作用的，是主犯。"
     methods := [.literal]
     conclusion := "组织、领导犯罪集团进行犯罪活动 ∨ 在共同犯罪中起主要作用的，第26条第一款主犯成立；二者均不成立的不成立。"
     scopeNote := "只核第26条第一款主犯的成立要件：“组织、领导犯罪集团”“在共同犯罪中起主要作用”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织、领导犯罪集团进行犯罪活动，是否在共同犯罪中起主要作用。"] },
   fun f => f.organizesOrLeadsCriminalGroup.or f.playsMajorRoleInJointCrime⟩

theorem art26_principal_iff (f : PrincipalFacts) :
    art26Principal.expected f = .established ↔
      (f.organizesOrLeadsCriminalGroup = .established ∨
        f.playsMajorRoleInJointCrime = .established) := by
  unfold art26Principal
  simp only [FactStatus.or_eq_established_iff]

theorem art26_principal_negated_iff (f : PrincipalFacts) :
    art26Principal.expected f = .negated ↔
      (f.organizesOrLeadsCriminalGroup = .negated ∧
        f.playsMajorRoleInJointCrime = .negated) := by
  unfold art26Principal
  simp only [FactStatus.or_eq_negated_iff]

theorem art26_principal_edges :
    art26Principal.expected ⟨.established, .negated⟩ = .established ∧
    art26Principal.expected ⟨.negated, .established⟩ = .established ∧
    art26Principal.expected ⟨.negated, .negated⟩ = .negated ∧
    art26Principal.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art26Principal.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第26条第二款：犯罪集团 -/

@[legal_model] structure CriminalGroupFacts where
  /-- 成员人数。 -/
  memberCount : Nat
  /-- 为共同实施犯罪而组成。 -/
  formedToCommitCrimesJointly : FactStatus
  /-- 较为固定的犯罪组织。 -/
  relativelyStableOrganization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26CriminalGroup :
    LegalModel (CriminalGroupFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 26 "2"
       "三人以上为共同实施犯罪而组成的较为固定的犯罪组织，是犯罪集团。"
     methods := [.literal, .systematic]
     conclusion := "成员三人以上 ∧ 为共同实施犯罪而组成 ∧ 较为固定的犯罪组织，第26条第二款犯罪集团成立；不满足任一要件的不成立。"
     scopeNote := "只核第26条第二款犯罪集团的要件：“三人以上”“为共同实施犯罪而组成”“较为固定的犯罪组织”的认定由外部事实或有权解释核定。"
     externalFacts := ["成员人数，是否为共同实施犯罪而组成，是否为较为固定的犯罪组织。"] },
   fun f =>
     (FactStatus.ofBool (decide (3 ≤ f.memberCount))).and
       (f.formedToCommitCrimesJointly.and f.relativelyStableOrganization)⟩

theorem art26_criminal_group_iff (f : CriminalGroupFacts) :
    art26CriminalGroup.expected f = .established ↔
      (3 ≤ f.memberCount ∧
        f.formedToCommitCrimesJointly = .established ∧
        f.relativelyStableOrganization = .established) := by
  unfold art26CriminalGroup
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art26_criminal_group_negated_iff (f : CriminalGroupFacts) :
    art26CriminalGroup.expected f = .negated ↔
      (f.memberCount < 3 ∨
        f.formedToCommitCrimesJointly = .negated ∨
        f.relativelyStableOrganization = .negated) := by
  unfold art26CriminalGroup
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art26_criminal_group_edges :
    art26CriminalGroup.expected ⟨2, .established, .established⟩ = .negated ∧
    art26CriminalGroup.expected ⟨3, .established, .established⟩ = .established ∧
    art26CriminalGroup.expected ⟨3, .negated, .established⟩ = .negated ∧
    art26CriminalGroup.expected ⟨3, .established, .negated⟩ = .negated ∧
    art26CriminalGroup.expected ⟨3, .established, .undetermined⟩ = .undetermined ∧
    art26CriminalGroup.expected ⟨4, .established, .established⟩ = .established := by
  decide

/-! ## 三、第26条第三、四款：处罚范围两档 -/

@[legal_model] structure PrincipalPunishmentScopeFacts where
  /-- 主犯。 -/
  isPrincipal : FactStatus
  /-- 组织、领导犯罪集团的首要分子。 -/
  isPrincipalOfCriminalGroup : FactStatus
  deriving DecidableEq, Repr

/-- 第26条第三、四款处罚范围分量：第一分量为“组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚”；
第二分量为“第三款规定以外的主犯，按照其所参与的或者组织、指挥的全部犯罪处罚”（两档互斥）。 -/
@[legal_model] def art26PunishmentScopeTiers :
    LegalModel (PrincipalPunishmentScopeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 26 "3"
       "对组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 26 "4"
         "对于第三款规定以外的主犯，应当按照其所参与的或者组织、指挥的全部犯罪处罚。",
         .relatedProvision,
         "第26条第四款规定第三款规定以外的主犯按其所参与的或者组织、指挥的全部犯罪处罚，与第三款首要分子档互斥。"⟩]
     methods := [.literal, .systematic]
     conclusion := "组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚；第三款规定以外的主犯，按照其所参与的或者组织、指挥的全部犯罪处罚。"
     scopeNote := "只核第26条第三、四款处罚范围两档的选择；“全部罪行”“参与或者组织、指挥的全部犯罪”的范围认定与宣告刑裁量由外部核定。"
     externalFacts := ["是否为主犯，是否为组织、领导犯罪集团的首要分子。"] },
   fun f =>
     (f.isPrincipalOfCriminalGroup,
      f.isPrincipal.and f.isPrincipalOfCriminalGroup.not)⟩

theorem art26_punishment_scope_tiers_iff (f : PrincipalPunishmentScopeFacts) :
    ((art26PunishmentScopeTiers.expected f).1 = .established ↔
      f.isPrincipalOfCriminalGroup = .established) ∧
    ((art26PunishmentScopeTiers.expected f).2 = .established ↔
      f.isPrincipal = .established ∧ f.isPrincipalOfCriminalGroup = .negated) := by
  unfold art26PunishmentScopeTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art26_punishment_scope_tiers_negated_iff (f : PrincipalPunishmentScopeFacts) :
    ((art26PunishmentScopeTiers.expected f).1 = .negated ↔
      f.isPrincipalOfCriminalGroup = .negated) ∧
    ((art26PunishmentScopeTiers.expected f).2 = .negated ↔
      f.isPrincipal = .negated ∨ f.isPrincipalOfCriminalGroup = .established) := by
  unfold art26PunishmentScopeTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art26_punishment_scope_tiers_exclusive (f : PrincipalPunishmentScopeFacts) :
    ¬ ((art26PunishmentScopeTiers.expected f).1 = .established ∧
        (art26PunishmentScopeTiers.expected f).2 = .established) := by
  cases f with
  | mk p g => cases p <;> cases g <;> decide

theorem art26_punishment_scope_tiers_edges :
    (art26PunishmentScopeTiers.expected ⟨.established, .established⟩).1 = .established ∧
    (art26PunishmentScopeTiers.expected ⟨.established, .established⟩).2 = .negated ∧
    (art26PunishmentScopeTiers.expected ⟨.established, .negated⟩).1 = .negated ∧
    (art26PunishmentScopeTiers.expected ⟨.established, .negated⟩).2 = .established ∧
    (art26PunishmentScopeTiers.expected ⟨.negated, .negated⟩).1 = .negated ∧
    (art26PunishmentScopeTiers.expected ⟨.negated, .negated⟩).2 = .negated ∧
    (art26PunishmentScopeTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art26PunishmentScopeTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26Principal.reading.source.provision.article.base,
        art26Principal.reading.source.provision.paragraph),
      (art26CriminalGroup.reading.source.provision.article.base,
        art26CriminalGroup.reading.source.provision.paragraph),
      (art26PunishmentScopeTiers.reading.source.provision.article.base,
        art26PunishmentScopeTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(26, "1"), (26, "2"), (26, "3")] := rfl

-- 核对模型内的辅助法源（同条第四款）。
example : art26PunishmentScopeTiers.supporting.map
    (fun s => s.provision.article.base) = [26] := rfl

end CnLaw.Semantics.CriminalPrincipalOffender
