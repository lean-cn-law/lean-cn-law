import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第二十二条：临时警戒线与未经许可不得逾越

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第二十二条：

集会、游行、示威在国家机关、军事机关、广播电台、电视台、外国驻华使馆领馆等单位所在地举行或者经过的，主管机关为了维持秩序，可以在附近设置临时警戒线，未经人民警察许可，不得逾越。

本模块核验第22条：在国家机关、军事机关、广播电台、电视台、外国驻华使馆领馆等单位所在地举行或者经过 ∧ 主管机关设置临时警戒线 ∧ 未未经人民警察许可逾越 → 第22条要求成立。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon

open CnLaw CnLaw.Organization

@[legal_model] structure TemporaryCordonFacts where
  /-- 在国家机关、军事机关、广播电台、电视台、外国驻华使馆领馆等单位所在地举行或者经过。 -/
  heldOrPassesAtDesignatedOrgans : FactStatus
  /-- 主管机关为了维持秩序在附近设置临时警戒线。 -/
  competentAuthoritySetsTemporaryCordon : FactStatus
  /-- 未经人民警察许可逾越。 -/
  crossesWithoutPolicePermission : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22TemporaryCordon :
    LegalModel (TemporaryCordonFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 22 "1"
       "集会、游行、示威在国家机关、军事机关、广播电台、电视台、外国驻华使馆领馆等单位所在地举行或者经过的，主管机关为了维持秩序，可以在附近设置临时警戒线，未经人民警察许可，不得逾越。"
     methods := [.literal]
     conclusion := "在国家机关等特定单位所在地举行或者经过 ∧ 主管机关设置临时警戒线 ∧ 不存在未经人民警察许可逾越的，第22条要求成立；否则不成立。"
     scopeNote := "只核第22条：特定单位所在地、设置临时警戒线及未经许可逾越的认定由外部事实或有权解释核定；“可以设置”为裁量性规范，由输入事实标明是否设置。"
     externalFacts := ["是否在国家机关、军事机关、广播电台、电视台、外国驻华使馆领馆等单位所在地举行或者经过，主管机关是否设置临时警戒线，是否未经人民警察许可逾越。"] },
   fun f =>
     (f.heldOrPassesAtDesignatedOrgans.and
        f.competentAuthoritySetsTemporaryCordon).and
        f.crossesWithoutPolicePermission.not⟩

theorem art22_temporary_cordon_iff (f : TemporaryCordonFacts) :
    art22TemporaryCordon.expected f = .established ↔
      (f.heldOrPassesAtDesignatedOrgans = .established ∧
        f.competentAuthoritySetsTemporaryCordon = .established ∧
        f.crossesWithoutPolicePermission = .negated) := by
  unfold art22TemporaryCordon
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art22_temporary_cordon_negated_iff (f : TemporaryCordonFacts) :
    art22TemporaryCordon.expected f = .negated ↔
      (f.heldOrPassesAtDesignatedOrgans = .negated ∨
        f.competentAuthoritySetsTemporaryCordon = .negated ∨
        f.crossesWithoutPolicePermission = .established) := by
  unfold art22TemporaryCordon
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art22_temporary_cordon_edges :
    art22TemporaryCordon.expected ⟨.established, .established, .negated⟩ = .established ∧
    art22TemporaryCordon.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art22TemporaryCordon.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art22TemporaryCordon.expected ⟨.established, .established, .established⟩ = .negated ∧
    art22TemporaryCordon.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22TemporaryCordon.reading.source.provision.article.base,
        art22TemporaryCordon.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.TemporaryCordon
