import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第三十七条：国际执法司法合作与跨境诈骗打击

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第三十七条：

国务院公安部门等会同外交部门加强国际执法司法合作，与有关国家、地区、国际组织建立有效合作机制，通过开展国际警务合作等方式，提升在信息交流、调查取证、侦查抓捕、追赃挽损等方面的合作水平，有效打击遏制跨境电信网络诈骗活动。

本模块核验第37条：国务院公安部门等会同外交部门 ∧ 加强国际执法司法合作 ∧ 与有关国家、地区、国际组织建立有效合作机制 ∧ 通过国际警务合作等方式提升信息交流、调查取证、侦查抓捕、追赃挽损等方面合作水平 ∧ 有效打击遏制跨境电信网络诈骗活动 → 第37条要求成立。
“国际执法司法合作”“有效合作机制”“国际警务合作”“跨境电信网络诈骗活动”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.InternationalCooperation

open CnLaw CnLaw.Organization

@[legal_model] structure InternationalCooperationFacts where
  /-- 国务院公安部门等会同外交部门。 -/
  publicSecurityWithDiplomaticDepartments : FactStatus
  /-- 加强国际执法司法合作。 -/
  strengthensInternationalLawEnforcementCooperation : FactStatus
  /-- 与有关国家、地区、国际组织建立有效合作机制。 -/
  establishesEffectiveCooperationMechanisms : FactStatus
  /-- 通过国际警务合作等方式，提升信息交流、调查取证、侦查抓捕、追赃挽损等方面合作水平。 -/
  enhancesCooperationLevels : FactStatus
  /-- 有效打击遏制跨境电信网络诈骗活动。 -/
  effectivelyCombatsCrossBorderFraud : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37InternationalCooperation :
    LegalModel (InternationalCooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 37 "1"
       "国务院公安部门等会同外交部门加强国际执法司法合作，与有关国家、地区、国际组织建立有效合作机制，通过开展国际警务合作等方式，提升在信息交流、调查取证、侦查抓捕、追赃挽损等方面的合作水平，有效打击遏制跨境电信网络诈骗活动。"
     methods := [.literal]
     conclusion := "国务院公安部门等会同外交部门 ∧ 加强国际执法司法合作 ∧ 建立有效合作机制 ∧ 提升信息交流、调查取证、侦查抓捕、追赃挽损等合作水平 ∧ 有效打击遏制跨境诈骗活动的，第37条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第37条五要件：“国际执法司法合作”“有效合作机制”“国际警务合作等方式”“信息交流、调查取证、侦查抓捕、追赃挽损”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院公安部门等会同外交部门，是否加强国际执法司法合作，是否与有关国家、地区、国际组织建立有效合作机制，是否通过国际警务合作等方式提升相关合作水平，是否有效打击遏制跨境电信网络诈骗活动。"] },
   fun f =>
     ((((f.publicSecurityWithDiplomaticDepartments.and
         f.strengthensInternationalLawEnforcementCooperation).and
        f.establishesEffectiveCooperationMechanisms).and
       f.enhancesCooperationLevels).and f.effectivelyCombatsCrossBorderFraud)⟩

theorem art37_international_cooperation_iff (f : InternationalCooperationFacts) :
    art37InternationalCooperation.expected f = .established ↔
      (f.publicSecurityWithDiplomaticDepartments = .established ∧
        f.strengthensInternationalLawEnforcementCooperation = .established ∧
        f.establishesEffectiveCooperationMechanisms = .established ∧
        f.enhancesCooperationLevels = .established ∧
        f.effectivelyCombatsCrossBorderFraud = .established) := by
  unfold art37InternationalCooperation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art37_international_cooperation_negated_iff (f : InternationalCooperationFacts) :
    art37InternationalCooperation.expected f = .negated ↔
      (f.publicSecurityWithDiplomaticDepartments = .negated ∨
        f.strengthensInternationalLawEnforcementCooperation = .negated ∨
        f.establishesEffectiveCooperationMechanisms = .negated ∨
        f.enhancesCooperationLevels = .negated ∨
        f.effectivelyCombatsCrossBorderFraud = .negated) := by
  unfold art37InternationalCooperation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art37_international_cooperation_edges :
    art37InternationalCooperation.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art37InternationalCooperation.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art37InternationalCooperation.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art37InternationalCooperation.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art37InternationalCooperation.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art37InternationalCooperation.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art37InternationalCooperation.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art37InternationalCooperation.reading.source.provision.article.base,
        art37InternationalCooperation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(37, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.InternationalCooperation
