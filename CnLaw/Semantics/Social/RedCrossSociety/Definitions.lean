import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第二十九条：国际红十字和红新月运动基本原则、日内瓦公约及附加议定书的定义

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第二十九条：

本法所称“国际红十字和红新月运动确立的基本原则”，是指一九八六年十月日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程”中确立的人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则。

本法所称“日内瓦公约”，是指中国批准的于一九四九年八月十二日订立的日内瓦四公约，即：《改善战地武装部队伤者病者境遇之日内瓦公约》、《改善海上武装部队伤者病者及遇船难者境遇之日内瓦公约》、《关于战俘待遇之日内瓦公约》和《关于战时保护平民之日内瓦公约》。

本法所称日内瓦公约“附加议定书”，是指中国加入的于一九七七年六月八日订立的《一九四九年八月十二日日内瓦四公约关于保护国际性武装冲突受难者的附加议定书》和《一九四九年八月十二日日内瓦四公约关于保护非国际性武装冲突受难者的附加议定书》。

本模块分款核验第29条三个定义：
- 第1款：指向1986年日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程” ∧ 确立人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则 → 第1款定义要求成立。
- 第2款：指向中国批准的1949年8月12日日内瓦四公约 ∧ 即所列四项公约 → 第2款定义要求成立。
- 第3款：指向中国加入的1977年6月8日订立的两个附加议定书 ∧ 即所列国际性与非国际性武装冲突两个附加议定书 → 第3款定义要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Definitions

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 29, "1"⟩
  quotation := "本法所称“国际红十字和红新月运动确立的基本原则”，是指一九八六年十月日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程”中确立的人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 29, "2"⟩
  quotation := "本法所称“日内瓦公约”，是指中国批准的于一九四九年八月十二日订立的日内瓦四公约，即：《改善战地武装部队伤者病者境遇之日内瓦公约》、《改善海上武装部队伤者病者及遇船难者境遇之日内瓦公约》、《关于战俘待遇之日内瓦公约》和《关于战时保护平民之日内瓦公约》。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 29, "3"⟩
  quotation := "本法所称日内瓦公约“附加议定书”，是指中国加入的于一九七七年六月八日订立的《一九四九年八月十二日日内瓦四公约关于保护国际性武装冲突受难者的附加议定书》和《一九四九年八月十二日日内瓦四公约关于保护非国际性武装冲突受难者的附加议定书》。"

@[legal_model] structure FundamentalPrinciplesDefinitionFacts where
  /-- 指向一九八六年十月日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程”。 -/
  refersTo1986MovementCharter : FactStatus
  /-- 章程中确立人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则。 -/
  establishesSevenPrinciples : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29FundamentalPrinciples :
    LegalModel (FundamentalPrinciplesDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "指向1986年日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程” ∧ 确立人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则的，第29条第1款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第1款定义两要件：会议文件指向与七项原则的认定由外部事实或有权解释核定。"
     externalFacts := ["是否指向1986年日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程”，是否确立人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则。"] },
   fun f =>
     f.refersTo1986MovementCharter.and f.establishesSevenPrinciples⟩

theorem art29_fundamental_principles_iff (f : FundamentalPrinciplesDefinitionFacts) :
    art29FundamentalPrinciples.expected f = .established ↔
      (f.refersTo1986MovementCharter = .established ∧
        f.establishesSevenPrinciples = .established) := by
  unfold art29FundamentalPrinciples
  simp only [FactStatus.and_eq_established_iff]

theorem art29_fundamental_principles_negated_iff (f : FundamentalPrinciplesDefinitionFacts) :
    art29FundamentalPrinciples.expected f = .negated ↔
      (f.refersTo1986MovementCharter = .negated ∨
        f.establishesSevenPrinciples = .negated) := by
  unfold art29FundamentalPrinciples
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_fundamental_principles_edges :
    art29FundamentalPrinciples.expected ⟨.established, .established⟩ = .established ∧
    art29FundamentalPrinciples.expected ⟨.negated, .established⟩ = .negated ∧
    art29FundamentalPrinciples.expected ⟨.established, .negated⟩ = .negated ∧
    art29FundamentalPrinciples.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure GenevaConventionsDefinitionFacts where
  /-- 指向中国批准的于一九四九年八月十二日订立的日内瓦四公约。 -/
  refersToChinaRatified1949FourConventions : FactStatus
  /-- 即所列改善战地伤者病者、改善海上伤者病者及遇船难者、战俘待遇、战时保护平民四项公约。 -/
  enumeratesFourListedConventions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29GenevaConventions :
    LegalModel (GenevaConventionsDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "指向中国批准的1949年8月12日日内瓦四公约 ∧ 即所列四项公约的，第29条第2款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第2款定义两要件：中国批准的四公约指向与四项具体公约列举的认定由外部事实或有权解释核定。"
     externalFacts := ["是否指向中国批准的1949年8月12日订立的日内瓦四公约，是否即所列改善战地伤者病者、海上伤者病者及遇船难者、战俘待遇及战时保护平民四项公约。"] },
   fun f =>
     f.refersToChinaRatified1949FourConventions.and
       f.enumeratesFourListedConventions⟩

theorem art29_geneva_conventions_iff (f : GenevaConventionsDefinitionFacts) :
    art29GenevaConventions.expected f = .established ↔
      (f.refersToChinaRatified1949FourConventions = .established ∧
        f.enumeratesFourListedConventions = .established) := by
  unfold art29GenevaConventions
  simp only [FactStatus.and_eq_established_iff]

theorem art29_geneva_conventions_negated_iff (f : GenevaConventionsDefinitionFacts) :
    art29GenevaConventions.expected f = .negated ↔
      (f.refersToChinaRatified1949FourConventions = .negated ∨
        f.enumeratesFourListedConventions = .negated) := by
  unfold art29GenevaConventions
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_geneva_conventions_edges :
    art29GenevaConventions.expected ⟨.established, .established⟩ = .established ∧
    art29GenevaConventions.expected ⟨.negated, .established⟩ = .negated ∧
    art29GenevaConventions.expected ⟨.established, .negated⟩ = .negated ∧
    art29GenevaConventions.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure AdditionalProtocolsDefinitionFacts where
  /-- 指向中国加入的于一九七七年六月八日订立的附加议定书。 -/
  refersToChinaAcceded1977Protocols : FactStatus
  /-- 即所列保护国际性及非国际性武装冲突受难者的两个附加议定书。 -/
  enumeratesBothAdditionalProtocols : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29AdditionalProtocols :
    LegalModel (AdditionalProtocolsDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "指向中国加入的1977年6月8日订立的附加议定书 ∧ 即所列保护国际性与非国际性武装冲突受难者两个附加议定书的，第29条第3款定义要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第3款定义两要件：中国加入的两个附加议定书指向与具体列举的认定由外部事实或有权解释核定。"
     externalFacts := ["是否指向中国加入的1977年6月8日订立的附加议定书，是否即所列保护国际性与非国际性武装冲突受难者的两个附加议定书。"] },
   fun f =>
     f.refersToChinaAcceded1977Protocols.and f.enumeratesBothAdditionalProtocols⟩

theorem art29_additional_protocols_iff (f : AdditionalProtocolsDefinitionFacts) :
    art29AdditionalProtocols.expected f = .established ↔
      (f.refersToChinaAcceded1977Protocols = .established ∧
        f.enumeratesBothAdditionalProtocols = .established) := by
  unfold art29AdditionalProtocols
  simp only [FactStatus.and_eq_established_iff]

theorem art29_additional_protocols_negated_iff (f : AdditionalProtocolsDefinitionFacts) :
    art29AdditionalProtocols.expected f = .negated ↔
      (f.refersToChinaAcceded1977Protocols = .negated ∨
        f.enumeratesBothAdditionalProtocols = .negated) := by
  unfold art29AdditionalProtocols
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_additional_protocols_edges :
    art29AdditionalProtocols.expected ⟨.established, .established⟩ = .established ∧
    art29AdditionalProtocols.expected ⟨.negated, .established⟩ = .negated ∧
    art29AdditionalProtocols.expected ⟨.established, .negated⟩ = .negated ∧
    art29AdditionalProtocols.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29FundamentalPrinciples.reading.source.provision.article.base,
        art29FundamentalPrinciples.reading.source.provision.paragraph),
     (art29GenevaConventions.reading.source.provision.article.base,
        art29GenevaConventions.reading.source.provision.paragraph),
     (art29AdditionalProtocols.reading.source.provision.article.base,
        art29AdditionalProtocols.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "2"), (29, "3")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.Definitions
