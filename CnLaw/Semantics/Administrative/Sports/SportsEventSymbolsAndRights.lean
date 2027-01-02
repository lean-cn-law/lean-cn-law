import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第五十二条：体育赛事标志保护与现场信息采集传播限制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第五十二条：

在中国境内举办的体育赛事，其名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。

未经体育赛事活动组织者等相关权利人许可，不得以营利为目的采集或者传播体育赛事活动现场图片、音视频等信息。

本模块核验第52条：在中国境内举办的体育赛事名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护 ∧ 未经组织者等相关权利人许可不得以营利为目的采集或传播现场图片、音视频等信息 → 第52条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 52, "1"⟩
  quotation := "在中国境内举办的体育赛事，其名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 52, "2"⟩
  quotation := "未经体育赛事活动组织者等相关权利人许可，不得以营利为目的采集或者传播体育赛事活动现场图片、音视频等信息。"

@[legal_model] structure SportsEventSymbolsAndRightsFacts where
  /-- 赛事名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护。 -/
  eventSymbolsProtectedPerStateRules : FactStatus
  /-- 未经组织者等相关权利人许可，不得以营利为目的采集或者传播现场图片、音视频等信息。 -/
  noForProfitCollectionOrDisseminationWithoutPermission : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52SportsEventSymbolsAndRights :
    LegalModel (SportsEventSymbolsAndRightsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定未经组织者等相关权利人许可不得以营利为目的采集或传播现场图片、音视频等信息。"⟩]
     conclusion := "体育赛事名称、徽记、旗帜及吉祥物等标志按照国家有关规定予以保护 ∧ 未经许可不得以营利为目的采集或传播现场图片、音视频等信息的，第52条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第52条两要件：标志保护规定与现场信息采集传播限制的认定由外部事实或有权解释核定；“不得”作为“不存在未经许可的营利性采集传播行为”的事实入参。"
     externalFacts := ["是否赛事标志按照国家有关规定予以保护，是否不存在未经许可以营利为目的采集或者传播现场图片、音视频等信息。"] },
   fun f =>
     f.eventSymbolsProtectedPerStateRules.and
       f.noForProfitCollectionOrDisseminationWithoutPermission⟩

theorem art52_sports_event_symbols_rights_iff (f : SportsEventSymbolsAndRightsFacts) :
    art52SportsEventSymbolsAndRights.expected f = .established ↔
      (f.eventSymbolsProtectedPerStateRules = .established ∧
        f.noForProfitCollectionOrDisseminationWithoutPermission = .established) := by
  unfold art52SportsEventSymbolsAndRights
  simp only [FactStatus.and_eq_established_iff]

theorem art52_sports_event_symbols_rights_negated_iff (f : SportsEventSymbolsAndRightsFacts) :
    art52SportsEventSymbolsAndRights.expected f = .negated ↔
      (f.eventSymbolsProtectedPerStateRules = .negated ∨
        f.noForProfitCollectionOrDisseminationWithoutPermission = .negated) := by
  unfold art52SportsEventSymbolsAndRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art52_sports_event_symbols_rights_edges :
    art52SportsEventSymbolsAndRights.expected ⟨.established, .established⟩ = .established ∧
    art52SportsEventSymbolsAndRights.expected ⟨.negated, .established⟩ = .negated ∧
    art52SportsEventSymbolsAndRights.expected ⟨.established, .negated⟩ = .negated ∧
    art52SportsEventSymbolsAndRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art52_supporting_provision :
    paragraph2Text.provision.article.base = 52 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art52SportsEventSymbolsAndRights.reading.source.provision.article.base,
        art52SportsEventSymbolsAndRights.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(52, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsEventSymbolsAndRights
