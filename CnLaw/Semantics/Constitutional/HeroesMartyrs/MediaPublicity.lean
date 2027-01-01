import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十九条：广播电视报刊出版及互联网信息服务提供者广泛宣传

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十九条：

广播电台、电视台、报刊出版单位、互联网信息服务提供者，应当通过播放或者刊登英雄烈士题材作品、发布公益广告、开设专栏等方式，广泛宣传英雄烈士事迹和精神。

本模块核验第19条：广播电台、电视台、报刊出版单位、互联网信息服务提供者通过播放刊登作品、发布公益广告、开设专栏等方式 ∧ 广泛宣传英雄烈士事迹和精神 → 第19条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity

open CnLaw CnLaw.Organization

@[legal_model] structure MediaPublicityFacts where
  /-- 广播电台、电视台、报刊出版单位、互联网信息服务提供者通过播放或者刊登英雄烈士题材作品、发布公益广告、开设专栏等方式。 -/
  mediaBroadcastPublishWorksRunPublicServiceAdsAndOpenColumns : FactStatus
  /-- 广泛宣传英雄烈士事迹和精神。 -/
  widelyPublicizesDeedsAndSpiritOfHeroesAndMartyrs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19MediaPublicity :
    LegalModel (MediaPublicityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 19 "1"
       "广播电台、电视台、报刊出版单位、互联网信息服务提供者，应当通过播放或者刊登英雄烈士题材作品、发布公益广告、开设专栏等方式，广泛宣传英雄烈士事迹和精神。"
     methods := [.literal]
     conclusion := "媒体及互联网信息服务提供者通过播放刊登作品、公益广告、专栏等方式 ∧ 广泛宣传英雄烈士事迹和精神的，第19条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条两要件：媒体及互联网信息服务提供者宣传方式与广泛宣传英雄烈士事迹精神的认定由外部事实或有权解释核定。"
     externalFacts := ["广播电台、电视台、报刊出版单位、互联网信息服务提供者是否通过播放或者刊登英雄烈士题材作品、发布公益广告、开设专栏等方式", "是否广泛宣传英雄烈士事迹和精神"] },
   fun f =>
     f.mediaBroadcastPublishWorksRunPublicServiceAdsAndOpenColumns.and
       f.widelyPublicizesDeedsAndSpiritOfHeroesAndMartyrs⟩

theorem art19_media_publicity_iff (f : MediaPublicityFacts) :
    art19MediaPublicity.expected f = .established ↔
      (f.mediaBroadcastPublishWorksRunPublicServiceAdsAndOpenColumns = .established ∧
        f.widelyPublicizesDeedsAndSpiritOfHeroesAndMartyrs = .established) := by
  unfold art19MediaPublicity
  simp only [FactStatus.and_eq_established_iff]

theorem art19_media_publicity_negated_iff (f : MediaPublicityFacts) :
    art19MediaPublicity.expected f = .negated ↔
      (f.mediaBroadcastPublishWorksRunPublicServiceAdsAndOpenColumns = .negated ∨
        f.widelyPublicizesDeedsAndSpiritOfHeroesAndMartyrs = .negated) := by
  unfold art19MediaPublicity
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_media_publicity_edges :
    art19MediaPublicity.expected ⟨.established, .established⟩ = .established ∧
    art19MediaPublicity.expected ⟨.negated, .established⟩ = .negated ∧
    art19MediaPublicity.expected ⟨.established, .negated⟩ = .negated ∧
    art19MediaPublicity.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19MediaPublicity.reading.source.provision.article.base,
        art19MediaPublicity.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity
