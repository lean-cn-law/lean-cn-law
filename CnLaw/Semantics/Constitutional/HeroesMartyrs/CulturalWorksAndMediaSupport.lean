import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第十八条：文化、新闻出版、广电、电影、网信部门鼓励支持英雄烈士题材作品

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第十八条：

文化、新闻出版、广播电视、电影、网信等部门应当鼓励和支持以英雄烈士事迹为题材、弘扬英雄烈士精神的优秀文学艺术作品、广播电视节目以及出版物的创作生产和宣传推广。

本模块核验第18条：文化、新闻出版、广播电视、电影、网信等部门鼓励和支持以英雄烈士事迹为题材、弘扬英雄烈士精神的优秀作品创作生产和宣传推广 → 第18条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport

open CnLaw CnLaw.Organization

@[legal_model] structure CulturalWorksSupportFacts where
  /-- 文化、新闻出版、广播电视、电影、网信等部门鼓励和支持以英雄烈士事迹为题材、弘扬英雄烈士精神的优秀文学艺术作品、广播电视节目以及出版物的创作生产和宣传推广。 -/
  departmentsEncourageCreationProductionAndPromotionOfOutstandingHeroesAndMartyrsThemedWorks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18CulturalWorksSupport :
    LegalModel (CulturalWorksSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_045", "2018-04-27"⟩ 18 "1"
       "文化、新闻出版、广播电视、电影、网信等部门应当鼓励和支持以英雄烈士事迹为题材、弘扬英雄烈士精神的优秀文学艺术作品、广播电视节目以及出版物的创作生产和宣传推广。"
     methods := [.literal]
     conclusion := "文化、新闻出版、广播电视、电影、网信等部门鼓励支持英雄烈士题材优秀作品创作生产和宣传推广的，第18条要求成立；否则不成立。"
     scopeNote := "只核第18条：相关部门、英雄烈士题材作品及鼓励支持创作生产和宣传推广的认定由外部事实或有权解释核定。"
     externalFacts := ["文化、新闻出版、广播电视、电影、网信等部门是否鼓励和支持以英雄烈士事迹为题材、弘扬英雄烈士精神的优秀文学艺术作品、广播电视节目以及出版物的创作生产和宣传推广"] },
   fun f =>
     f.departmentsEncourageCreationProductionAndPromotionOfOutstandingHeroesAndMartyrsThemedWorks⟩

theorem art18_cultural_works_support_iff (f : CulturalWorksSupportFacts) :
    art18CulturalWorksSupport.expected f = .established ↔
      f.departmentsEncourageCreationProductionAndPromotionOfOutstandingHeroesAndMartyrsThemedWorks = .established := by
  unfold art18CulturalWorksSupport
  rfl

theorem art18_cultural_works_support_negated_iff (f : CulturalWorksSupportFacts) :
    art18CulturalWorksSupport.expected f = .negated ↔
      f.departmentsEncourageCreationProductionAndPromotionOfOutstandingHeroesAndMartyrsThemedWorks = .negated := by
  unfold art18CulturalWorksSupport
  rfl

theorem art18_cultural_works_support_edges :
    art18CulturalWorksSupport.expected ⟨.established⟩ = .established ∧
    art18CulturalWorksSupport.expected ⟨.negated⟩ = .negated ∧
    art18CulturalWorksSupport.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18CulturalWorksSupport.reading.source.provision.article.base,
        art18CulturalWorksSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.CulturalWorksAndMediaSupport
