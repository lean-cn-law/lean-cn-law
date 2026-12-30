import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 家庭教育促进法第9、38条 社会支持义务与基层指导服务
2021-10-23 通过，2022-01-01 施行。2026-12-30 核对公布文本及主席令第九十八号。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html
https://www.court.gov.cn/xinshidai/xiangqing/328051.html

固定同一组织。一般义务按核查期间判断，各项活动记录各自限定在同一事项，不拼接不同场次的证据。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.CommunityGuidance
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive CommunityRule where
  | support
  | community
  deriving Repr, DecidableEq

@[legal_model] def supportClause : LegalModel (List CommunityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2021-10-23"⟩ (ArticleId.ordinary 9) "1"
       "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等应当结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持。"
     methods := [.literal]
     conclusion := "有关组织应结合自身工作积极开展家庭教育工作，提供社会支持。"
     scopeNote := "列举保留开放性，不能把一项具体方式作为唯一履行手段。" },
    [.support]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等应当结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持" [.support]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .duty "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等"
    (decode := supportMapping.decodeExact
      "结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持"
      "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等应当结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持")
    (wrongActors := ["未成年人的父母"])

@[legal_model] def communityClause : LegalModel (List CommunityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_028", "2021-10-23"⟩ (ArticleId.ordinary 38) "1"
       "居民委员会、村民委员会可以依托城乡社区公共服务设施，设立社区家长学校等家庭教育指导服务站点，配合家庭教育指导机构组织面向居民、村民的家庭教育知识宣传，为未成年人的父母或者其他监护人提供家庭教育指导服务。"
     methods := [.literal]
     conclusion := "居民委员会、村民委员会可以开展设站、配合宣传和家庭教育指导服务。"
     scopeNote := "区分可选择的方式和已有的活动记录，不从未设站推断违法。" },
    [.community]⟩

@[legal_model] def communityMapping : LegalModel.EnumerationMapping communityClause :=
  communityClause.mapSingleExplicit
    "居民委员会、村民委员会可以依托城乡社区公共服务设施，设立社区家长学校等家庭教育指导服务站点，配合家庭教育指导机构组织面向居民、村民的家庭教育知识宣传，为未成年人的父母或者其他监护人提供家庭教育指导服务" [.community]

@[norm_projection] def communityProjection :
    LegalModel.EnumerationProjection communityClause :=
  communityMapping.statement .permission "居民委员会、村民委员会"
    (decode := communityMapping.decodeExact
      "依托城乡社区公共服务设施，设立社区家长学校等家庭教育指导服务站点，配合家庭教育指导机构组织面向居民、村民的家庭教育知识宣传，为未成年人的父母或者其他监护人提供家庭教育指导服务"
      "居民委员会、村民委员会可以依托城乡社区公共服务设施，设立社区家长学校等家庭教育指导服务站点，配合家庭教育指导机构组织面向居民、村民的家庭教育知识宣传，为未成年人的父母或者其他监护人提供家庭教育指导服务")
    (wrongActors := ["工会"])

example :
    [supportClause.expected, communityClause.expected].flatten =
     [.support, .community] := rfl

/-! ## 两条共列居委会、村委会，第9条另有其他主体 -/

@[legal_model] structure Committee where
  residents : FactStatus
  villagers : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def committeeScope : LegalModel (Committee → FactStatus) :=
  ⟨{ source := communityClause.reading.source
     methods := [.literal]
     conclusion := "居民委员会或村民委员会是本条明示的可开展相关工作的主体。"
     scopeNote := "不据此评价其他主体依别条开展服务的权限。"
     externalFacts := ["所查组织是否为居民委员会、是否为村民委员会。"] },
    fun c => c.residents.or c.villagers⟩

theorem committee_scope_iff (c : Committee) :
    (committeeScope.expected c = .established ↔
      c.residents = .established ∨ c.villagers = .established) ∧
    (committeeScope.expected c = .negated ↔
      c.residents = .negated ∧ c.villagers = .negated) := by
  simp only [committeeScope, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure Groups where
  union : FactStatus
  youthLeague : FactStatus
  disabledFederation : FactStatus
  scienceAssociation : FactStatus
  nextGeneration : FactStatus
  otherCovered : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supportScope : LegalModel (Committee → Groups → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     supporting := [⟨communityClause.reading.source, .relatedProvision, "两条同列居委会和村委会。"⟩]
     methods := [.literal]
     conclusion := "列明组织之一或经另行认定属于等字范围的组织负有社会支持义务。"
     scopeNote := "不将所有未列名组织自动纳入或者排除。"
     externalFacts := ["组织是否为居委会、村委会、工会、共青团、残联、科协、关工委，或属其他适格组织。"] },
    fun c g => (committeeScope.expected c).or
      (g.union.or (g.youthLeague.or (g.disabledFederation.or
        (g.scienceAssociation.or (g.nextGeneration.or g.otherCovered)))))⟩

theorem support_scope_iff (c : Committee) (g : Groups) :
    supportScope.expected c g = .established ↔
      committeeScope.expected c = .established ∨ g.union = .established ∨
      g.youthLeague = .established ∨ g.disabledFederation = .established ∨
      g.scienceAssociation = .established ∨ g.nextGeneration = .established ∨
      g.otherCovered = .established := by
  simp only [supportScope, FactStatus.or_eq_established_iff]

theorem support_scope_excluded (c : Committee) (g : Groups) :
    supportScope.expected c g = .negated ↔
      committeeScope.expected c = .negated ∧ g.union = .negated ∧
      g.youthLeague = .negated ∧ g.disabledFederation = .negated ∧
      g.scienceAssociation = .negated ∧ g.nextGeneration = .negated ∧
      g.otherCovered = .negated := by
  simp only [supportScope, FactStatus.or_eq_negated_iff]

theorem committees_included (c : Committee) (g : Groups)
    (hc : committeeScope.expected c = .established) :
    supportScope.expected c g = .established := (support_scope_iff c g).mpr (.inl hc)

theorem union_and_unlisted :
    let c : Committee := ⟨.negated, .negated⟩
    let g : Groups := ⟨.negated, .negated, .negated, .negated, .negated, .undetermined⟩
    committeeScope.expected c = .negated ∧
    supportScope.expected c { g with union := .established } = .established ∧
    supportScope.expected c g = .undetermined ∧
    supportScope.expected c { g with otherCovered := .established } = .established := by decide

@[legal_model] structure SupportRecord where
  tiedToWork : FactStatus
  activeEducation : FactStatus
  socialSupport : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supportGap : LegalModel (Committee → Groups → SupportRecord → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "负有义务的组织未结合自身工作、未积极开展家庭教育工作或未提供社会支持，存在相应缺口。"
     scopeNote := "依期间内整体工作核定三方面，不以某一活动的缺失推定任何一方面未落实。"
     externalFacts := ["组织身份、与自身工作的关联、家庭教育工作开展情况、社会支持的实际提供情况。"] },
    fun c g p => (supportScope.expected c g).and
      (p.tiedToWork.and (p.activeEducation.and p.socialSupport)).not⟩

theorem support_gap_iff (c : Committee) (g : Groups) (p : SupportRecord) :
    (supportGap.expected c g p = .established ↔ supportScope.expected c g = .established ∧
      (p.tiedToWork = .negated ∨ p.activeEducation = .negated ∨ p.socialSupport = .negated)) ∧
    (supportGap.expected c g p = .negated ↔ supportScope.expected c g = .negated ∨
      (p.tiedToWork = .established ∧ p.activeEducation = .established ∧
       p.socialSupport = .established)) := by
  simp only [supportGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第38条 设站、配合宣传、提供指导分别记录 -/

@[legal_model] def siteRecord :
    LegalModel (Committee → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := communityClause.reading.source
     methods := [.literal]
     conclusion := "记录两类委员会依托城乡社区公共服务设施设立社区家长学校等指导服务站点的情形。"
     scopeNote := "社区家长学校是站点的一个例子。排除本记录不表示违反设站义务。"
     externalFacts := ["委员会身份、是否依托所指设施、是否设立社区家长学校或其他适格家庭教育指导服务站点。"] },
    fun c facility school otherSite =>
      (committeeScope.expected c).and (facility.and (school.or otherSite))⟩

theorem site_record_iff (c : Committee) (f s o : FactStatus) :
    (siteRecord.expected c f s o = .established ↔ committeeScope.expected c = .established ∧
      f = .established ∧ (s = .established ∨ o = .established)) ∧
    (siteRecord.expected c f s o = .negated ↔ committeeScope.expected c = .negated ∨
      f = .negated ∨ (s = .negated ∧ o = .negated)) := by
  simp only [siteRecord, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem no_site_inference :
    let c : Committee := ⟨.negated, .established⟩
    let g : Groups := ⟨.negated, .negated, .negated, .negated, .negated, .undetermined⟩
    siteRecord.expected c .established .negated .negated = .negated ∧
    supportGap.expected c g ⟨.established, .established, .established⟩ = .negated ∧
    supportGap.expected c g ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    supportGap.expected c g ⟨.established, .established, .negated⟩ = .established := by decide

theorem other_site :
    let c : Committee := ⟨.established, .negated⟩
    siteRecord.expected c .established .negated .established = .established ∧
    siteRecord.expected c .established .negated .undetermined = .undetermined ∧
    siteRecord.expected c .undetermined .established .negated = .undetermined := by decide

@[legal_model] structure Outreach where
  assistsInstitution : FactStatus
  familyKnowledge : FactStatus
  forResidents : FactStatus
  forVillagers : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def outreachRecord : LegalModel (Committee → Outreach → FactStatus) :=
  ⟨{ source := communityClause.reading.source
     methods := [.literal]
     conclusion := "记录委员会配合家庭教育指导机构组织面向居民或村民的家庭教育知识宣传。"
     scopeNote := "核对单次活动面向的法定人群，不要求同场兼有两类受众，也不据此认定已经提供个别指导。"
     externalFacts := ["委员会身份、是否配合指导机构组织、宣传内容、活动面向居民和村民的情况。"] },
    fun c a => (committeeScope.expected c).and
      (a.assistsInstitution.and (a.familyKnowledge.and (a.forResidents.or a.forVillagers)))⟩

theorem outreach_iff (c : Committee) (a : Outreach) :
    outreachRecord.expected c a = .established ↔ committeeScope.expected c = .established ∧
      a.assistsInstitution = .established ∧ a.familyKnowledge = .established ∧
      (a.forResidents = .established ∨ a.forVillagers = .established) := by
  simp only [outreachRecord, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem outreach_excluded (c : Committee) (a : Outreach) :
    outreachRecord.expected c a = .negated ↔ committeeScope.expected c = .negated ∨
      a.assistsInstitution = .negated ∨ a.familyKnowledge = .negated ∨
      (a.forResidents = .negated ∧ a.forVillagers = .negated) := by
  simp only [outreachRecord, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Guidance where
  minorChild : FactStatus
  parent : FactStatus
  otherGuardian : FactStatus
  serviceProvided : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def guidanceRecord : LegalModel (Committee → Guidance → FactStatus) :=
  ⟨{ source := communityClause.reading.source
     methods := [.literal]
     conclusion := "记录委员会为未成年人的父母或其他监护人提供的家庭教育指导服务。"
     scopeNote := "按同一被指导人与同一未成年人的关系判断。宣传和设站记录不替代服务事实。"
     externalFacts := ["委员会身份、孩子是否未成年、受指导人是其父母或其他监护人、实际提供家庭教育指导服务。"] },
    fun c p => (committeeScope.expected c).and
      (p.minorChild.and ((p.parent.or p.otherGuardian).and p.serviceProvided))⟩

theorem guidance_iff (c : Committee) (p : Guidance) :
    guidanceRecord.expected c p = .established ↔ committeeScope.expected c = .established ∧
      p.minorChild = .established ∧ (p.parent = .established ∨ p.otherGuardian = .established) ∧
      p.serviceProvided = .established := by
  simp only [guidanceRecord, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem guidance_excluded (c : Committee) (p : Guidance) :
    guidanceRecord.expected c p = .negated ↔ committeeScope.expected c = .negated ∨
      p.minorChild = .negated ∨ (p.parent = .negated ∧ p.otherGuardian = .negated) ∨
      p.serviceProvided = .negated := by
  simp only [guidanceRecord, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem separate_events :
    let c : Committee := ⟨.negated, .established⟩
    outreachRecord.expected c ⟨.established, .established, .negated, .established⟩ = .established ∧
    guidanceRecord.expected c ⟨.established, .negated, .established, .undetermined⟩ = .undetermined ∧
    guidanceRecord.expected c ⟨.established, .negated, .established, .established⟩ = .established ∧
    guidanceRecord.expected c ⟨.established, .negated, .negated, .established⟩ = .negated := by decide

theorem community_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_06_028", "2021-10-23", ArticleId.ordinary n, "1"⟩
    [supportClause.reading, communityClause.reading].map (·.source.provision) = [ref 9, ref 38] ∧
    supportScope.reading.supporting.map (·.source.provision) = [ref 38] := And.intro rfl rfl

end CnLaw.Semantics.Social.FamilyEducation.CommunityGuidance
