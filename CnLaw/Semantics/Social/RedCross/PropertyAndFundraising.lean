import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 红十字会法第17至19条、第25条 财产来源、公益扶持、募捐与财产保护
2017-02-24 修订，2017-05-08 施行。2026-12-30 核对第17至20、25至27、30条及主席令第六十三号。
https://www.huaihua.gov.cn/hsz/c135700/202308/45ca64bcf9bf4911aee89885a356790a.shtml
https://qpredcross.shqp.gov.cn/qpredcross/flfg/20190304/478577.html

区分来源类别与实际权属、扶持条件与扶持事实、依法募捐与实际合规，以及财产禁令与责任。
-/

namespace CnLaw.Semantics.Social.RedCross.PropertyAndFundraising
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive PropertyRule where
  | dues
  | donation
  | proceeds
  | appropriation
  | otherLawful
  | support
  | permission
  | charity
  | protection
  deriving Repr, DecidableEq

@[legal_model] def sourcesClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1"
       "红十字会财产的主要来源："
     methods := [.literal]
     conclusion := "红十字会财产主要来源包括会费、捐赠款物、财产收入、政府拨款和其他合法收入。"
     scopeNote := "法库将五项合录为定义，以下分项逐一核对原文，不将来源归类作为权属证明。" },
    [.dues, .donation, .proceeds, .appropriation, .otherLawful]⟩

@[legal_model] def sourcesMapping : LegalModel.EnumerationMapping sourcesClause :=
  sourcesClause.mapSingleExplicit
    "红十字会财产的主要来源" [.dues, .donation, .proceeds, .appropriation, .otherLawful]

@[norm_projection] def sourcesProjection :
    LegalModel.EnumerationProjection sourcesClause :=
  sourcesMapping.statement .composition "红十字会财产"
    (decode := sourcesMapping.decodeExact
      "主要来源包括：会员会费、境内外捐赠款物、动产和不动产收入、人民政府拨款、其他合法收入"
      "红十字会财产的主要来源")
    (wrongActors := ["会员个人财产"])

@[legal_model] def duesClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1.1"
       "（一）红十字会会员缴纳的会费；"
     methods := [.literal]
     conclusion := "财产来源包括红十字会会员缴纳的会费。"
     scopeNote := "只识别本项所列的来源，其他项目分别检验。" },
    [.dues]⟩

@[legal_model] def duesMapping : LegalModel.EnumerationMapping duesClause :=
  duesClause.mapSingleExplicit "红十字会会员缴纳的会费" [.dues]

@[legal_model] def donationClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1.2"
       "（二）境内外组织和个人捐赠的款物；"
     methods := [.literal]
     conclusion := "财产来源包括境内外组织和个人捐赠的款物。"
     scopeNote := "只识别本项所列的来源，其他项目分别检验。" },
    [.donation]⟩

@[legal_model] def donationMapping : LegalModel.EnumerationMapping donationClause :=
  donationClause.mapSingleExplicit "境内外组织和个人捐赠的款物" [.donation]

@[legal_model] def proceedsClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1.3"
       "（三）动产和不动产的收入；"
     methods := [.literal]
     conclusion := "财产来源包括动产和不动产的收入。"
     scopeNote := "只识别本项所列的来源，其他项目分别检验。" },
    [.proceeds]⟩

@[legal_model] def proceedsMapping : LegalModel.EnumerationMapping proceedsClause :=
  proceedsClause.mapSingleExplicit "动产和不动产的收入" [.proceeds]

@[legal_model] def appropriationClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1.4"
       "（四）人民政府的拨款；"
     methods := [.literal]
     conclusion := "财产来源包括人民政府的拨款。"
     scopeNote := "只识别本项所列的来源，其他项目分别检验。" },
    [.appropriation]⟩

@[legal_model] def appropriationMapping : LegalModel.EnumerationMapping appropriationClause :=
  appropriationClause.mapSingleExplicit "人民政府的拨款" [.appropriation]

@[legal_model] def otherLawfulClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 17) "1.5"
       "（五）其他合法收入。"
     methods := [.literal]
     conclusion := "财产来源包括其他合法收入。"
     scopeNote := "只识别本项所列的来源，其他项目分别检验。" },
    [.otherLawful]⟩

@[legal_model] def otherLawfulMapping : LegalModel.EnumerationMapping otherLawfulClause :=
  otherLawfulClause.mapSingleExplicit "其他合法收入" [.otherLawful]

@[legal_model] def supportClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 18) "1"
       "国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。"
     methods := [.literal]
     conclusion := "国家扶持红十字会兴办且与其宗旨相符的公益事业。"
     scopeNote := "核实公益性质、兴办者和宗旨相符性，不推定具体扶持金额。" },
    [.support]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "国家对红十字会兴办的与其宗旨相符的公益事业给予扶持" [.support]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .duty "国家"
    (decode := supportMapping.decodeExact
      "对红十字会兴办的与其宗旨相符的公益事业给予扶持"
      "国家对红十字会兴办的与其宗旨相符的公益事业给予扶持")
    (prerequisites := ["红十字会兴办的公益事业与其宗旨相符"])
    (wrongActors := ["捐赠人"])

@[legal_model] def permissionClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 19) "1"
       "红十字会可以依法进行募捐活动。"
     methods := [.literal]
     conclusion := "红十字会可以依法进行募捐活动。"
     scopeNote := "按拟开展的募捐核对法律条件，不据此推定已募捐。" },
    [.permission]⟩

@[legal_model] def permissionMapping : LegalModel.EnumerationMapping permissionClause :=
  permissionClause.mapSingleExplicit
    "红十字会可以依法进行募捐活动" [.permission]

@[norm_projection] def permissionProjection :
    LegalModel.EnumerationProjection permissionClause :=
  permissionMapping.statement .permission "红十字会"
    (decode := permissionMapping.decodeExact
      "可以依法进行募捐活动"
      "红十字会可以依法进行募捐活动")
    (prerequisites := ["依法进行"])
    (wrongActors := ["无关企业"])

@[legal_model] def charityClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 19) "1"
       "募捐活动应当符合《中华人民共和国慈善法》的有关规定。"
     methods := [.literal]
     conclusion := "红十字会的募捐活动须符合慈善法的有关规定。"
     scopeNote := "按实际实施的募捐核查，公开与定向募捐的适用条件由外部核实。" },
    [.charity]⟩

@[legal_model] def charityMapping : LegalModel.EnumerationMapping charityClause :=
  charityClause.mapSingleExplicit
    "募捐活动应当符合《中华人民共和国慈善法》的有关规定" [.charity]

@[norm_projection] def charityProjection :
    LegalModel.EnumerationProjection charityClause :=
  charityMapping.statement .duty "红十字会"
    (decode := charityMapping.decodeExact
      "募捐活动应当符合《中华人民共和国慈善法》的有关规定"
      "募捐活动应当符合《中华人民共和国慈善法》的有关规定")
    (prerequisites := ["进行募捐活动"])
    (wrongActors := ["被动受赠的个人"])

@[legal_model] def protectionClause : LegalModel (List PropertyRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ (ArticleId.ordinary 25) "1"
       "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。"
     methods := [.literal]
     conclusion := "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。"
     scopeNote := "不限捐赠款物，不限工作人员。民事、行政和刑事责任另查。" },
    [.protection]⟩

@[legal_model] def protectionMapping : LegalModel.EnumerationMapping protectionClause :=
  protectionClause.mapSingleExplicit
    "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产" [.protection]

@[norm_projection] def protectionProjection :
    LegalModel.EnumerationProjection protectionClause :=
  protectionMapping.statement .prohibition "任何组织和个人"
    (decode := protectionMapping.decodeExact
      "私分、挪用、截留或者侵占红十字会的财产"
      "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产")
    (wrongActors := ["仅红十字会工作人员"])

example :
    [sourcesClause.expected, supportClause.expected, permissionClause.expected,
     charityClause.expected, protectionClause.expected].flatten =
     [.dues, .donation, .proceeds, .appropriation, .otherLawful,
      .support, .permission, .charity, .protection] := rfl

/-! ## 第17条 逐项对照合录的来源 -/

theorem sources_match_items :
    sourcesClause.expected =
      [duesClause.expected, donationClause.expected, proceedsClause.expected,
       appropriationClause.expected, otherLawfulClause.expected].flatten := rfl

/-- 各项均核对同一笔红十字会收入的性质。末项另核合法性。 -/
@[legal_model] structure Income where
  memberDues : FactStatus
  domesticGift : FactStatus
  overseasGift : FactStatus
  movableRevenue : FactStatus
  immovableRevenue : FactStatus
  governmentGrant : FactStatus
  otherIncome : FactStatus
  otherLawful : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def listedSource : LegalModel (Income → FactStatus) :=
  ⟨{ source := sourcesClause.reading.source
     methods := [.literal]
     conclusion := "该笔收入符合红十字会财产主要来源中的一项或多项。"
     scopeNote := "只识别主要来源。未命中不推出违法，命中也不证明权属或已经完成交付。"
     externalFacts := ["是否会员会费、境内或境外组织或个人捐赠的款物、动产或不动产收入、人民政府拨款。",
       "是否其他收入，该项其他收入是否合法。"] },
    fun x => (x.memberDues.or (x.domesticGift.or x.overseasGift)).or
      ((x.movableRevenue.or x.immovableRevenue).or
       (x.governmentGrant.or (x.otherIncome.and x.otherLawful)))⟩

theorem listed_source_iff (x : Income) :
    listedSource.expected x = .established ↔
      (x.memberDues = .established ∨ x.domesticGift = .established ∨
       x.overseasGift = .established) ∨
      ((x.movableRevenue = .established ∨ x.immovableRevenue = .established) ∨
       x.governmentGrant = .established ∨
       (x.otherIncome = .established ∧ x.otherLawful = .established)) := by
  simp only [listedSource, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem listed_source_excluded (x : Income) :
    listedSource.expected x = .negated ↔
      (x.memberDues = .negated ∧ x.domesticGift = .negated ∧ x.overseasGift = .negated) ∧
      ((x.movableRevenue = .negated ∧ x.immovableRevenue = .negated) ∧
       x.governmentGrant = .negated ∧
       (x.otherIncome = .negated ∨ x.otherLawful = .negated)) := by
  simp only [listedSource, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem other_income_needs_legality :
    let x : Income :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .undetermined⟩
    listedSource.expected x = .undetermined ∧
    listedSource.expected { x with otherLawful := .established } = .established ∧
    listedSource.expected { x with otherLawful := .negated } = .negated ∧
    listedSource.expected { x with otherIncome := .negated, memberDues := .established } =
      .established := by decide

/-! ## 第18条 扶持公益事业 -/

@[legal_model] def supportGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "国家对红十字会兴办且与其宗旨相符的公益事业未给予扶持。"
     scopeNote := "审查扶持是否欠缺，不指定拨款这一种形式，也不把一般捐赠认定为国家扶持。"
     externalFacts := ["是否核查国家扶持，是否红十字会兴办，是否公益事业，是否符合该会宗旨，是否给予扶持。"] },
    fun state founded publicBenefit aligned supported =>
      ((state.and founded).and (publicBenefit.and aligned)).and supported.not⟩

theorem support_gap_iff (s f p a g : FactStatus) :
    supportGap.expected s f p a g = .established ↔
      ((s = .established ∧ f = .established) ∧
       (p = .established ∧ a = .established)) ∧ g = .negated := by
  simp only [supportGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem support_gap_excluded (s f p a g : FactStatus) :
    supportGap.expected s f p a g = .negated ↔
      ((s = .negated ∨ f = .negated) ∨ (p = .negated ∨ a = .negated)) ∨
      g = .established := by
  simp only [supportGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem purpose_alignment_matters :
    supportGap.expected .established .established .established .established .negated =
      .established ∧
    supportGap.expected .established .established .established .negated .negated = .negated ∧
    supportGap.expected .established .established .established .undetermined .negated =
      .undetermined := by decide

/-! ## 第19条 拟开展的募捐和实际实施的募捐 -/

@[legal_model] def fundraisingAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := permissionClause.reading.source
     methods := [.literal, .systematic]
     conclusion := "红十字会拟开展的募捐符合慈善法有关规定并满足其他适用法律条件，可以依法进行。"
     scopeNote := "以确定的募捐方案为对象，法律条件依募捐类型等另核，不授予具体资格。"
     externalFacts := ["是否红十字会，该募捐是否满足慈善法有关规定，其他适用法律条件是否满足。"] },
    fun society charityLaw otherRequirements => society.and (charityLaw.and otherRequirements)⟩

theorem fundraising_allowed_iff (r c o : FactStatus) :
    fundraisingAllowed.expected r c o = .established ↔
      r = .established ∧ c = .established ∧ o = .established := by
  simp only [fundraisingAllowed, FactStatus.and_eq_established_iff]

theorem fundraising_allowed_excluded (r c o : FactStatus) :
    fundraisingAllowed.expected r c o = .negated ↔
      r = .negated ∨ c = .negated ∨ o = .negated := by
  simp only [fundraisingAllowed, FactStatus.and_eq_negated_iff]

@[legal_model] def charityGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := charityClause.reading.source
     methods := [.literal]
     conclusion := "红十字会实际开展的募捐不符合慈善法的有关规定。"
     scopeNote := "只查慈善法衔接，未实际募捐排除此项缺口。收到捐赠本身不足以认定已开展募捐。"
     externalFacts := ["是否红十字会，是否实际开展募捐，按实际情形是否符合慈善法的有关规定。"] },
    fun society conducted charityLaw => (society.and conducted).and charityLaw.not⟩

theorem charity_gap_iff (r a c : FactStatus) :
    charityGap.expected r a c = .established ↔
      (r = .established ∧ a = .established) ∧ c = .negated := by
  simp only [charityGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem charity_gap_excluded (r a c : FactStatus) :
    charityGap.expected r a c = .negated ↔
      (r = .negated ∨ a = .negated) ∨ c = .established := by
  simp only [charityGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 仅在主体和慈善法符合性事实相同的情况下联立两个检验。 -/
theorem permission_rules_out_same_charity_gap (r c o a : FactStatus)
    (h : fundraisingAllowed.expected r c o = .established) :
    charityGap.expected r a c = .negated :=
  (charity_gap_excluded r a c).mpr (Or.inr ((fundraising_allowed_iff r c o).mp h).2.1)

theorem gift_without_solicitation :
    listedSource.expected
      ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .undetermined⟩ =
      .established ∧
    charityGap.expected .established .negated .undetermined = .negated ∧
    fundraisingAllowed.expected .established .undetermined .established = .undetermined ∧
    charityGap.expected .established .established .undetermined = .undetermined := by decide

/-! ## 第25条 财产保护 -/

@[legal_model] structure Conduct where
  privateDistribution : FactStatus
  diversion : FactStatus
  withholding : FactStatus
  appropriation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def prohibitedUse :
    LegalModel (FactStatus → FactStatus → FactStatus → Conduct → FactStatus) :=
  ⟨{ source := protectionClause.reading.source
     methods := [.literal]
     conclusion := "组织或个人实施了私分、挪用、截留或者侵占红十字会财产的禁止行为。"
     scopeNote := "财产归属独立核实。第26、27条涉及的身份、后果和法律责任分别判断。"
     externalFacts := ["行为人是否组织或个人，涉案财产是否属于红十字会。",
       "是否构成私分、挪用、截留或者侵占。"] },
    fun organization individual asset c =>
      ((organization.or individual).and asset).and
        ((c.privateDistribution.or c.diversion).or (c.withholding.or c.appropriation))⟩

theorem prohibited_use_iff (o i p : FactStatus) (c : Conduct) :
    prohibitedUse.expected o i p c = .established ↔
      ((o = .established ∨ i = .established) ∧ p = .established) ∧
      ((c.privateDistribution = .established ∨ c.diversion = .established) ∨
       (c.withholding = .established ∨ c.appropriation = .established)) := by
  simp only [prohibitedUse, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem prohibited_use_excluded (o i p : FactStatus) (c : Conduct) :
    prohibitedUse.expected o i p c = .negated ↔
      ((o = .negated ∧ i = .negated) ∨ p = .negated) ∨
      ((c.privateDistribution = .negated ∧ c.diversion = .negated) ∧
       (c.withholding = .negated ∧ c.appropriation = .negated)) := by
  simp only [prohibitedUse, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem ownership_is_separate :
    let c : Conduct := ⟨.negated, .negated, .established, .negated⟩
    prohibitedUse.expected .negated .established .established c = .established ∧
    prohibitedUse.expected .established .negated .established c = .established ∧
    prohibitedUse.expected .negated .established .undetermined c = .undetermined ∧
    prohibitedUse.expected .negated .established .negated c = .negated := by decide

theorem property_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_009", "2017-02-24", ArticleId.ordinary n, p⟩
    [sourcesClause.reading, duesClause.reading, donationClause.reading, proceedsClause.reading,
     appropriationClause.reading, otherLawfulClause.reading, supportClause.reading,
     permissionClause.reading, charityClause.reading, protectionClause.reading].map
      (·.source.provision) =
      [ref 17 "1", ref 17 "1.1", ref 17 "1.2", ref 17 "1.3", ref 17 "1.4", ref 17 "1.5",
       ref 18 "1", ref 19 "1", ref 19 "1", ref 25 "1"] := rfl

end CnLaw.Semantics.Social.RedCross.PropertyAndFundraising
