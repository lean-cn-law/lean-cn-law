import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零三条：滥用管理公司、证券职权罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零三条（两款）：

第一款：国家有关主管部门的国家机关工作人员，徇私舞弊，滥用职权，对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请，予以批准或者登记，致使公共财产、国家和人民利益遭受重大损失的，处五年以下有期徒刑或者拘役。
第二款：上级部门强令登记机关及其工作人员实施前款行为的，对其直接负责的主管人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度」分别核验第403条两款：
第1款构成要件为“国家有关主管部门的国家机关工作人员徇私舞弊、滥用职权 ∧ 对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请予以批准或者登记 ∧ 致使公共财产、国家和人民利益遭受重大损失”；
第2款构成要件为“上级部门强令登记机关及其工作人员实施前款行为 ∧ 系直接负责的主管人员”，依照前款的规定处罚；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）。拘役不在本模型。

本模块不认定立法缺陷。“国家有关主管部门的国家机关工作人员”“徇私舞弊”“滥用职权”“不符合法律规定条件的……申请”
“公共财产、国家和人民利益遭受重大损失”“上级部门”“直接负责的主管人员”的认定，自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCompanySecuritiesApprovalAbuse

open CnLaw CnLaw.Organization

/-! ## 一、第403条第1款：滥用管理公司、证券职权罪的构成要件 -/

@[legal_model] structure CompanySecuritiesApprovalAbuseFacts where
  /-- 国家有关主管部门的国家机关工作人员徇私舞弊，滥用职权。 -/
  stateOrganStaffEngagesInFavoritismAndAbuseOfPower : FactStatus
  /-- 对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请，予以批准或者登记。 -/
  approvesIneligibleCompanyOrSecuritiesApplication : FactStatus
  /-- 致使公共财产、国家和人民利益遭受重大损失。 -/
  causesMajorLossToPublicStateOrPeopleInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art403Para1Elements :
    LegalModel (CompanySecuritiesApprovalAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 403 "1"
       "国家有关主管部门的国家机关工作人员，徇私舞弊，滥用职权，对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请，予以批准或者登记，致使公共财产、国家和人民利益遭受重大损失的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "国家有关主管部门的国家机关工作人员徇私舞弊、滥用职权 ∧ 对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请予以批准或者登记 ∧ 致使公共财产、国家和人民利益遭受重大损失的，第403条第1款滥用管理公司、证券职权罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第403条第1款的构成要件：“国家有关主管部门的国家机关工作人员”“徇私舞弊”“滥用职权”“不符合法律规定条件的……申请”“重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家有关主管部门的国家机关工作人员徇私舞弊、滥用职权，是否对不符合条件的申请予以批准或者登记，是否致使公共财产、国家和人民利益遭受重大损失。"] },
   fun f =>
     (f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower.and
       f.approvesIneligibleCompanyOrSecuritiesApplication).and
       f.causesMajorLossToPublicStateOrPeopleInterests⟩

theorem art403_para1_elements_iff (f : CompanySecuritiesApprovalAbuseFacts) :
    art403Para1Elements.expected f = .established ↔
      (f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower = .established ∧
        f.approvesIneligibleCompanyOrSecuritiesApplication = .established ∧
          f.causesMajorLossToPublicStateOrPeopleInterests = .established) := by
  unfold art403Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art403_para1_elements_negated_iff (f : CompanySecuritiesApprovalAbuseFacts) :
    art403Para1Elements.expected f = .negated ↔
      (f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower = .negated ∨
        f.approvesIneligibleCompanyOrSecuritiesApplication = .negated ∨
          f.causesMajorLossToPublicStateOrPeopleInterests = .negated) := by
  unfold art403Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art403_para1_elements_edges :
    art403Para1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art403Para1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art403Para1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art403Para1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art403Para1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art403Para1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第403条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure CompanySecuritiesApprovalAbuseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art403Para1FixedTermBounds :
    LegalModel (CompanySecuritiesApprovalAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 403 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第403条第1款五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第403条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第403条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art403_para1_fixed_term_bounds_iff (f : CompanySecuritiesApprovalAbuseFixedTermFacts) :
    art403Para1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art403Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art403_para1_fixed_term_bounds_negated_iff (f : CompanySecuritiesApprovalAbuseFixedTermFacts) :
    art403Para1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art403Para1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art403_para1_fixed_term_bounds_edges :
    art403Para1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art403Para1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art403Para1FixedTermBounds.expected ⟨60⟩ = .established ∧
    art403Para1FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第403条第2款：上级部门强令行为的直接负责主管人员的责任 -/

@[legal_model] structure SuperiorDepartmentOrderFacts where
  /-- 上级部门强令登记机关及其工作人员实施第1款行为。 -/
  superiorDepartmentOrdersPara1Conduct : FactStatus
  /-- 系直接负责的主管人员。 -/
  isDirectlyResponsiblePerson : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art403Para2Elements :
    LegalModel (SuperiorDepartmentOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 403 "2"
       "上级部门强令登记机关及其工作人员实施前款行为的，对其直接负责的主管人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "上级部门强令登记机关及其工作人员实施第403条第1款行为 ∧ 系直接负责的主管人员的，第403条第2款成立：对其直接负责的主管人员依照前款规定处罚。"
     scopeNote := "只核第403条第2款的适用条件：上级部门强令实施第1款行为 ∧ 系直接负责的主管人员；“上级部门”“强令”“直接负责的主管人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否上级部门强令登记机关及其工作人员实施第1款行为，是否为直接负责的主管人员。"] },
   fun f => f.superiorDepartmentOrdersPara1Conduct.and f.isDirectlyResponsiblePerson⟩

theorem art403_para2_elements_iff (f : SuperiorDepartmentOrderFacts) :
    art403Para2Elements.expected f = .established ↔
      f.superiorDepartmentOrdersPara1Conduct = .established ∧
        f.isDirectlyResponsiblePerson = .established := by
  unfold art403Para2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art403_para2_elements_negated_iff (f : SuperiorDepartmentOrderFacts) :
    art403Para2Elements.expected f = .negated ↔
      f.superiorDepartmentOrdersPara1Conduct = .negated ∨
        f.isDirectlyResponsiblePerson = .negated := by
  unfold art403Para2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art403_para2_elements_edges :
    art403Para2Elements.expected ⟨.established, .established⟩ = .established ∧
    art403Para2Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art403Para2Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art403Para2Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第403条第2款有期徒刑幅度：依照前款（第1款）6–60 个月（第45条、第99条） -/

@[legal_model] structure SuperiorDepartmentOrderFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art403Para2FixedTermBounds :
    LegalModel (SuperiorDepartmentOrderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 403 "2"
       "上级部门强令登记机关及其工作人员实施前款行为的，对其直接负责的主管人员，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 403 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第403条第2款明定对直接负责的主管人员依照前款（第1款）的规定处罚，第1款处五年以下有期徒刑或者拘役。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第403条第2款对直接负责的主管人员依照前款（第1款）规定处罚，“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第403条第2款依前款处罚的有期徒刑闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art403_para2_fixed_term_bounds_iff (f : SuperiorDepartmentOrderFixedTermFacts) :
    art403Para2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art403Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art403_para2_fixed_term_bounds_negated_iff (f : SuperiorDepartmentOrderFixedTermFacts) :
    art403Para2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art403Para2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art403_para2_fixed_term_bounds_edges :
    art403Para2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art403Para2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art403Para2FixedTermBounds.expected ⟨60⟩ = .established ∧
    art403Para2FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art403Para1Elements.reading.source.provision.article.base,
        art403Para1Elements.reading.source.provision.paragraph),
      (art403Para1FixedTermBounds.reading.source.provision.article.base,
        art403Para1FixedTermBounds.reading.source.provision.paragraph),
      (art403Para2Elements.reading.source.provision.article.base,
        art403Para2Elements.reading.source.provision.paragraph),
      (art403Para2FixedTermBounds.reading.source.provision.article.base,
        art403Para2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(403, "1"), (403, "1"), (403, "2"), (403, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art403Para1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art403Para2FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [403, 45, 99] := rfl

end CnLaw.Semantics.CriminalCompanySecuritiesApprovalAbuse
