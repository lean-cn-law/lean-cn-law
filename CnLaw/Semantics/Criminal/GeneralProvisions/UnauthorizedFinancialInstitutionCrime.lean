import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十四条：擅自设立金融机构罪与伪造、变造、转让金融机构经营许可证、批准文件罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十四条第一款：未经国家有关主管部门批准，擅自设立商业银行、证券交易所、期货交易所、
证券公司、期货经纪公司、保险公司或者其他金融机构的，处三年以下有期徒刑或者拘役，
并处或者单处二万元以上二十万元以下罚金；情节严重的，处三年以上十年以下有期徒刑，
并处五万元以上五十万元以下罚金。
第二款：伪造、变造、转让商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司
或者其他金融机构的经营许可证或者批准文件的，依照前款的规定处罚。
第三款：单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照第一款的规定处罚。

本模块分六部分核验第174条：
一、第1款擅自设立金融机构罪的构成要件：未经国家有关主管部门批准 ∧ 擅自设立金融机构；
二、第2款伪造、变造、转让金融机构经营许可证、批准文件罪的构成要件：伪造、变造、转让三项行为
按三值强 Kleene 析取判断，且依前款的规定处罚；
三、两档法定刑：第1款、第2款之罪责任成立 ∧ 情节严重否定 → 基本档（三年以下有期徒刑或者拘役，
并处或者单处二万元以上二十万元以下罚金）；责任成立 ∧ 情节严重成立 → 加重档
（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；两档互斥；
四、两档有期徒刑幅度：基本档 6–36 个月（第45条六个月下限、第99条“以下”包括本数），
加重档 36–120 个月（第99条“以上”“以下”包括本数）；拘役不在本模型；
五、两档罚金幅度：基本档二万元以上二十万元以下（2_000_000–20_000_000 分），
加重档五万元以上五十万元以下（5_000_000–50_000_000 分），以整数分精确表示；
六、第3款单位犯罪转致：单位 ∧ 犯前两款罪之一 → 对单位判处罚金，并对其直接负责的主管人员
和其他直接责任人员依照第一款的规定处罚。

本模块不认定立法缺陷。“未经国家有关主管部门批准”“擅自设立”“金融机构”“伪造”“变造”“转让”
“经营许可证或者批准文件”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定、
金融机构列举中“其他金融机构”的具体范围、罚金数额的裁量、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalUnauthorizedFinancialInstitution

open CnLaw CnLaw.Organization

/-! ## 一、第174条第1款：擅自设立金融机构罪的构成要件 -/

@[legal_model] structure UnauthorizedInstitutionFacts where
  /-- 未经国家有关主管部门批准。 -/
  withoutCompetentAuthorityApproval : FactStatus
  /-- 擅自设立商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构。 -/
  establishesFinancialInstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art174Elements :
    LegalModel (UnauthorizedInstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "未经国家有关主管部门批准，擅自设立商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal]
     conclusion := "未经国家有关主管部门批准，擅自设立商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的，第174条第1款擅自设立金融机构罪构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第174条第1款构成要件：未经国家有关主管部门批准 ∧ 擅自设立金融机构（包括商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的开放列举）；“未经批准”“擅自设立”“其他金融机构”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未经国家有关主管部门批准，是否擅自设立金融机构。"] },
   fun f => f.withoutCompetentAuthorityApproval.and f.establishesFinancialInstitution⟩

theorem art174_elements_iff (f : UnauthorizedInstitutionFacts) :
    art174Elements.expected f = .established ↔
      f.withoutCompetentAuthorityApproval = .established ∧
        f.establishesFinancialInstitution = .established := by
  unfold art174Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art174_elements_negated_iff (f : UnauthorizedInstitutionFacts) :
    art174Elements.expected f = .negated ↔
      f.withoutCompetentAuthorityApproval = .negated ∨
        f.establishesFinancialInstitution = .negated := by
  unfold art174Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art174_elements_edges :
    art174Elements.expected ⟨.established, .established⟩ = .established ∧
    art174Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art174Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art174Elements.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art174Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第174条第2款：伪造、变造、转让金融机构经营许可证、批准文件罪的构成要件 -/

@[legal_model] structure LicenseDocumentFacts where
  /-- 伪造金融机构经营许可证或者批准文件。 -/
  forgesLicenseOrApproval : FactStatus
  /-- 变造金融机构经营许可证或者批准文件。 -/
  altersLicenseOrApproval : FactStatus
  /-- 转让金融机构经营许可证或者批准文件。 -/
  transfersLicenseOrApproval : FactStatus
  deriving DecidableEq, Repr

/-- 第174条第2款三项行为（伪造、变造、转让金融机构经营许可证或者批准文件）的三值强 Kleene 析取：
任一项成立即成立，三项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第174条第2款伪造、变造、转让三项行为的三值析取辅助函数"]
def art174AnyLicenseConduct (f : LicenseDocumentFacts) : FactStatus :=
  (f.forgesLicenseOrApproval.or f.altersLicenseOrApproval).or f.transfersLicenseOrApproval

theorem art174_any_license_conduct_established_iff (f : LicenseDocumentFacts) :
    art174AnyLicenseConduct f = .established ↔
      f.forgesLicenseOrApproval = .established ∨
        f.altersLicenseOrApproval = .established ∨
          f.transfersLicenseOrApproval = .established := by
  unfold art174AnyLicenseConduct
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art174_any_license_conduct_negated_iff (f : LicenseDocumentFacts) :
    art174AnyLicenseConduct f = .negated ↔
      f.forgesLicenseOrApproval = .negated ∧
        f.altersLicenseOrApproval = .negated ∧
          f.transfersLicenseOrApproval = .negated := by
  unfold art174AnyLicenseConduct
  simp only [FactStatus.or_eq_negated_iff]
  grind

@[legal_model] def art174Para2Elements :
    LegalModel (LicenseDocumentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "2"
       "伪造、变造、转让商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的经营许可证或者批准文件的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "伪造、变造、转让商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的经营许可证或者批准文件，三项行为之一成立（三值强 Kleene 析取）的，第174条第2款构成要件成立，并依照第174条第1款的规定处罚；三项行为均不成立的不成立。"
     scopeNote := "只核第174条第2款构成要件：伪造 ∨ 变造 ∨ 转让金融机构经营许可证或者批准文件（三值强 Kleene 析取）；“伪造”“变造”“转让”“经营许可证或者批准文件”的认定由外部事实或有权解释核定；“依照前款的规定处罚”指适用第1款两档法定刑。"
     externalFacts := ["是否伪造、变造、转让金融机构经营许可证或者批准文件。"] },
   fun f => art174AnyLicenseConduct f⟩

theorem art174_para2_elements_iff (f : LicenseDocumentFacts) :
    art174Para2Elements.expected f = .established ↔
      f.forgesLicenseOrApproval = .established ∨
        f.altersLicenseOrApproval = .established ∨
          f.transfersLicenseOrApproval = .established := by
  unfold art174Para2Elements
  simp only [art174AnyLicenseConduct, FactStatus.or_eq_established_iff]
  grind

theorem art174_para2_elements_negated_iff (f : LicenseDocumentFacts) :
    art174Para2Elements.expected f = .negated ↔
      f.forgesLicenseOrApproval = .negated ∧
        f.altersLicenseOrApproval = .negated ∧
          f.transfersLicenseOrApproval = .negated := by
  unfold art174Para2Elements
  simp only [art174AnyLicenseConduct, FactStatus.or_eq_negated_iff]
  grind

theorem art174_para2_elements_edges :
    art174Para2Elements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art174Para2Elements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art174Para2Elements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art174Para2Elements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art174Para2Elements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art174Para2Elements.expected ⟨.negated, .undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第174条两档法定刑：基本档与情节严重加重档（第2款依照前款规定处罚） -/

@[legal_model] structure Art174PenaltyFacts where
  /-- 第174条第1款擅自设立金融机构罪构成要件成立。 -/
  para1ElementsEstablished : FactStatus
  /-- 第174条第2款伪造、变造、转让金融机构经营许可证、批准文件罪构成要件成立。 -/
  para2ElementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第174条责任基础：第1款构成要件成立 ∨ 第2款构成要件成立（第2款依照前款的规定处罚），
按三值强 Kleene 析取判断。 -/
@[legal_auxiliary "第174条第1款与第2款责任基础的三值析取辅助函数"]
def art174Liability (f : Art174PenaltyFacts) : FactStatus :=
  f.para1ElementsEstablished.or f.para2ElementsEstablished

/-- 第174条两档法定刑分量：第一分量为“处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金”
基本档，第二分量为“情节严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”
加重档。两档互斥。 -/
@[legal_model] def art174PenaltyTiers :
    LegalModel (Art174PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "未经国家有关主管部门批准，擅自设立商业银行、证券交易所、期货交易所、证券公司、期货经纪公司、保险公司或者其他金融机构的，处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金；情节严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第174条第1款或者第2款构成要件成立（第2款依照前款的规定处罚）且情节严重否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金）；责任基础成立且情节严重成立 → 加重档（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；两档互斥。"
     scopeNote := "只核第174条两档法定刑选择：第1款与第2款构成要件按三值强 Kleene 析取构成责任基础，情节严重成立进入加重档，否定且责任基础成立为基本档；拘役、罚金的具体适用与宣告刑裁量不在本模型。"
     externalFacts := ["第174条第1款构成要件是否成立，第2款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (art174Liability f |>.and f.seriousCircumstances.not,
      art174Liability f |>.and f.seriousCircumstances)⟩

theorem art174_penalty_tiers_iff (f : Art174PenaltyFacts) :
    ((art174PenaltyTiers.expected f).1 = .established ↔
      (f.para1ElementsEstablished = .established ∨
          f.para2ElementsEstablished = .established) ∧
        f.seriousCircumstances = .negated) ∧
    ((art174PenaltyTiers.expected f).2 = .established ↔
      (f.para1ElementsEstablished = .established ∨
          f.para2ElementsEstablished = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art174PenaltyTiers art174Liability
  cases f with
  | mk p1 p2 s => cases p1 <;> cases p2 <;> cases s <;> decide

theorem art174_penalty_tiers_negated_iff (f : Art174PenaltyFacts) :
    ((art174PenaltyTiers.expected f).1 = .negated ↔
      (f.para1ElementsEstablished = .negated ∧
          f.para2ElementsEstablished = .negated) ∨
        f.seriousCircumstances = .established) ∧
    ((art174PenaltyTiers.expected f).2 = .negated ↔
      (f.para1ElementsEstablished = .negated ∧
          f.para2ElementsEstablished = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art174PenaltyTiers art174Liability
  cases f with
  | mk p1 p2 s => cases p1 <;> cases p2 <;> cases s <;> decide

theorem art174_penalty_tiers_exclusive (f : Art174PenaltyFacts) :
    ¬ ((art174PenaltyTiers.expected f).1 = .established ∧
        (art174PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk p1 p2 s => cases p1 <;> cases p2 <;> cases s <;> decide

theorem art174_penalty_tiers_edges :
    (art174PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art174PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art174PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .established ∧
    (art174PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art174PenaltyTiers.expected ⟨.negated, .negated, .established⟩).2 = .negated ∧
    (art174PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art174PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art174PenaltyTiers.expected ⟨.negated, .established, .established⟩).2 = .established ∧
    (art174PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).1 = .undetermined ∧
    (art174PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).2 = .undetermined ∧
    (art174PenaltyTiers.expected ⟨.negated, .negated, .undetermined⟩).1 = .negated := by
  decide

/-! ## 四、第174条两档有期徒刑幅度：基本档 6–36 月、加重档 36–120 月 -/

@[legal_model] structure Institution174FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art174BasicFixedTermBounds :
    LegalModel (Institution174FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "处三年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第174条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第174条第1款基本档“三年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 36 个月之间（含本数）；第2款依照前款的规定处罚，同受此幅度约束；拘役、罚金不在本模型。"
     scopeNote := "只核第174条基本档（第1款，第2款依照前款处罚）有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art174_basic_fixed_term_bounds_iff (f : Institution174FixedTermFacts) :
    art174BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art174BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art174_basic_fixed_term_bounds_negated_iff (f : Institution174FixedTermFacts) :
    art174BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art174BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art174_basic_fixed_term_bounds_edges :
    art174BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art174BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art174BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art174BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art174AggravatedFixedTermBounds :
    LegalModel (Institution174FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第174条加重档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第174条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；第2款依照前款的规定处罚，同受此幅度约束；罚金不在本模型。"
     scopeNote := "只核第174条加重档（情节严重）有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art174_aggravated_fixed_term_bounds_iff (f : Institution174FixedTermFacts) :
    art174AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art174AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art174_aggravated_fixed_term_bounds_negated_iff (f : Institution174FixedTermFacts) :
    art174AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art174AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art174_aggravated_fixed_term_bounds_edges :
    art174AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art174AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art174AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art174AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 五、第174条两档罚金幅度：基本档二万元以上二十万元以下、加重档五万元以上五十万元以下 -/

@[legal_model] structure Institution174FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art174BasicFineRange :
    LegalModel (Institution174FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "并处或者单处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第174条基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第174条基本档（第1款，第2款依照前款处罚）罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art174_basic_fine_range_iff (f : Institution174FineFacts) :
    art174BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art174BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art174_basic_fine_range_negated_iff (f : Institution174FineFacts) :
    art174BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art174BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art174_basic_fine_range_edges :
    art174BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art174BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art174BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art174BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art174AggravatedFineRange :
    LegalModel (Institution174FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "1"
       "并处五万元以上五十万元以下罚金"
     methods := [.literal]
     conclusion := "第174条加重档（情节严重）罚金须在五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第174条加重档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art174_aggravated_fine_range_iff (f : Institution174FineFacts) :
    art174AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art174AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art174_aggravated_fine_range_negated_iff (f : Institution174FineFacts) :
    art174AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art174AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art174_aggravated_fine_range_edges :
    art174AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art174AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art174AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art174AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 六、第174条第3款：单位犯罪的双罚转致 -/

@[legal_model] structure Art174UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第174条第1款或者第2款之罪。 -/
  commitsPara1Or2Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art174UnitCrime :
    LegalModel (Art174UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 174 "3"
       "单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第174条第1款、第2款之罪的，第174条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     scopeNote := "只核第174条第3款的适用条件：单位 ∧ 犯前两款罪之一；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照第一款处罚的具体裁量由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第174条第1款或者第2款之罪。"] },
   fun f => f.isUnit.and f.commitsPara1Or2Crime⟩

theorem art174_unit_crime_iff (f : Art174UnitCrimeFacts) :
    art174UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsPara1Or2Crime = .established := by
  unfold art174UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art174_unit_crime_negated_iff (f : Art174UnitCrimeFacts) :
    art174UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsPara1Or2Crime = .negated := by
  unfold art174UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art174_unit_crime_edges :
    art174UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art174UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art174UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art174UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art174Elements.reading.source.provision.article.base,
        art174Elements.reading.source.provision.paragraph),
      (art174Para2Elements.reading.source.provision.article.base,
        art174Para2Elements.reading.source.provision.paragraph),
      (art174PenaltyTiers.reading.source.provision.article.base,
        art174PenaltyTiers.reading.source.provision.paragraph),
      (art174BasicFixedTermBounds.reading.source.provision.article.base,
        art174BasicFixedTermBounds.reading.source.provision.paragraph),
      (art174AggravatedFixedTermBounds.reading.source.provision.article.base,
        art174AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art174BasicFineRange.reading.source.provision.article.base,
        art174BasicFineRange.reading.source.provision.paragraph),
      (art174AggravatedFineRange.reading.source.provision.article.base,
        art174AggravatedFineRange.reading.source.provision.paragraph),
      (art174UnitCrime.reading.source.provision.article.base,
        art174UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(174, "1"), (174, "2"), (174, "1"), (174, "1"), (174, "1"), (174, "1"), (174, "1"), (174, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art174BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art174AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalUnauthorizedFinancialInstitution
