import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百三十八条：盗窃、抢夺武器装备、军用物资罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百三十八条（两款）：

第一款：盗窃、抢夺武器装备或者军用物资的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。
第二款：盗窃、抢夺枪支、弹药、爆炸物的，依照本法第一百二十七条的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第438条第1款：
构成要件为“盗窃、抢夺武器装备 ∨ 盗窃、抢夺军用物资”；
法定刑分基本档、情节严重档与情节特别严重档（模型以“情节严重∧情节特别严重未成立”为情节严重档、“情节严重∧情节特别严重”为特别严重档，二者互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月；
十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。拘役、无期徒刑与死刑不在本模型。
第2款为转致条款（依照第127条处罚），不在本模块建模。

本模块不认定立法缺陷。“武器装备”“军用物资”“盗窃、抢夺”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalStealingWeaponsMilitarySupplies

open CnLaw CnLaw.Organization

/-! ## 一、第438条第1款：盗窃、抢夺武器装备、军用物资罪的构成要件 -/

@[legal_model] structure StealingWeaponsMilitarySuppliesFacts where
  /-- 盗窃、抢夺武器装备。 -/
  stealsOrSnatchesWeaponsEquipment : FactStatus
  /-- 盗窃、抢夺军用物资。 -/
  stealsOrSnatchesMilitarySupplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art438Elements :
    LegalModel (StealingWeaponsMilitarySuppliesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
       "盗窃、抢夺武器装备或者军用物资的，处五年以下有期徒刑或者拘役；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "盗窃、抢夺武器装备 ∨ 盗窃、抢夺军用物资的，第438条第1款盗窃、抢夺武器装备、军用物资罪的构成要件成立；两种对象均未盗窃、抢夺的不成立。"
     scopeNote := "只核第438条第1款的构成要件（第2款盗窃、抢夺枪支、弹药、爆炸物的转致条款不在本模块）：“武器装备”“军用物资”“盗窃、抢夺”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否盗窃、抢夺武器装备，是否盗窃、抢夺军用物资。"] },
   fun f =>
     f.stealsOrSnatchesWeaponsEquipment.or f.stealsOrSnatchesMilitarySupplies⟩

theorem art438_elements_iff (f : StealingWeaponsMilitarySuppliesFacts) :
    art438Elements.expected f = .established ↔
      (f.stealsOrSnatchesWeaponsEquipment = .established ∨
        f.stealsOrSnatchesMilitarySupplies = .established) := by
  unfold art438Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art438_elements_negated_iff (f : StealingWeaponsMilitarySuppliesFacts) :
    art438Elements.expected f = .negated ↔
      (f.stealsOrSnatchesWeaponsEquipment = .negated ∧
        f.stealsOrSnatchesMilitarySupplies = .negated) := by
  unfold art438Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art438_elements_edges :
    art438Elements.expected ⟨.established, .negated⟩ = .established ∧
    art438Elements.expected ⟨.negated, .established⟩ = .established ∧
    art438Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art438Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art438Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第438条第1款加重档次：情节严重档与情节特别严重档 -/

@[legal_model] structure StealingWeaponsSeriousTierFacts where
  /-- 第438条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第438条第1款两档加重档次分量：第一分量为“情节严重的，处五年以上十年以下有期徒刑”，
第二分量为“情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑”（本模型假设情节特别严重以情节严重为前提）。 -/
@[legal_model] def art438SeriousTiers :
    LegalModel (StealingWeaponsSeriousTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
       "情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
         "处五年以下有期徒刑或者拘役",
         .relatedProvision,
         "第438条第1款前半句规定基本档五年以下有期徒刑或者拘役；其后规定情节严重档与情节特别严重档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重而未达情节特别严重的，处五年以上十年以下有期徒刑；构成要件成立且情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑。"
     scopeNote := "只核第438条第1款的情节严重档与情节特别严重档；“情节严重”“情节特别严重”的认定与宣告刑裁量由外部核定；无期徒刑、死刑不在本模型。"
     assumptions := ["情节特别严重以情节严重为前提。"]
     externalFacts := ["第438条第1款构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        (FactStatus.not f.especiallySeriousCircumstances),
      (f.elementsEstablished.and f.seriousCircumstances).and
        f.especiallySeriousCircumstances)⟩

theorem art438_serious_tiers_iff (f : StealingWeaponsSeriousTierFacts) :
    ((art438SeriousTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art438SeriousTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art438SeriousTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art438_serious_tiers_negated_iff (f : StealingWeaponsSeriousTierFacts) :
    ((art438SeriousTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art438SeriousTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art438SeriousTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art438_serious_tiers_exclusive (f : StealingWeaponsSeriousTierFacts) :
    ¬ ((art438SeriousTiers.expected f).1 = .established ∧
        (art438SeriousTiers.expected f).2 = .established) := by
  cases f with
  | mk e s p => cases e <;> cases s <;> cases p <;> simp [art438SeriousTiers, FactStatus.and, FactStatus.not]

theorem art438_serious_tiers_edges :
    (art438SeriousTiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art438SeriousTiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art438SeriousTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art438SeriousTiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art438SeriousTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art438SeriousTiers.expected ⟨.established, .negated, .established⟩).2 = .negated ∧
    (art438SeriousTiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art438SeriousTiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  unfold art438SeriousTiers
  decide

/-! ## 三、第438条第1款有期徒刑幅度：基本档 6–60 月、情节严重档 60–120 月、情节特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure StealingWeaponsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art438BasicFixedTermBounds :
    LegalModel (StealingWeaponsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第438条第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第438条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第438条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art438_basic_fixed_term_bounds_iff (f : StealingWeaponsFixedTermFacts) :
    art438BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art438BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art438_basic_fixed_term_bounds_negated_iff (f : StealingWeaponsFixedTermFacts) :
    art438BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art438BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art438_basic_fixed_term_bounds_edges :
    art438BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art438BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art438BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art438BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art438SeriousFixedTermBounds :
    LegalModel (StealingWeaponsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第438条第1款情节严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第438条第1款情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art438_serious_fixed_term_bounds_iff (f : StealingWeaponsFixedTermFacts) :
    art438SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art438SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art438_serious_fixed_term_bounds_negated_iff (f : StealingWeaponsFixedTermFacts) :
    art438SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art438SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art438_serious_fixed_term_bounds_edges :
    art438SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art438SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art438SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art438SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art438EspeciallySeriousFixedTermBounds :
    LegalModel (StealingWeaponsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 438 "1"
       "情节特别严重的，处十年以上有期徒刑、无期徒刑或者死刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条特别严重档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第438条第1款情节特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第438条第1款情节特别严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art438_especially_serious_fixed_term_bounds_iff (f : StealingWeaponsFixedTermFacts) :
    art438EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art438EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art438_especially_serious_fixed_term_bounds_negated_iff
    (f : StealingWeaponsFixedTermFacts) :
    art438EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art438EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art438_especially_serious_fixed_term_bounds_edges :
    art438EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art438EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art438EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art438EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art438Elements.reading.source.provision.article.base,
        art438Elements.reading.source.provision.paragraph),
      (art438SeriousTiers.reading.source.provision.article.base,
        art438SeriousTiers.reading.source.provision.paragraph),
      (art438BasicFixedTermBounds.reading.source.provision.article.base,
        art438BasicFixedTermBounds.reading.source.provision.paragraph),
      (art438SeriousFixedTermBounds.reading.source.provision.article.base,
        art438SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art438EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art438EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(438, "1"), (438, "1"), (438, "1"), (438, "1"), (438, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art438BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art438SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art438EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对加重档次模型内的辅助法源（同条第1款基本档）。
example : art438SeriousTiers.supporting.map
    (fun s => s.provision.article.base) = [438] := rfl

end CnLaw.Semantics.CriminalStealingWeaponsMilitarySupplies
