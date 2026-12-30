import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十七条、第二百九十八条：非法携带武器、管制刀具、爆炸物参加集会、游行、示威罪；破坏集会、游行、示威罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第二百九十七条：违反法律规定，携带武器、管制刀具或者爆炸物参加集会、游行、示威的，
处三年以下有期徒刑、拘役、管制或者剥夺政治权利。
第二百九十八条：扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威，造成公共秩序混乱的，
处五年以下有期徒刑、拘役、管制或者剥夺政治权利。

本模块按「第297条构成要件 → 第297条有期徒刑幅度 → 第298条构成要件 → 第298条有期徒刑幅度」核验：
第297条构成要件为“违反法律规定 ∧（携带武器 ∨ 携带管制刀具 ∨ 携带爆炸物）∧ 参加集会、游行、示威”；
第298条构成要件为“（扰乱 ∨ 冲击 ∨ 以其他方法破坏）∧ 依法举行的集会、游行、示威 ∧ 造成公共秩序混乱”；
有期徒刑月数依第45条与第99条核定（三年以下 = 6–36 个月；五年以下 = 6–60 个月）。

本模块不认定立法缺陷。“违反法律规定”“武器”“管制刀具”“爆炸物”“参加集会、游行、示威”
“扰乱”“冲击”“以其他方法破坏”“依法举行”“造成公共秩序混乱”的认定，管制、拘役、剥夺政治权利的适用，
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAssemblyWeaponsAndDisruption

open CnLaw CnLaw.Organization

/-! ## 一、第297条：非法携带武器、管制刀具、爆炸物参加集会、游行、示威罪的构成要件 -/

@[legal_model] structure CarryingWeaponsToAssemblyFacts where
  /-- 违反法律规定。 -/
  violatesLegalProvisions : FactStatus
  /-- 携带武器。 -/
  carriesWeapon : FactStatus
  /-- 携带管制刀具。 -/
  carriesControlledKnife : FactStatus
  /-- 携带爆炸物。 -/
  carriesExplosive : FactStatus
  /-- 参加集会、游行、示威。 -/
  joinsAssemblyProcessionDemonstration : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art297CarryingWeaponsToAssemblyElements :
    LegalModel (CarryingWeaponsToAssemblyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 297 "1"
       "违反法律规定，携带武器、管制刀具或者爆炸物参加集会、游行、示威的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "违反法律规定，携带武器、管制刀具或者爆炸物之一参加集会、游行、示威的，第297条非法携带武器、管制刀具、爆炸物参加集会、游行、示威罪的构成要件成立；若不违反法律规定、未参加集会、游行、示威，或者三类物品均未携带，则构成要件不成立。"
     scopeNote := "只核第297条的构成要件：违反法律规定 ∧（携带武器 ∨ 携带管制刀具 ∨ 携带爆炸物）∧ 参加集会、游行、示威；“违反法律规定”“武器”“管制刀具”“爆炸物”“参加集会、游行、示威”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反法律规定，是否携带武器、管制刀具或者爆炸物，是否参加集会、游行、示威。"] },
   fun f =>
     (f.violatesLegalProvisions.and
       ((f.carriesWeapon.or f.carriesControlledKnife).or f.carriesExplosive)).and
       f.joinsAssemblyProcessionDemonstration⟩

theorem art297_carrying_weapons_to_assembly_elements_iff (f : CarryingWeaponsToAssemblyFacts) :
    art297CarryingWeaponsToAssemblyElements.expected f = .established ↔
      f.violatesLegalProvisions = .established ∧
        (f.carriesWeapon = .established ∨ f.carriesControlledKnife = .established ∨
          f.carriesExplosive = .established) ∧
        f.joinsAssemblyProcessionDemonstration = .established := by
  unfold art297CarryingWeaponsToAssemblyElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art297_carrying_weapons_to_assembly_elements_negated_iff
    (f : CarryingWeaponsToAssemblyFacts) :
    art297CarryingWeaponsToAssemblyElements.expected f = .negated ↔
      f.violatesLegalProvisions = .negated ∨
        (f.carriesWeapon = .negated ∧ f.carriesControlledKnife = .negated ∧
          f.carriesExplosive = .negated) ∨
        f.joinsAssemblyProcessionDemonstration = .negated := by
  unfold art297CarryingWeaponsToAssemblyElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art297_carrying_weapons_to_assembly_elements_edges :
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .undetermined, .established, .established, .established⟩ = .established ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .undetermined, .undetermined, .established, .established⟩ = .established ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .negated, .established, .negated, .established⟩ = .established ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.negated, .established, .negated, .negated, .established⟩ = .negated ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art297CarryingWeaponsToAssemblyElements.expected
        ⟨.established, .established, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第297条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AssemblyCrimeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art297FixedTermBounds :
    LegalModel (AssemblyCrimeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 297 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第297条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第297条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与剥夺政治权利不在本模型。"
     scopeNote := "只核第297条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art297_fixed_term_bounds_iff (f : AssemblyCrimeFixedTermFacts) :
    art297FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art297FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art297_fixed_term_bounds_negated_iff (f : AssemblyCrimeFixedTermFacts) :
    art297FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art297FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art297_fixed_term_bounds_edges :
    art297FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art297FixedTermBounds.expected ⟨6⟩ = .established ∧
    art297FixedTermBounds.expected ⟨36⟩ = .established ∧
    art297FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第298条：破坏集会、游行、示威罪的构成要件 -/

@[legal_model] structure DisruptingLawfulAssemblyFacts where
  /-- 扰乱依法举行的集会、游行、示威。 -/
  disruptsLawfulAssembly : FactStatus
  /-- 冲击依法举行的集会、游行、示威。 -/
  stormsLawfulAssembly : FactStatus
  /-- 以其他方法破坏依法举行的集会、游行、示威。 -/
  disruptsByOtherMeans : FactStatus
  /-- 集会、游行、示威依法举行。 -/
  assemblyLawfullyHeld : FactStatus
  /-- 造成公共秩序混乱。 -/
  causesPublicOrderDisorder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art298DisruptingLawfulAssemblyElements :
    LegalModel (DisruptingLawfulAssemblyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 298 "1"
       "扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威，造成公共秩序混乱的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威，造成公共秩序混乱的，第298条破坏集会、游行、示威罪的构成要件成立；若三种行为均未实施、集会游行示威并非依法举行，或者未造成公共秩序混乱，则构成要件不成立。"
     scopeNote := "只核第298条的构成要件：（扰乱 ∨ 冲击 ∨ 以其他方法破坏）∧ 依法举行的集会、游行、示威 ∧ 造成公共秩序混乱；“扰乱”“冲击”“以其他方法破坏”“依法举行”“造成公共秩序混乱”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威，集会、游行、示威是否依法举行，是否造成公共秩序混乱。"] },
   fun f =>
     ((f.disruptsLawfulAssembly.or f.stormsLawfulAssembly).or f.disruptsByOtherMeans).and
       (f.assemblyLawfullyHeld.and f.causesPublicOrderDisorder)⟩

theorem art298_disrupting_lawful_assembly_elements_iff (f : DisruptingLawfulAssemblyFacts) :
    art298DisruptingLawfulAssemblyElements.expected f = .established ↔
      (f.disruptsLawfulAssembly = .established ∨ f.stormsLawfulAssembly = .established ∨
        f.disruptsByOtherMeans = .established) ∧
        f.assemblyLawfullyHeld = .established ∧
        f.causesPublicOrderDisorder = .established := by
  unfold art298DisruptingLawfulAssemblyElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art298_disrupting_lawful_assembly_elements_negated_iff
    (f : DisruptingLawfulAssemblyFacts) :
    art298DisruptingLawfulAssemblyElements.expected f = .negated ↔
      (f.disruptsLawfulAssembly = .negated ∧ f.stormsLawfulAssembly = .negated ∧
        f.disruptsByOtherMeans = .negated) ∨
        f.assemblyLawfullyHeld = .negated ∨
        f.causesPublicOrderDisorder = .negated := by
  unfold art298DisruptingLawfulAssemblyElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art298_disrupting_lawful_assembly_elements_edges :
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.undetermined, .established, .established, .established, .established⟩ = .established ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.undetermined, .undetermined, .established, .established, .established⟩ = .established ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.negated, .established, .negated, .established, .established⟩ = .established ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.negated, .negated, .established, .established, .established⟩ = .established ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.established, .negated, .negated, .established, .negated⟩ = .negated ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.undetermined, .negated, .negated, .established, .established⟩ = .undetermined ∧
    art298DisruptingLawfulAssemblyElements.expected
        ⟨.established, .negated, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第298条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] def art298FixedTermBounds :
    LegalModel (AssemblyCrimeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 298 "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第298条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第298条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制与剥夺政治权利不在本模型。"
     scopeNote := "只核第298条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art298_fixed_term_bounds_iff (f : AssemblyCrimeFixedTermFacts) :
    art298FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art298FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art298_fixed_term_bounds_negated_iff (f : AssemblyCrimeFixedTermFacts) :
    art298FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art298FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art298_fixed_term_bounds_edges :
    art298FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art298FixedTermBounds.expected ⟨6⟩ = .established ∧
    art298FixedTermBounds.expected ⟨60⟩ = .established ∧
    art298FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art297CarryingWeaponsToAssemblyElements.reading.source.provision.article.base,
        art297CarryingWeaponsToAssemblyElements.reading.source.provision.paragraph),
      (art297FixedTermBounds.reading.source.provision.article.base,
        art297FixedTermBounds.reading.source.provision.paragraph),
      (art298DisruptingLawfulAssemblyElements.reading.source.provision.article.base,
        art298DisruptingLawfulAssemblyElements.reading.source.provision.paragraph),
      (art298FixedTermBounds.reading.source.provision.article.base,
        art298FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(297, "1"), (297, "1"), (298, "1"), (298, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art297FixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art298FixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalAssemblyWeaponsAndDisruption
