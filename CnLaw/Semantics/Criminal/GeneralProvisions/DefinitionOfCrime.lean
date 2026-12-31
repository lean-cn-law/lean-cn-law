import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十三条：犯罪的定义

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十三条：

一切危害国家主权、领土完整和安全，分裂国家、颠覆人民民主专政的政权和推翻社会主义制度，破坏社会秩序和经济秩序，侵犯国有财产或者劳动群众集体所有的财产，侵犯公民私人所有的财产，侵犯公民的人身权利、民主权利和其他权利，以及其他危害社会的行为，依照法律应当受刑罚处罚的，都是犯罪，但是情节显著轻微危害不大的，不认为是犯罪。

本模块核验第13条的三项规则：
危害社会的行为（七类择一）：危害国家主权、领土完整和安全；分裂国家、颠覆人民民主专政的政权和推翻社会主义制度；破坏社会秩序和经济秩序；侵犯国有财产或者劳动群众集体所有的财产；侵犯公民私人所有的财产；侵犯公民的人身权利、民主权利和其他权利；其他危害社会的行为；
犯罪的定义：危害社会的行为 ∧ 依照法律应当受刑罚处罚 ∧ 不具有“情节显著轻微危害不大” → 都是犯罪；
但书：情节显著轻微 ∧ 危害不大 → 不认为是犯罪。
“情节显著轻微”“危害不大”“依照法律应当受刑罚处罚”的认定，具体罪名的构成要件与第14条、第15条、第16条，不在本模型。

本模块不认定立法缺陷。“情节显著轻微”“危害不大”“依照法律应当受刑罚处罚”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDefinitionOfCrime

open CnLaw CnLaw.Organization

/-! ## 一、第13条：危害社会的行为（七类择一） -/

@[legal_model] structure HarmfulActFacts where
  /-- 危害国家主权、领土完整和安全。 -/
  endangersSovereigntyTerritorialIntegrityAndSecurity : FactStatus
  /-- 分裂国家、颠覆人民民主专政的政权和推翻社会主义制度。 -/
  splitsStateSubvertsRegimeOrOverthrowsSocialistSystem : FactStatus
  /-- 破坏社会秩序和经济秩序。 -/
  disruptsSocialOrEconomicOrder : FactStatus
  /-- 侵犯国有财产或者劳动群众集体所有的财产。 -/
  infringesStateOrCollectiveOwnedProperty : FactStatus
  /-- 侵犯公民私人所有的财产。 -/
  infringesCitizensPrivateProperty : FactStatus
  /-- 侵犯公民的人身权利、民主权利和其他权利。 -/
  infringesCitizensPersonalDemocraticOrOtherRights : FactStatus
  /-- 其他危害社会的行为。 -/
  otherHarmfulSocialActs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13HarmfulActDefinition :
    LegalModel (HarmfulActFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 13 "1"
       "一切危害国家主权、领土完整和安全，分裂国家、颠覆人民民主专政的政权和推翻社会主义制度，破坏社会秩序和经济秩序，侵犯国有财产或者劳动群众集体所有的财产，侵犯公民私人所有的财产，侵犯公民的人身权利、民主权利和其他权利，以及其他危害社会的行为"
     methods := [.literal, .systematic]
     conclusion := "具有第13条所列七类危害社会的行为之一（择一）的，属于危害社会的行为；七类均不成立的，不属于。"
     scopeNote := "只核第13条所列危害社会行为七类的择一刻画；各类型的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有第13条所列七类危害社会的行为之一（逐类）。"] },
   fun f =>
     (((((f.endangersSovereigntyTerritorialIntegrityAndSecurity.or
           f.splitsStateSubvertsRegimeOrOverthrowsSocialistSystem).or
          f.disruptsSocialOrEconomicOrder).or
         f.infringesStateOrCollectiveOwnedProperty).or
        f.infringesCitizensPrivateProperty).or
       f.infringesCitizensPersonalDemocraticOrOtherRights).or
       f.otherHarmfulSocialActs⟩

theorem art13_harmful_act_definition_iff (f : HarmfulActFacts) :
    art13HarmfulActDefinition.expected f = .established ↔
      (f.endangersSovereigntyTerritorialIntegrityAndSecurity = .established ∨
        f.splitsStateSubvertsRegimeOrOverthrowsSocialistSystem = .established ∨
        f.disruptsSocialOrEconomicOrder = .established ∨
        f.infringesStateOrCollectiveOwnedProperty = .established ∨
        f.infringesCitizensPrivateProperty = .established ∨
        f.infringesCitizensPersonalDemocraticOrOtherRights = .established ∨
        f.otherHarmfulSocialActs = .established) := by
  unfold art13HarmfulActDefinition
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art13_harmful_act_definition_negated_iff (f : HarmfulActFacts) :
    art13HarmfulActDefinition.expected f = .negated ↔
      (f.endangersSovereigntyTerritorialIntegrityAndSecurity = .negated ∧
        f.splitsStateSubvertsRegimeOrOverthrowsSocialistSystem = .negated ∧
        f.disruptsSocialOrEconomicOrder = .negated ∧
        f.infringesStateOrCollectiveOwnedProperty = .negated ∧
        f.infringesCitizensPrivateProperty = .negated ∧
        f.infringesCitizensPersonalDemocraticOrOtherRights = .negated ∧
        f.otherHarmfulSocialActs = .negated) := by
  unfold art13HarmfulActDefinition
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art13_harmful_act_definition_edges :
    art13HarmfulActDefinition.expected ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art13HarmfulActDefinition.expected ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art13HarmfulActDefinition.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art13HarmfulActDefinition.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art13HarmfulActDefinition.expected ⟨.undetermined, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第13条：犯罪的定义（危害社会的行为 ∧ 依照法律应当受刑罚处罚） -/

@[legal_model] structure CrimeDefinitionFacts where
  /-- 危害社会的行为。 -/
  commitsHarmfulSocialAct : FactStatus
  /-- 依照法律应当受刑罚处罚。 -/
  punishableByLaw : FactStatus
  /-- 情节显著轻微危害不大。 -/
  circumstancesSignificantlyMinorAndHarmInsignificant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CrimeDefinition :
    LegalModel (CrimeDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 13 "1"
       "一切危害国家主权、领土完整和安全，分裂国家、颠覆人民民主专政的政权和推翻社会主义制度，破坏社会秩序和经济秩序，侵犯国有财产或者劳动群众集体所有的财产，侵犯公民私人所有的财产，侵犯公民的人身权利、民主权利和其他权利，以及其他危害社会的行为，依照法律应当受刑罚处罚的，都是犯罪，但是情节显著轻微危害不大的，不认为是犯罪。"
     methods := [.literal]
     conclusion := "危害社会的行为 ∧ 依照法律应当受刑罚处罚 ∧ 不具有“情节显著轻微危害不大”的，第13条属于犯罪；三要件之一不成立的不适用（但书成立的，不认为是犯罪）。"
     scopeNote := "只核第13条犯罪定义的三要件：“情节显著轻微”“危害不大”“依照法律应当受刑罚处罚”的认定由外部事实或有权解释核定；具体罪名的构成要件与第14条、第15条、第16条不在本模型。"
     externalFacts := ["是否危害社会的行为，是否依照法律应当受刑罚处罚，是否情节显著轻微危害不大。"] },
   fun f =>
     (f.commitsHarmfulSocialAct.and f.punishableByLaw).and
       f.circumstancesSignificantlyMinorAndHarmInsignificant.not⟩

theorem art13_crime_definition_iff (f : CrimeDefinitionFacts) :
    art13CrimeDefinition.expected f = .established ↔
      (f.commitsHarmfulSocialAct = .established ∧
        f.punishableByLaw = .established ∧
        f.circumstancesSignificantlyMinorAndHarmInsignificant = .negated) := by
  unfold art13CrimeDefinition
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art13_crime_definition_negated_iff (f : CrimeDefinitionFacts) :
    art13CrimeDefinition.expected f = .negated ↔
      (f.commitsHarmfulSocialAct = .negated ∨ f.punishableByLaw = .negated ∨
        f.circumstancesSignificantlyMinorAndHarmInsignificant = .established) := by
  unfold art13CrimeDefinition
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art13_crime_definition_edges :
    art13CrimeDefinition.expected ⟨.established, .established, .negated⟩ = .established ∧
    art13CrimeDefinition.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art13CrimeDefinition.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art13CrimeDefinition.expected ⟨.established, .established, .established⟩ = .negated ∧
    art13CrimeDefinition.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第13条但书：情节显著轻微危害不大的，不认为是犯罪 -/

@[legal_model] structure ButBookFacts where
  /-- 情节显著轻微。 -/
  circumstancesSignificantlyMinor : FactStatus
  /-- 危害不大。 -/
  harmInsignificant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13ButBook :
    LegalModel (ButBookFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 13 "1"
       "但是情节显著轻微危害不大的，不认为是犯罪。"
     methods := [.literal]
     conclusion := "情节显著轻微 ∧ 危害不大的，第13条但书不认为是犯罪；二要件之一不成立的不适用但书。"
     scopeNote := "只核第13条但书“情节显著轻微危害不大的，不认为是犯罪”的二要件：“情节显著轻微”“危害不大”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否情节显著轻微，是否危害不大。"] },
   fun f => f.circumstancesSignificantlyMinor.and f.harmInsignificant⟩

theorem art13_but_book_iff (f : ButBookFacts) :
    art13ButBook.expected f = .established ↔
      f.circumstancesSignificantlyMinor = .established ∧
        f.harmInsignificant = .established := by
  unfold art13ButBook
  simp only [FactStatus.and_eq_established_iff]

theorem art13_but_book_negated_iff (f : ButBookFacts) :
    art13ButBook.expected f = .negated ↔
      f.circumstancesSignificantlyMinor = .negated ∨ f.harmInsignificant = .negated := by
  unfold art13ButBook
  simp only [FactStatus.and_eq_negated_iff]

theorem art13_but_book_edges :
    art13ButBook.expected ⟨.established, .established⟩ = .established ∧
    art13ButBook.expected ⟨.negated, .established⟩ = .negated ∧
    art13ButBook.expected ⟨.established, .negated⟩ = .negated ∧
    art13ButBook.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13HarmfulActDefinition.reading.source.provision.article.base,
        art13HarmfulActDefinition.reading.source.provision.paragraph),
      (art13CrimeDefinition.reading.source.provision.article.base,
        art13CrimeDefinition.reading.source.provision.paragraph),
      (art13ButBook.reading.source.provision.article.base,
        art13ButBook.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(13, "1"), (13, "1"), (13, "1")] := rfl

end CnLaw.Semantics.CriminalDefinitionOfCrime
