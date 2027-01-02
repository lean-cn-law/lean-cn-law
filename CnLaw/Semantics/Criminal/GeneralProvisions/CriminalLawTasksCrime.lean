import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二条：刑法的任务（宣示性条款）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二条：

中华人民共和国刑法的任务，是用刑罚同一切犯罪行为作斗争，以保卫国家安全，保卫人民民主专政的政权和社会主义制度，保护国有财产和劳动群众集体所有的财产，保护公民私人所有的财产，保护公民的人身权利、民主权利和其他权利，维护社会秩序、经济秩序，保障社会主义建设事业的顺利进行。

本模块为宣示性条款的条目化核验：用刑罚同一切犯罪行为作斗争 ∧ 保卫国家安全 ∧ 保卫人民民主专政的政权和社会主义制度 ∧ 保护国有财产和劳动群众集体所有的财产 ∧ 保护公民私人所有的财产 ∧ 保护公民的人身权利、民主权利和其他权利 ∧ 维护社会秩序、经济秩序 ∧ 保障社会主义建设事业的顺利进行 → 第2条刑法任务的范畴要件成立。
本模块不产生具体罪名的定罪处刑后果；第1条与第3条至第5条及具体条文的衔接由法学解释核定。

本模块不认定立法缺陷。各项任务目标的解释性认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLawTasks

open CnLaw CnLaw.Organization

/-! ## 第2条：刑法任务（宣示性条款）的八项 -/

@[legal_model] structure CriminalLawTasksFacts where
  /-- 用刑罚同一切犯罪行为作斗争。 -/
  fightsAllCrimesWithPunishment : FactStatus
  /-- 保卫国家安全。 -/
  safeguardsNationalSecurity : FactStatus
  /-- 保卫人民民主专政的政权和社会主义制度。 -/
  safeguardsPeopleDemocraticDictatorshipAndSocialistSystem : FactStatus
  /-- 保护国有财产和劳动群众集体所有的财产。 -/
  protectsStateAndCollectiveOwnedProperty : FactStatus
  /-- 保护公民私人所有的财产。 -/
  protectsCitizensPrivateProperty : FactStatus
  /-- 保护公民的人身权利、民主权利和其他权利。 -/
  protectsCitizensPersonalDemocraticOrOtherRights : FactStatus
  /-- 维护社会秩序、经济秩序。 -/
  maintainsSocialAndEconomicOrder : FactStatus
  /-- 保障社会主义建设事业的顺利进行。 -/
  safeguardsSocialistConstruction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2CriminalLawTasks :
    LegalModel (CriminalLawTasksFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 2 "1"
       "中华人民共和国刑法的任务，是用刑罚同一切犯罪行为作斗争，以保卫国家安全，保卫人民民主专政的政权和社会主义制度，保护国有财产和劳动群众集体所有的财产，保护公民私人所有的财产，保护公民的人身权利、民主权利和其他权利，维护社会秩序、经济秩序，保障社会主义建设事业的顺利进行。"
     methods := [.literal]
     conclusion := "用刑罚同一切犯罪行为作斗争 ∧ 保卫国家安全 ∧ 保卫人民民主专政的政权和社会主义制度 ∧ 保护国有财产和劳动群众集体所有的财产 ∧ 保护公民私人所有的财产 ∧ 保护公民的人身权利、民主权利和其他权利 ∧ 维护社会秩序、经济秩序 ∧ 保障社会主义建设事业的顺利进行的，第2条刑法任务的范畴要件成立；八项之一不成立的不成立。"
     scopeNote := "第2条为宣示性刑法任务条款，本模型仅核其八项任务的合取，不产生定罪处刑后果；各项任务目标的解释性认定由外部事实或有权解释核定。"
     externalFacts := ["是否用刑罚同一切犯罪行为作斗争，是否保卫国家安全，是否保卫人民民主专政的政权和社会主义制度，是否保护国有财产和劳动群众集体所有的财产，是否保护公民私人所有的财产，是否保护公民的人身权利、民主权利和其他权利，是否维护社会秩序、经济秩序，是否保障社会主义建设事业的顺利进行。"] },
   fun f =>
     ((((((f.fightsAllCrimesWithPunishment.and f.safeguardsNationalSecurity).and
        f.safeguardsPeopleDemocraticDictatorshipAndSocialistSystem).and
        f.protectsStateAndCollectiveOwnedProperty).and
       f.protectsCitizensPrivateProperty).and
      f.protectsCitizensPersonalDemocraticOrOtherRights).and
     f.maintainsSocialAndEconomicOrder).and
     f.safeguardsSocialistConstruction⟩

theorem art2_criminal_law_tasks_iff (f : CriminalLawTasksFacts) :
    art2CriminalLawTasks.expected f = .established ↔
      (f.fightsAllCrimesWithPunishment = .established ∧
        f.safeguardsNationalSecurity = .established ∧
        f.safeguardsPeopleDemocraticDictatorshipAndSocialistSystem = .established ∧
        f.protectsStateAndCollectiveOwnedProperty = .established ∧
        f.protectsCitizensPrivateProperty = .established ∧
        f.protectsCitizensPersonalDemocraticOrOtherRights = .established ∧
        f.maintainsSocialAndEconomicOrder = .established ∧
        f.safeguardsSocialistConstruction = .established) := by
  unfold art2CriminalLawTasks
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art2_criminal_law_tasks_negated_iff (f : CriminalLawTasksFacts) :
    art2CriminalLawTasks.expected f = .negated ↔
      (f.fightsAllCrimesWithPunishment = .negated ∨
        f.safeguardsNationalSecurity = .negated ∨
        f.safeguardsPeopleDemocraticDictatorshipAndSocialistSystem = .negated ∨
        f.protectsStateAndCollectiveOwnedProperty = .negated ∨
        f.protectsCitizensPrivateProperty = .negated ∨
        f.protectsCitizensPersonalDemocraticOrOtherRights = .negated ∨
        f.maintainsSocialAndEconomicOrder = .negated ∨
        f.safeguardsSocialistConstruction = .negated) := by
  unfold art2CriminalLawTasks
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art2_criminal_law_tasks_edges :
    art2CriminalLawTasks.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art2CriminalLawTasks.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art2CriminalLawTasks.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art2CriminalLawTasks.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art2CriminalLawTasks.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art2CriminalLawTasks.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2CriminalLawTasks.reading.source.provision.article.base,
        art2CriminalLawTasks.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.CriminalLawTasks
