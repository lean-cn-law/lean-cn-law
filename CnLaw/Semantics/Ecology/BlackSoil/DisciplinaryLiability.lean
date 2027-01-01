import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第二十九条：违反本法的行政处分分级

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第二十九条：

违反本法规定，国务院农业农村、自然资源等有关部门、县级以上地方人民政府及其有关部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：

（一）截留、挪用或者未按照规定使用黑土地保护资金；

（二）对破坏黑土地的行为，发现或者接到举报未及时查处；

（三）其他不依法履行黑土地保护职责导致黑土地资源和生态环境遭受破坏的行为。

本模块按处分档次拆为三个条件规范模型：一般处分（警告、记过或记大过）、情节较重处分（降级或撤职）、情节严重处分（开除）。每个模型均以“实施列举行为之一 ∧ 对应情节”为条件，以给予对应处分为后果。
本模块不认定立法缺陷；列举行为、情节轻重、处分及责任人员，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.DisciplinaryLiability

open CnLaw CnLaw.Organization

@[legal_model] structure OrdinaryFacts where
  /-- 实施第二十九条列举行为之一。 -/
  commitsOneOfListedProhibitedBehaviors : FactStatus
  /-- 情节一般（未达情节较重、情节严重）。 -/
  circumstancesAreOrdinary : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分。 -/
  imposesWarningDemeritOrMajorDemeritDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29Ordinary :
    LegalModel (OrdinaryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 29 "1"
       "违反本法规定，国务院农业农村、自然资源等有关部门、县级以上地方人民政府及其有关部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n（一）截留、挪用或者未按照规定使用黑土地保护资金；\n（二）对破坏黑土地的行为，发现或者接到举报未及时查处；\n（三）其他不依法履行黑土地保护职责导致黑土地资源和生态环境遭受破坏的行为。"
     methods := [.literal]
     conclusion := "实施列举行为之一且情节一般的，须给予警告、记过或者记大过处分；任一前提不成立视为未触发。"
     scopeNote := "只核第29条一般处分档次：列举三类行为、情节一般及警告记过记大过处分由外部事实或有权解释核定；责任人员为直接负责的主管人员和其他直接责任人员。"
     externalFacts := ["是否实施第二十九条列举行为之一", "是否情节一般", "是否给予警告、记过或者记大过处分"] },
   fun f =>
     (f.commitsOneOfListedProhibitedBehaviors.and
        f.circumstancesAreOrdinary).not.or
        f.imposesWarningDemeritOrMajorDemeritDiscipline⟩

theorem art29_ordinary_iff (f : OrdinaryFacts) :
    art29Ordinary.expected f = .established ↔
      (f.commitsOneOfListedProhibitedBehaviors = .negated ∨
        f.circumstancesAreOrdinary = .negated ∨
        f.imposesWarningDemeritOrMajorDemeritDiscipline = .established) := by
  unfold art29Ordinary
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art29_ordinary_negated_iff (f : OrdinaryFacts) :
    art29Ordinary.expected f = .negated ↔
      (f.commitsOneOfListedProhibitedBehaviors = .established ∧
        f.circumstancesAreOrdinary = .established ∧
        f.imposesWarningDemeritOrMajorDemeritDiscipline = .negated) := by
  unfold art29Ordinary
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art29_ordinary_edges :
    art29Ordinary.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art29Ordinary.expected ⟨.established, .established, .established⟩ = .established ∧
    art29Ordinary.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29Ordinary.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art29Ordinary.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art29Ordinary.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art29Ordinary.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure RelativelySeriousFacts where
  /-- 实施第二十九条列举行为之一。 -/
  commitsOneOfListedProhibitedBehaviors : FactStatus
  /-- 情节较重。 -/
  circumstancesAreRelativelySerious : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员给予降级或者撤职处分。 -/
  imposesDemotionOrRemovalDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29RelativelySerious :
    LegalModel (RelativelySeriousFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 29 "1"
       "违反本法规定，国务院农业农村、自然资源等有关部门、县级以上地方人民政府及其有关部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n（一）截留、挪用或者未按照规定使用黑土地保护资金；\n（二）对破坏黑土地的行为，发现或者接到举报未及时查处；\n（三）其他不依法履行黑土地保护职责导致黑土地资源和生态环境遭受破坏的行为。"
     methods := [.literal]
     conclusion := "实施列举行为之一且情节较重的，须给予降级或者撤职处分；任一前提不成立视为未触发。"
     scopeNote := "只核第29条情节较重档次：列举三类行为、情节较重及降级撤职处分由外部事实或有权解释核定。"
     externalFacts := ["是否实施第二十九条列举行为之一", "是否情节较重", "是否给予降级或者撤职处分"] },
   fun f =>
     (f.commitsOneOfListedProhibitedBehaviors.and
        f.circumstancesAreRelativelySerious).not.or
        f.imposesDemotionOrRemovalDiscipline⟩

theorem art29_relatively_serious_iff (f : RelativelySeriousFacts) :
    art29RelativelySerious.expected f = .established ↔
      (f.commitsOneOfListedProhibitedBehaviors = .negated ∨
        f.circumstancesAreRelativelySerious = .negated ∨
        f.imposesDemotionOrRemovalDiscipline = .established) := by
  unfold art29RelativelySerious
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art29_relatively_serious_negated_iff (f : RelativelySeriousFacts) :
    art29RelativelySerious.expected f = .negated ↔
      (f.commitsOneOfListedProhibitedBehaviors = .established ∧
        f.circumstancesAreRelativelySerious = .established ∧
        f.imposesDemotionOrRemovalDiscipline = .negated) := by
  unfold art29RelativelySerious
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art29_relatively_serious_edges :
    art29RelativelySerious.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art29RelativelySerious.expected ⟨.established, .established, .established⟩ = .established ∧
    art29RelativelySerious.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29RelativelySerious.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art29RelativelySerious.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art29RelativelySerious.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art29RelativelySerious.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure SeriousFacts where
  /-- 实施第二十九条列举行为之一。 -/
  commitsOneOfListedProhibitedBehaviors : FactStatus
  /-- 情节严重。 -/
  circumstancesAreSerious : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员给予开除处分。 -/
  imposesDismissalDiscipline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29Serious :
    LegalModel (SeriousFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 29 "1"
       "违反本法规定，国务院农业农村、自然资源等有关部门、县级以上地方人民政府及其有关部门有下列行为之一的，对直接负责的主管人员和其他直接责任人员给予警告、记过或者记大过处分；情节较重的，给予降级或者撤职处分；情节严重的，给予开除处分：\n（一）截留、挪用或者未按照规定使用黑土地保护资金；\n（二）对破坏黑土地的行为，发现或者接到举报未及时查处；\n（三）其他不依法履行黑土地保护职责导致黑土地资源和生态环境遭受破坏的行为。"
     methods := [.literal]
     conclusion := "实施列举行为之一且情节严重的，须给予开除处分；任一前提不成立视为未触发。"
     scopeNote := "只核第29条情节严重档次：列举三类行为、情节严重及开除处分由外部事实或有权解释核定。"
     externalFacts := ["是否实施第二十九条列举行为之一", "是否情节严重", "是否给予开除处分"] },
   fun f =>
     (f.commitsOneOfListedProhibitedBehaviors.and
        f.circumstancesAreSerious).not.or
        f.imposesDismissalDiscipline⟩

theorem art29_serious_iff (f : SeriousFacts) :
    art29Serious.expected f = .established ↔
      (f.commitsOneOfListedProhibitedBehaviors = .negated ∨
        f.circumstancesAreSerious = .negated ∨
        f.imposesDismissalDiscipline = .established) := by
  unfold art29Serious
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art29_serious_negated_iff (f : SeriousFacts) :
    art29Serious.expected f = .negated ↔
      (f.commitsOneOfListedProhibitedBehaviors = .established ∧
        f.circumstancesAreSerious = .established ∧
        f.imposesDismissalDiscipline = .negated) := by
  unfold art29Serious
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art29_serious_edges :
    art29Serious.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art29Serious.expected ⟨.established, .established, .established⟩ = .established ∧
    art29Serious.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29Serious.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art29Serious.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art29Serious.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art29Serious.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29Ordinary.reading.source.provision.article.base,
        art29Ordinary.reading.source.provision.paragraph),
     (art29RelativelySerious.reading.source.provision.article.base,
        art29RelativelySerious.reading.source.provision.paragraph),
     (art29Serious.reading.source.provision.article.base,
        art29Serious.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "1"), (29, "1")] := rfl

end CnLaw.Semantics.BlackSoil.DisciplinaryLiability
