import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第四条：全面实施乡村振兴战略的指导思想与五项原则

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第四条：

全面实施乡村振兴战略，应当坚持中国共产党的领导，贯彻创新、协调、绿色、开放、共享的新发展理念，走中国特色社会主义乡村振兴道路，促进共同富裕，遵循以下原则：

（一）坚持农业农村优先发展，在干部配备上优先考虑，在要素配置上优先满足，在资金投入上优先保障，在公共服务上优先安排；

（二）坚持农民主体地位，充分尊重农民意愿，保障农民民主权利和其他合法权益，调动农民的积极性、主动性、创造性，维护农民根本利益；

（三）坚持人与自然和谐共生，统筹山水林田湖草沙系统治理，推动绿色发展，推进生态文明建设；

（四）坚持改革创新，充分发挥市场在资源配置中的决定性作用，更好发挥政府作用，推进农业供给侧结构性改革和高质量发展，不断解放和发展乡村社会生产力，激发农村发展活力；

（五）坚持因地制宜、规划先行、循序渐进，顺应村庄发展规律，根据乡村的历史文化、发展现状、区位条件、资源禀赋、产业基础分类推进。

本模块核验第4条：
- 指导思想四项：坚持中国共产党的领导、贯彻新发展理念、走中国特色社会主义乡村振兴道路、促进共同富裕。
- 五项原则：(一)农业农村优先发展；(二)农民主体地位；(三)人与自然和谐共生；(四)改革创新；(五)因地制宜规划先行循序渐进。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples

open CnLaw CnLaw.Organization

@[legal_model] structure PreambleFacts where
  /-- 坚持中国共产党的领导。 -/
  upholdsCPCLeadership : FactStatus
  /-- 贯彻创新、协调、绿色、开放、共享的新发展理念。 -/
  implementsInnovationCoordinationGreenOpenSharingNewDevelopmentPhilosophy : FactStatus
  /-- 走中国特色社会主义乡村振兴道路。 -/
  followsSocialistRuralRevitalizationPathWithChineseCharacteristics : FactStatus
  /-- 促进共同富裕。 -/
  promotesCommonProsperity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Preamble :
    LegalModel (PreambleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 4 "1"
       "全面实施乡村振兴战略，应当坚持中国共产党的领导，贯彻创新、协调、绿色、开放、共享的新发展理念，走中国特色社会主义乡村振兴道路，促进共同富裕，遵循以下原则：\n（一）坚持农业农村优先发展，在干部配备上优先考虑，在要素配置上优先满足，在资金投入上优先保障，在公共服务上优先安排；\n（二）坚持农民主体地位，充分尊重农民意愿，保障农民民主权利和其他合法权益，调动农民的积极性、主动性、创造性，维护农民根本利益；\n（三）坚持人与自然和谐共生，统筹山水林田湖草沙系统治理，推动绿色发展，推进生态文明建设；\n（四）坚持改革创新，充分发挥市场在资源配置中的决定性作用，更好发挥政府作用，推进农业供给侧结构性改革和高质量发展，不断解放和发展乡村社会生产力，激发农村发展活力；\n（五）坚持因地制宜、规划先行、循序渐进，顺应村庄发展规律，根据乡村的历史文化、发展现状、区位条件、资源禀赋、产业基础分类推进。"
     methods := [.literal]
     conclusion := "坚持党的领导 ∧ 贯彻新发展理念 ∧ 走中国特色社会主义乡村振兴道路 ∧ 促进共同富裕四项均成立的，第4条指导思想要求成立；任一项不成立的不成立。"
     scopeNote := "只核第4条指导思想四项：党的领导、新发展理念、乡村振兴道路及共同富裕的认定由外部事实或有权解释核定。"
     externalFacts := ["是否坚持中国共产党的领导", "是否贯彻创新、协调、绿色、开放、共享的新发展理念", "是否走中国特色社会主义乡村振兴道路", "是否促进共同富裕"] },
   fun f =>
     (f.upholdsCPCLeadership.and
        f.implementsInnovationCoordinationGreenOpenSharingNewDevelopmentPhilosophy).and
        (f.followsSocialistRuralRevitalizationPathWithChineseCharacteristics.and
          f.promotesCommonProsperity)⟩

theorem art4_preamble_iff (f : PreambleFacts) :
    art4Preamble.expected f = .established ↔
      (f.upholdsCPCLeadership = .established ∧
        f.implementsInnovationCoordinationGreenOpenSharingNewDevelopmentPhilosophy = .established ∧
        f.followsSocialistRuralRevitalizationPathWithChineseCharacteristics = .established ∧
        f.promotesCommonProsperity = .established) := by
  unfold art4Preamble
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_preamble_negated_iff (f : PreambleFacts) :
    art4Preamble.expected f = .negated ↔
      (f.upholdsCPCLeadership = .negated ∨
        f.implementsInnovationCoordinationGreenOpenSharingNewDevelopmentPhilosophy = .negated ∨
        f.followsSocialistRuralRevitalizationPathWithChineseCharacteristics = .negated ∨
        f.promotesCommonProsperity = .negated) := by
  unfold art4Preamble
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_preamble_edges :
    art4Preamble.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4Preamble.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art4Preamble.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4Preamble.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4Preamble.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4Preamble.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure PrinciplesFacts where
  /-- 第(一)项：坚持农业农村优先发展。 -/
  adheresPriorityDevelopmentOfAgricultureAndRuralAreas : FactStatus
  /-- 第(二)项：坚持农民主体地位。 -/
  adheresPrincipalStatusOfFarmers : FactStatus
  /-- 第(三)项：坚持人与自然和谐共生。 -/
  adheresHarmoniousCoexistenceBetweenHumansAndNature : FactStatus
  /-- 第(四)项：坚持改革创新。 -/
  adheresReformAndInnovation : FactStatus
  /-- 第(五)项：坚持因地制宜、规划先行、循序渐进。 -/
  adheresContextSpecificPlanningFirstAndGradualProgress : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Principles :
    LegalModel (PrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 4 "1"
       "全面实施乡村振兴战略，应当坚持中国共产党的领导，贯彻创新、协调、绿色、开放、共享的新发展理念，走中国特色社会主义乡村振兴道路，促进共同富裕，遵循以下原则：\n（一）坚持农业农村优先发展，在干部配备上优先考虑，在要素配置上优先满足，在资金投入上优先保障，在公共服务上优先安排；\n（二）坚持农民主体地位，充分尊重农民意愿，保障农民民主权利和其他合法权益，调动农民的积极性、主动性、创造性，维护农民根本利益；\n（三）坚持人与自然和谐共生，统筹山水林田湖草沙系统治理，推动绿色发展，推进生态文明建设；\n（四）坚持改革创新，充分发挥市场在资源配置中的决定性作用，更好发挥政府作用，推进农业供给侧结构性改革和高质量发展，不断解放和发展乡村社会生产力，激发农村发展活力；\n（五）坚持因地制宜、规划先行、循序渐进，顺应村庄发展规律，根据乡村的历史文化、发展现状、区位条件、资源禀赋、产业基础分类推进。"
     methods := [.literal]
     conclusion := "第4条五项原则全部成立的，第4条原则要求成立；任一项不成立的不成立。"
     scopeNote := "只核第4条五项原则：农业农村优先发展、农民主体地位、人与自然和谐共生、改革创新及因地制宜规划先行循序渐进的认定由外部事实或有权解释核定。"
     externalFacts := ["是否坚持农业农村优先发展", "是否坚持农民主体地位", "是否坚持人与自然和谐共生", "是否坚持改革创新", "是否坚持因地制宜、规划先行、循序渐进"] },
   fun f =>
     ((f.adheresPriorityDevelopmentOfAgricultureAndRuralAreas.and
        f.adheresPrincipalStatusOfFarmers).and
        (f.adheresHarmoniousCoexistenceBetweenHumansAndNature.and
          (f.adheresReformAndInnovation.and
            f.adheresContextSpecificPlanningFirstAndGradualProgress)))⟩

theorem art4_principles_iff (f : PrinciplesFacts) :
    art4Principles.expected f = .established ↔
      (f.adheresPriorityDevelopmentOfAgricultureAndRuralAreas = .established ∧
        f.adheresPrincipalStatusOfFarmers = .established ∧
        f.adheresHarmoniousCoexistenceBetweenHumansAndNature = .established ∧
        f.adheresReformAndInnovation = .established ∧
        f.adheresContextSpecificPlanningFirstAndGradualProgress = .established) := by
  unfold art4Principles
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_principles_negated_iff (f : PrinciplesFacts) :
    art4Principles.expected f = .negated ↔
      (f.adheresPriorityDevelopmentOfAgricultureAndRuralAreas = .negated ∨
        f.adheresPrincipalStatusOfFarmers = .negated ∨
        f.adheresHarmoniousCoexistenceBetweenHumansAndNature = .negated ∨
        f.adheresReformAndInnovation = .negated ∨
        f.adheresContextSpecificPlanningFirstAndGradualProgress = .negated) := by
  unfold art4Principles
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_principles_edges :
    art4Principles.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art4Principles.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art4Principles.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art4Principles.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4Preamble.reading.source.provision.article.base,
        art4Preamble.reading.source.provision.paragraph),
     (art4Principles.reading.source.provision.article.base,
        art4Principles.reading.source.provision.paragraph)] =
      [(4, "1"), (4, "1")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.OverallPrinciples
