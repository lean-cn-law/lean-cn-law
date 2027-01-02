import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第五条：司法行政部门指导与基层人民法院业务指导

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第五条：

国务院司法行政部门负责指导全国的人民调解工作，县级以上地方人民政府司法行政部门负责指导本行政区域的人民调解工作。

基层人民法院对人民调解委员会调解民间纠纷进行业务指导。

本模块分句及分款核验第5条：
- 第1款第一句：国务院司法行政部门指导全国人民调解工作 → 要求成立。
- 第1款第二句：县级以上地方人民政府司法行政部门指导本行政区域人民调解工作 → 要求成立。
- 第2款：基层人民法院对人民调解委员会调解民间纠纷进行业务指导 → 要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.Guidance

open CnLaw CnLaw.Organization

@[legal_model] structure NationalGuidanceFacts where
  /-- 国务院司法行政部门负责指导全国的人民调解工作。 -/
  stateCouncilJudicialAdministrationGuidesNationalWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5NationalGuidance :
    LegalModel (NationalGuidanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 5 "1"
       "国务院司法行政部门负责指导全国的人民调解工作，县级以上地方人民政府司法行政部门负责指导本行政区域的人民调解工作。"
     methods := [.literal]
     conclusion := "国务院司法行政部门负责指导全国的人民调解工作的，第5条第1款第一句要求成立；否则不成立。"
     scopeNote := "只核第5条第1款第一句：国务院司法行政部门职责的认定由外部事实或有权解释核定。"
     externalFacts := ["国务院司法行政部门是否负责指导全国的人民调解工作。"] },
   fun f => f.stateCouncilJudicialAdministrationGuidesNationalWork⟩

theorem art5_national_guidance_iff (f : NationalGuidanceFacts) :
    art5NationalGuidance.expected f = .established ↔
      f.stateCouncilJudicialAdministrationGuidesNationalWork = .established := by
  unfold art5NationalGuidance
  rfl

theorem art5_national_guidance_negated_iff (f : NationalGuidanceFacts) :
    art5NationalGuidance.expected f = .negated ↔
      f.stateCouncilJudicialAdministrationGuidesNationalWork = .negated := by
  unfold art5NationalGuidance
  rfl

theorem art5_national_guidance_edges :
    art5NationalGuidance.expected ⟨.established⟩ = .established ∧
    art5NationalGuidance.expected ⟨.negated⟩ = .negated ∧
    art5NationalGuidance.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure LocalGuidanceFacts where
  /-- 县级以上地方人民政府司法行政部门负责指导本行政区域的人民调解工作。 -/
  localJudicialAdministrationGuidesWorkInRegion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5LocalGuidance :
    LegalModel (LocalGuidanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 5 "1"
       "国务院司法行政部门负责指导全国的人民调解工作，县级以上地方人民政府司法行政部门负责指导本行政区域的人民调解工作。"
     methods := [.literal]
     conclusion := "县级以上地方人民政府司法行政部门负责指导本行政区域人民调解工作的，第5条第1款第二句要求成立；否则不成立。"
     scopeNote := "只核第5条第1款第二句：县级以上地方司法行政部门职责的认定由外部事实或有权解释核定。"
     externalFacts := ["县级以上地方人民政府司法行政部门是否负责指导本行政区域的人民调解工作。"] },
   fun f => f.localJudicialAdministrationGuidesWorkInRegion⟩

theorem art5_local_guidance_iff (f : LocalGuidanceFacts) :
    art5LocalGuidance.expected f = .established ↔
      f.localJudicialAdministrationGuidesWorkInRegion = .established := by
  unfold art5LocalGuidance
  rfl

theorem art5_local_guidance_negated_iff (f : LocalGuidanceFacts) :
    art5LocalGuidance.expected f = .negated ↔
      f.localJudicialAdministrationGuidesWorkInRegion = .negated := by
  unfold art5LocalGuidance
  rfl

theorem art5_local_guidance_edges :
    art5LocalGuidance.expected ⟨.established⟩ = .established ∧
    art5LocalGuidance.expected ⟨.negated⟩ = .negated ∧
    art5LocalGuidance.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure BasicCourtGuidanceFacts where
  /-- 基层人民法院对人民调解委员会调解民间纠纷进行业务指导。 -/
  basicCourtGivesProfessionalGuidanceOnMediation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5BasicCourtGuidance :
    LegalModel (BasicCourtGuidanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 5 "2"
       "基层人民法院对人民调解委员会调解民间纠纷进行业务指导。"
     methods := [.literal]
     conclusion := "基层人民法院对人民调解委员会调解民间纠纷进行业务指导的，第5条第2款要求成立；否则不成立。"
     scopeNote := "只核第5条第2款：基层人民法院及业务指导的认定由外部事实或有权解释核定。"
     externalFacts := ["基层人民法院是否对人民调解委员会调解民间纠纷进行业务指导。"] },
   fun f => f.basicCourtGivesProfessionalGuidanceOnMediation⟩

theorem art5_basic_court_guidance_iff (f : BasicCourtGuidanceFacts) :
    art5BasicCourtGuidance.expected f = .established ↔
      f.basicCourtGivesProfessionalGuidanceOnMediation = .established := by
  unfold art5BasicCourtGuidance
  rfl

theorem art5_basic_court_guidance_negated_iff (f : BasicCourtGuidanceFacts) :
    art5BasicCourtGuidance.expected f = .negated ↔
      f.basicCourtGivesProfessionalGuidanceOnMediation = .negated := by
  unfold art5BasicCourtGuidance
  rfl

theorem art5_basic_court_guidance_edges :
    art5BasicCourtGuidance.expected ⟨.established⟩ = .established ∧
    art5BasicCourtGuidance.expected ⟨.negated⟩ = .negated ∧
    art5BasicCourtGuidance.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5NationalGuidance.reading.source.provision.article.base,
        art5NationalGuidance.reading.source.provision.paragraph),
     (art5LocalGuidance.reading.source.provision.article.base,
        art5LocalGuidance.reading.source.provision.paragraph),
     (art5BasicCourtGuidance.reading.source.provision.article.base,
        art5BasicCourtGuidance.reading.source.provision.paragraph)] =
      [(5, "1"), (5, "1"), (5, "2")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.Guidance
