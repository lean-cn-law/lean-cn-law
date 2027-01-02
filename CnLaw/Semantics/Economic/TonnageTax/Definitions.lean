import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第二十一条：用语含义

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第二十一条：

本法及所附《吨税税目税率表》下列用语的含义：

净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。

非机动船舶，是指自身没有动力装置，依靠外力驱动的船舶。

非机动驳船，是指在船舶登记机关登记为驳船的非机动船舶。

捕捞、养殖渔船，是指在中华人民共和国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。

拖船，是指专门用于拖（推）动运输船舶的专业作业船舶。

吨税执照期限，是指按照公历年、日计算的期间。

本模块核验第21条：六项用语均有法定含义（净吨位、非机动船舶、非机动驳船、捕捞养殖渔船、拖船、吨税执照期限）→ 第21条要求成立。
各项含义的具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.Definitions

open CnLaw CnLaw.Organization

@[legal_model] structure DefinitionsFacts where
  /-- 净吨位：船籍国（地区）政府签发或授权签发的船舶吨位证明书上标明的净吨位。 -/
  netTonnageDefinedPerCertificate : FactStatus
  /-- 非机动船舶：自身没有动力装置，依靠外力驱动的船舶。 -/
  nonSelfPropelledShipDefinition : FactStatus
  /-- 非机动驳船：在船舶登记机关登记为驳船的非机动船舶。 -/
  nonSelfPropelledBargeDefinition : FactStatus
  /-- 捕捞、养殖渔船：在中国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。 -/
  fishingOrAquacultureVesselDefinition : FactStatus
  /-- 拖船：专门用于拖（推）动运输船舶的专业作业船舶。 -/
  tugboatDefinition : FactStatus
  /-- 吨税执照期限：按照公历年、日计算的期间。 -/
  licensePeriodDefinition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21Definitions :
    LegalModel (DefinitionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_051", "2017-12-27"⟩ 21 "1"
       "本法及所附《吨税税目税率表》下列用语的含义：\n净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。\n非机动船舶，是指自身没有动力装置，依靠外力驱动的船舶。\n非机动驳船，是指在船舶登记机关登记为驳船的非机动船舶。\n捕捞、养殖渔船，是指在中华人民共和国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。\n拖船，是指专门用于拖（推）动运输船舶的专业作业船舶。\n吨税执照期限，是指按照公历年、日计算的期间。"
     methods := [.literal]
     conclusion := "第21条六项用语均有法定含义的，第21条要求成立；任一用语定义不成立的不成立。"
     scopeNote := "只核第21条六项用语定义；各项含义的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否净吨位按船籍国或地区政府签发或授权签发的船舶吨位证明书标明的净吨位，是否非机动船舶自身无动力装置依靠外力驱动，是否非机动驳船在船舶登记机关登记为驳船的非机动船舶，是否捕捞养殖渔船在中国渔业船舶管理部门登记为捕捞船或养殖船，是否拖船专门用于拖（推）动运输船舶的专业作业船舶，是否吨税执照期限按公历年日计算。"] },
   fun f =>
     (((((f.netTonnageDefinedPerCertificate.and
        f.nonSelfPropelledShipDefinition).and
        f.nonSelfPropelledBargeDefinition).and
        f.fishingOrAquacultureVesselDefinition).and
        f.tugboatDefinition).and
        f.licensePeriodDefinition)⟩

theorem art21_definitions_iff (f : DefinitionsFacts) :
    art21Definitions.expected f = .established ↔
      (f.netTonnageDefinedPerCertificate = .established ∧
        f.nonSelfPropelledShipDefinition = .established ∧
        f.nonSelfPropelledBargeDefinition = .established ∧
        f.fishingOrAquacultureVesselDefinition = .established ∧
        f.tugboatDefinition = .established ∧
        f.licensePeriodDefinition = .established) := by
  unfold art21Definitions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_definitions_negated_iff (f : DefinitionsFacts) :
    art21Definitions.expected f = .negated ↔
      (f.netTonnageDefinedPerCertificate = .negated ∨
        f.nonSelfPropelledShipDefinition = .negated ∨
        f.nonSelfPropelledBargeDefinition = .negated ∨
        f.fishingOrAquacultureVesselDefinition = .negated ∨
        f.tugboatDefinition = .negated ∨
        f.licensePeriodDefinition = .negated) := by
  unfold art21Definitions
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_definitions_edges :
    art21Definitions.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art21Definitions.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art21Definitions.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art21Definitions.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art21Definitions.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art21Definitions.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art21Definitions.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art21Definitions.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21Definitions.reading.source.provision.article.base,
        art21Definitions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(21, "1")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.Definitions
