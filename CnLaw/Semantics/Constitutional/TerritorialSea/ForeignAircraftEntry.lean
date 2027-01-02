import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第十二条：外国航空器进入领海上空

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第十二条：

外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。

本模块核验第12条：外国航空器进入中国领海上空 ∧ （根据该国政府与中国政府签订的协定、协议 ∨ 经中国政府或其授权的机关批准或者接受）→ 第12条要求成立。
协定、批准与进入的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry

open CnLaw CnLaw.Organization

@[legal_model] structure ForeignAircraftEntryFacts where
  /-- 外国航空器进入中国领海上空。 -/
  foreignAircraftEntersPRCTerritorialSeaAirspace : FactStatus
  /-- 根据该国政府与中国政府签订的协定、协议。 -/
  basedOnGovernmentAgreement : FactStatus
  /-- 经中国政府或者其授权的机关批准或者接受。 -/
  approvedOrAcceptedByPRCGovernmentOrAuthorizedOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12ForeignAircraftEntry :
    LegalModel (ForeignAircraftEntryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 12 "1"
       "外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。"
     methods := [.literal]
     conclusion := "外国航空器进入中国领海上空 ∧ （根据政府间协定协议 ∨ 经中国政府或其授权机关批准或接受）的，第12条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第12条两要件：进入领海上空及协定或批准接受条件的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国航空器进入中国领海上空，是否根据该国政府与中国政府签订的协定协议或经中国政府或其授权的机关批准或者接受。"] },
   fun f =>
     f.foreignAircraftEntersPRCTerritorialSeaAirspace.and
       (f.basedOnGovernmentAgreement.or
         f.approvedOrAcceptedByPRCGovernmentOrAuthorizedOrgan)⟩

theorem art12_foreign_aircraft_entry_iff (f : ForeignAircraftEntryFacts) :
    art12ForeignAircraftEntry.expected f = .established ↔
      (f.foreignAircraftEntersPRCTerritorialSeaAirspace = .established ∧
        (f.basedOnGovernmentAgreement = .established ∨
          f.approvedOrAcceptedByPRCGovernmentOrAuthorizedOrgan = .established)) := by
  unfold art12ForeignAircraftEntry
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art12_foreign_aircraft_entry_negated_iff (f : ForeignAircraftEntryFacts) :
    art12ForeignAircraftEntry.expected f = .negated ↔
      (f.foreignAircraftEntersPRCTerritorialSeaAirspace = .negated ∨
        (f.basedOnGovernmentAgreement = .negated ∧
          f.approvedOrAcceptedByPRCGovernmentOrAuthorizedOrgan = .negated)) := by
  unfold art12ForeignAircraftEntry
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art12_foreign_aircraft_entry_edges :
    art12ForeignAircraftEntry.expected ⟨.established, .established, .negated⟩ = .established ∧
    art12ForeignAircraftEntry.expected ⟨.established, .negated, .established⟩ = .established ∧
    art12ForeignAircraftEntry.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art12ForeignAircraftEntry.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art12ForeignAircraftEntry.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12ForeignAircraftEntry.reading.source.provision.article.base,
        art12ForeignAircraftEntry.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.ForeignAircraftEntry
