import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Administrative.AdministrativePenalty.LateSurcharge
import CnLaw.Semantics.Administrative.Archives.Administration
import CnLaw.Semantics.Administrative.CoastGuard.MaritimePowers
import CnLaw.Semantics.Administrative.CompulsoryEducation.SchoolManagement
import CnLaw.Semantics.Administrative.Counterterrorism.Measures
import CnLaw.Semantics.Administrative.CulturalRelics.Protection
import CnLaw.Semantics.Administrative.Customs.Clearance
import CnLaw.Semantics.Administrative.Customs.Guarantee
import CnLaw.Semantics.Administrative.DefenseTransport.ReservesAndLiability
import CnLaw.Semantics.Administrative.Degree.GrantingProcedure
import CnLaw.Semantics.Administrative.DrugControl.Definitions
import CnLaw.Semantics.Administrative.EarthquakeEmergency.Response
import CnLaw.Semantics.Administrative.EmergencyMeasures.WarningResponse
import CnLaw.Semantics.Administrative.EntryExit.DetentionAndRepatriation
import CnLaw.Semantics.Administrative.FireProtection.Regime
import CnLaw.Semantics.Administrative.FirearmsControl.EntryExit
import CnLaw.Semantics.Administrative.FoodSafety.Control
import CnLaw.Semantics.Administrative.FrontierHealthQuarantine.PortResponse
import CnLaw.Semantics.Administrative.Highway.HighwayFine
import CnLaw.Semantics.Administrative.InfectiousDisease.Construction
import CnLaw.Semantics.Administrative.Lawyer.Practice
import CnLaw.Semantics.Administrative.Meteorology.Services
import CnLaw.Semantics.Administrative.NationalIntelligence.NationalIntelligence
import CnLaw.Semantics.Administrative.NuclearSafety.NuclearSafetyPenalties
import CnLaw.Semantics.Administrative.PoliceRank.Progression
import CnLaw.Semantics.Administrative.Prison.Intake
import CnLaw.Semantics.Administrative.PrivateEducation.Operation
import CnLaw.Semantics.Administrative.PrivateEducation.SchoolClosure
import CnLaw.Semantics.Administrative.PublicCulture.FacilityAccess
import CnLaw.Semantics.Administrative.PublicServices.Identity
import CnLaw.Semantics.Administrative.ResettleCadres.Benefits
import CnLaw.Semantics.Administrative.RetiredCadres.ProvisionalRules
import CnLaw.Semantics.Administrative.RoadTraffic.Borrowing
import CnLaw.Semantics.Administrative.ServicememberStatus.ServicememberStatus
import CnLaw.Semantics.Administrative.SoldierRank.System
import CnLaw.Semantics.Administrative.StateSecrets.Control
import CnLaw.Semantics.Administrative.SurveyingMapping.Access
import CnLaw.Semantics.Administrative.TraditionalChineseMedicine.Practice
import CnLaw.Semantics.Administrative.UrbanRealEstate.DevelopmentTransfer
import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import CnLaw.Semantics.CivilCommercial.Bills.BillLimitationPeriods
import CnLaw.Semantics.CivilCommercial.Bills.RecourseSettlement
import CnLaw.Semantics.CivilCommercial.CollectiveEconomy.MemberAssembly
import CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership
import CnLaw.Semantics.CivilCommercial.Company.EmployeeRepresentativeDirector
import CnLaw.Semantics.CivilCommercial.Company.LegalLiabilityPenalties
import CnLaw.Semantics.CivilCommercial.Company.ReductionRepurchase
import CnLaw.Semantics.CivilCommercial.Contracts.AcceptanceLateChangeRules
import CnLaw.Semantics.CivilCommercial.Contracts.ConstructionAuditAppraisal
import CnLaw.Semantics.CivilCommercial.Contracts.CreditorRevocation
import CnLaw.Semantics.CivilCommercial.Contracts.FinanceLeaseRefusal
import CnLaw.Semantics.CivilCommercial.Contracts.FixedPriceAdjustment
import CnLaw.Semantics.CivilCommercial.Contracts.FreightDisclosure
import CnLaw.Semantics.CivilCommercial.Contracts.FreightEvidence
import CnLaw.Semantics.CivilCommercial.Contracts.FreightPacking
import CnLaw.Semantics.CivilCommercial.Contracts.GiftDefect
import CnLaw.Semantics.CivilCommercial.Contracts.LeaseImprovement
import CnLaw.Semantics.CivilCommercial.Contracts.LoanInterestStructure
import CnLaw.Semantics.CivilCommercial.Contracts.MandateAdvance
import CnLaw.Semantics.CivilCommercial.Contracts.MandateDirectBinding
import CnLaw.Semantics.CivilCommercial.Contracts.MultimodalFreight
import CnLaw.Semantics.CivilCommercial.Contracts.PassengerDisruption
import CnLaw.Semantics.CivilCommercial.Contracts.PriorityAssignee
import CnLaw.Semantics.CivilCommercial.Contracts.SaleFruits
import CnLaw.Semantics.CivilCommercial.Contracts.TrialSaleRules
import CnLaw.Semantics.CivilCommercial.Contracts.WarehouseDamageNotice
import CnLaw.Semantics.CivilCommercial.Contracts.WarehousePickup
import CnLaw.Semantics.CivilCommercial.Contracts.WorkRetention
import CnLaw.Semantics.CivilCommercial.Cooperative.MemberVoting
import CnLaw.Semantics.CivilCommercial.Cooperative.MembershipExit
import CnLaw.Semantics.CivilCommercial.Family.CustodySupportModification
import CnLaw.Semantics.CivilCommercial.Family.DivorceEconomicCompensation
import CnLaw.Semantics.CivilCommercial.Family.MarriageInterpCore
import CnLaw.Semantics.CivilCommercial.Family.ParentalHomePurchase
import CnLaw.Semantics.CivilCommercial.Family.VisitationRightEnforcement
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.CopyrightOwnership
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.IpPunitiveDamages
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentReward
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PressSubmissions
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.TradeSecretInterpretation
import CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillRecourse
import CnLaw.Semantics.CivilCommercial.NegotiableInstruments.ChequeCompletion
import CnLaw.Semantics.CivilCommercial.Property.MovableSecurityPriority
import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.HolderMeeting
import CnLaw.Semantics.CivilCommercial.Succession.BequestSupportAgreement
import CnLaw.Semantics.CivilCommercial.Succession.Transmission
import CnLaw.Semantics.CivilCommercial.Tort.EnvironmentalThreeImmunities
import CnLaw.Semantics.CivilCommercial.Tort.HighAltitudeThrowingLayers
import CnLaw.Semantics.CivilCommercial.Tort.MedicalDamageCompensation
import CnLaw.Semantics.CivilCommercial.Tort.MedicalThreeImmunities
import CnLaw.Semantics.CivilCommercial.Tort.MoralDamages
import CnLaw.Semantics.CivilCommercial.Tort.SchoolLiabilityDualTrack
import CnLaw.Semantics.CivilCommercial.Tort.TrafficPropertyCompulsory
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitutional.AntiSecession.MeasuresAndProtection
import CnLaw.Semantics.Constitutional.Assembly.Permits
import CnLaw.Semantics.Constitutional.CommonLanguage.UsageAndLiability
import CnLaw.Semantics.Constitutional.Deputies.Duties
import CnLaw.Semantics.Constitutional.EthnicRegionalAutonomy.Organs
import CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices
import CnLaw.Semantics.Constitutional.EthnicUnity.LiabilityAndRemedies
import CnLaw.Semantics.Constitutional.ForeignRelations.TreatiesCountermeasuresSanctions
import CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialAndRemedies
import CnLaw.Semantics.Constitutional.HongKongGarrison.Jurisdiction
import CnLaw.Semantics.Constitutional.HongKongNationalSecurity.JurisdictionAndProcedure
import CnLaw.Semantics.Constitutional.LegalPublicity.SupervisionAndLiability
import CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure
import CnLaw.Semantics.Constitutional.MeritMedal.Regulation
import CnLaw.Semantics.Constitutional.NationalFlag.Display
import CnLaw.Semantics.Constitutional.NationalSecurity.Duties
import CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability
import CnLaw.Semantics.Constitutional.ProcuratorOffice.SelectionAndRecusal
import CnLaw.Semantics.Constitutional.Procuratorate.Organization
import CnLaw.Semantics.Constitutional.PublicOffice.SanctionChoices
import CnLaw.Semantics.Constitutional.PublicOffice.SanctionRestoration
import CnLaw.Semantics.Constitutional.StandingSupervision.Motions
import CnLaw.Semantics.Criminal.AntiOrganizedCrime.Prevention
import CnLaw.Semantics.Criminal.AntiTelecomFraud.AntiTelecomFraud
import CnLaw.Semantics.Ecology.Biosecurity.Regime
import CnLaw.Semantics.Ecology.CoalLaw.MiningAndProtection
import CnLaw.Semantics.Ecology.CoalLaw.ProductionTrade
import CnLaw.Semantics.Ecology.Desertification.Project
import CnLaw.Semantics.Ecology.Desertification.Remedies
import CnLaw.Semantics.Ecology.EnergySaving.Management
import CnLaw.Semantics.Ecology.IslandProtection.PlanningAndWorks
import CnLaw.Semantics.Ecology.IslandProtection.UninhabitedIslands
import CnLaw.Semantics.Ecology.LandManagement.PenaltyTriggers
import CnLaw.Semantics.Ecology.MineralResources.Rights
import CnLaw.Semantics.Ecology.SeaUseRights.Recovery
import CnLaw.Semantics.Ecology.WasteRecovery.Duties
import CnLaw.Semantics.Ecology.Water.Facilities
import CnLaw.Semantics.Ecology.WildlifeProtection.Permits
import CnLaw.Semantics.Economic.AgriProductQuality.Penalties
import CnLaw.Semantics.Economic.AgriProductQuality.SafetyControls
import CnLaw.Semantics.Economic.AnimalHusbandry.BreedingLicense
import CnLaw.Semantics.Economic.AnimalHusbandry.ResourcesAndFarms
import CnLaw.Semantics.Economic.AssetAppraisal.Practice
import CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards
import CnLaw.Semantics.Economic.CivilAviation.CarrierLiability
import CnLaw.Semantics.Economic.CustomsDuty.Collection
import CnLaw.Semantics.Economic.Cybersecurity.Operations
import CnLaw.Semantics.Economic.Cybersecurity.SupplyChainReview
import CnLaw.Semantics.Economic.ECommerceDuties.Transactions
import CnLaw.Semantics.Economic.EnterpriseIncomeTax.AnnualAssessment
import CnLaw.Semantics.Economic.ExportControl.Licensing
import CnLaw.Semantics.Economic.ForeignInvestment.Regime
import CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Records
import CnLaw.Semantics.Economic.HighwayProtection.Permits
import CnLaw.Semantics.Economic.MarketRegulation.AntimonopolyFines
import CnLaw.Semantics.Economic.MarketRegulation.AuctionCommission
import CnLaw.Semantics.Economic.MarketRegulation.ExportControlFineJump
import CnLaw.Semantics.Economic.MarketRegulation.TenderAmounts
import CnLaw.Semantics.Economic.Ports.PlanningOperation
import CnLaw.Semantics.Economic.PostalServices.Access
import CnLaw.Semantics.Economic.Price.PricingAuthority
import CnLaw.Semantics.Economic.PrivateEconomy.Payments
import CnLaw.Semantics.Economic.ProductQuality.Remedies
import CnLaw.Semantics.Economic.RuralRevitalization.LandUse
import CnLaw.Semantics.Economic.RuralRevitalization.Reporting
import CnLaw.Semantics.Economic.SeedLaw.Varieties
import CnLaw.Semantics.Economic.SmePayments.SmeInterest
import CnLaw.Semantics.Economic.Taxation.AnnualSettlementThreshold
import CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge
import CnLaw.Semantics.Economic.Taxation.IndividualIncomeTaxExempt
import CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming
import CnLaw.Semantics.Economic.Taxation.RdSuperDeduction
import CnLaw.Semantics.Economic.Taxation.UrbanLandUseTaxBrackets
import CnLaw.Semantics.Economic.Taxation.VatCrossBorderWithholding
import CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling
import CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxBase
import CnLaw.Semantics.Economic.Tourism.ContractPerformance
import CnLaw.Semantics.Economic.Waterways.Protection
import CnLaw.Semantics.Procedural.AdministrativeLitigation.FilingReview
import CnLaw.Semantics.Procedural.AdministrativeLitigation.ReconsiderationDefendants
import CnLaw.Semantics.Procedural.Arbitration.ForeignReview
import CnLaw.Semantics.Procedural.CivilProcedure.AppealAndCapacity
import CnLaw.Semantics.Procedural.CivilProcedure.CourtFees
import CnLaw.Semantics.Procedural.CivilProcedure.EvidenceExchangeDeadline
import CnLaw.Semantics.Procedural.CivilProcedure.MediationConfirmationProcedure
import CnLaw.Semantics.Procedural.CivilProcedure.RetrialApplicationWindow
import CnLaw.Semantics.Procedural.CriminalProcedure.ReviewReview
import CnLaw.Semantics.Procedural.Extradition.ExtraditionReview
import CnLaw.Semantics.Procedural.Extradition.HandoverAndAuthorization
import CnLaw.Semantics.Procedural.InternationalCriminalAssistance.IncomingRequests
import CnLaw.Semantics.Procedural.LaborArbitration.FormationRecusal
import CnLaw.Semantics.Procedural.LaborArbitration.MediationAccess
import CnLaw.Semantics.Procedural.StatutoryPeriods.Proceedings
import CnLaw.Semantics.Social.AccessibilityConstruction.FacilitiesAndInformation
import CnLaw.Semantics.Social.DisabilitySafeguards.Participation
import CnLaw.Semantics.Social.HomeLeave.Entitlement
import CnLaw.Semantics.Social.LaborContract.AnnualLeaveExclusion
import CnLaw.Semantics.Social.LaborContract.Basic
import CnLaw.Semantics.Social.LegalAid.AidReview
import CnLaw.Semantics.Social.LegalAid.Eligibility
import CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave
import CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice
import CnLaw.Semantics.Social.MineSafety.Production
import CnLaw.Semantics.Social.ReturnedOverseasChinese.Safeguards
import CnLaw.Semantics.Social.Science.BenefitRecovery
import CnLaw.Semantics.Social.SciencePopularization.Duties
import CnLaw.Semantics.Social.SpecialEquipment.UseSafety
import CnLaw.Semantics.Social.VeteransProtection.Support
import CnLaw.Semantics.Social.WorkerRetirement.Separation
import CnLaw.Semantics.Social.WorkplaceSafety.HazardResponse

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.LeaseImprovement

example (i a : ChangeFacts) :
    assessLease i a = (assessChange i, assessChange a) := rfl

example :
    let i : ChangeFacts := ⟨some false, none, none, none⟩
    let a : ChangeFacts := ⟨some true, some true, none, none⟩
    assessLease i a = (.noChange, .permitted) ∧
    assessLease i { a with consented := none } = (.noChange, .consentPending) ∧
    assessLease i { a with consented := some false } = (.noChange, .restorationGround none) := by
  decide

end CnLaw.Semantics.LeaseImprovement

namespace CnLaw.Semantics.WorkRetention

-- 分项截零，超付不跨项抵销。
example (p : DuePrices) :
    let amount := (p.remuneration.dueFen - p.remuneration.creditedFen) +
      (p.materials.dueFen - p.materials.creditedFen) + (p.other.dueFen - p.other.creditedFen)
    assess (some true) (some false) (some p) =
      if amount = 0 then .noUnpaidPrice else .statutoryGround amount := rfl

example : assess (some true) (some false) (some ⟨⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩) =
    .statutoryGround 1 := by decide

end CnLaw.Semantics.WorkRetention

namespace CnLaw.Semantics.WarehouseDamageNotice

-- 时间差本身不能代替外部的及时性认定。
example (c : Case) :
    (assess c).timing =
      if noticeDuty c.stored c.discovery = .required ∧
          receiptStatus c.notification = .qualified then
        match c.discovery, c.notification with
        | .discovered _ d, .delivered _ n finding => reviewTimes d n finding
        | _, _ => .notAssessed
      else .notAssessed := rfl

example : (assess ⟨.yes, .discovered .otherDamage (.known 10),
    .delivered (.direct .depositor) (.known 12) .late⟩).timing = .late := by decide

end CnLaw.Semantics.WarehouseDamageNotice

namespace CnLaw.Semantics.PriorityAssignee

-- 受让人的请求与法院的裁判分属不同主体，未确认适用时不列动作。
example (i : Input) :
    (reviewModel.expected i).applicableActions =
      if (temporalModel.expected i).and (claimApplicability i) = .established then
        [.request, .decide]
      else [] := rfl

example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .established,
        .established, .undetermined,
        .negated, .established,
        [("其他依法相关因素", .undetermined)]⟩
    (reviewModel.expected i).applicableActions = [.request, .decide] ∧
    (reviewModel.expected { i with acceptanceDate := some ⟨2026, 6, 29⟩ }).applicableActions = [] ∧
    (reviewModel.expected { i with acceptanceDate := none }).applicableActions = [] := by
  decide

end CnLaw.Semantics.PriorityAssignee

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

open CreditorNotice

example (x : Evidence) :
    timesBinding.expected x = (x.notice.bind (individualNotice .reduction),
      x.publicationEvent.map (publication .reduction)) := rfl

example (x : Evidence) :
    timesBinding.expected { x with notice := none, publicationEvent := none } = (none, none) ∧
    timesBinding.expected { x with
      notice := none
      publicationEvent := some ⟨31, some 0, some false⟩ } = (none, some .late) ∧
    timesBinding.expected { x with
      notice := some ⟨11, some 0, some false⟩
      publicationEvent := none } = (some .late, none) := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase

namespace CnLaw.Semantics.SuccessionTransmission

example (o : OpeningDeath) (d : DivisionEvidence) (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a =
      match both (window o d) (waiverGate w), a with
      | .notMet, _ => .notTriggered
      | .missing, _ => .needsEvidence
      | .orderUnclear, _ => .orderUnclear
      | .met, .noneApplicable => .estateToHeirs
      | .met, .otherArrangement => .testamentaryException
      | .met, .missing => .needsEvidence := by
  unfold heirTransmission
  cases both (window o d) (waiverGate w) <;> cases a <;> rfl

example :
    heirTransmission (.comparison .undetermined) .undividedAtDeath .notWaived
      .otherArrangement = .orderUnclear ∧
    heirTransmission (.comparison .before) (.recorded .before) .notWaived
      .otherArrangement = .testamentaryException := by decide

end CnLaw.Semantics.SuccessionTransmission

namespace CnLaw.Semantics.HighwayFine

example : ceilingFen 0 = 2_000_000 := rfl

example (g : Nat) (h : 0 < g) : ceilingFen g = 3 * g := by
  simp [ceilingFen, Nat.ne_of_gt h]

example : ceilingFen 666_668 = 2_000_004 := by decide

end CnLaw.Semantics.HighwayFine

namespace CnLaw.Semantics.FreightDisclosure

-- 从六项原始输入重建清单，避免准确性与因果核验同时漏项。
example (d : Disclosure) (n : Int) (f : Formalities) :
    let fields := [d.consignee, d.cargoName, d.nature, d.weight, d.quantity, d.deliveryPlace]
      ++ d.otherNecessary
    assess d n f = ⟨fields.all Item.accurate, lossValid n,
      decide (0 < n) && fields.any Item.qualifies, documentOutcome f⟩ := rfl

example :
    let a : Item := ⟨.accurate, false⟩
    let d : Disclosure := ⟨a, a, a, a, ⟨.falseStatement, true⟩, a, []⟩
    assess d 100 ⟨false, false, false, false, false⟩ = ⟨false, true, true, .notRequired⟩ := by
  decide

end CnLaw.Semantics.FreightDisclosure

namespace CnLaw.Semantics.FinanceLeaseRefusal

example (c : RefusalInput) (n : NoticeInput) :
    (assess c n).1 =
      ⟨requireFact c.sellerDeliveryBreach c.seriousNonconformity,
       afterDemand c.asOf c.lesseeDemand c.delivery,
       afterDemand c.asOf c.lessorDemand c.delivery,
       requireFact c.sellerDeliveryBreach (delayGround c), refusalRight c⟩ := rfl

example :
    let sent : Demand := ⟨.known (some 10), .known 20⟩
    let absent : Demand := ⟨.known none, .missing⟩
    let c : RefusalInput := ⟨21, .established, .refuted, .established, sent, absent, .known none⟩
    let l := assessRefusal c
    let r := assessRefusal { c with lesseeDemand := absent, lessorDemand := sent }
    (l.lesseeWindow, l.lessorWindow, l.right) = (.established, .refuted, .established) ∧
    (r.lesseeWindow, r.lessorWindow, r.right) = (.refuted, .established, .established) := by
  decide

end CnLaw.Semantics.FinanceLeaseRefusal

namespace CnLaw.Semantics.GiftDefect

example (g : Option Gift) (r : Record) (overlap : Option Nat) :
    let s := seller r.defective g
    let d := damages r
    assess g r overlap = ⟨s, d, do
      let a ← s
      let b ← d
      match overlap with
      | some n => if n ≤ a ∧ n ≤ b then some (a + b - n) else none
      | none => if a = 0 ∨ b = 0 then some (a + b) else none⟩ := rfl

example :
    let f := assess (some (.burdened (some 3) (some 3)))
      ⟨some true, some true, none, some true, some 5⟩
    f (some 1) = ⟨some 3, some 5, some 7⟩ ∧
    (f (some 4)).total = none ∧ (f none).total = none := by decide

end CnLaw.Semantics.GiftDefect

namespace CnLaw.Semantics.MandateAdvance

example (l : Option Ledger) (n : Option Bool) (r t : Bool) :
    assess l n r t = ⟨true, reimbursement l n r t⟩ := rfl

example (l : Ledger) (r t : Bool) (h : l.prepaidApplied + l.agentOutlay ≤ l.expense)
    (hp : 0 < l.agentOutlay) :
    (assess (some l) (some true) r t).settlement =
      .repayWithInterest l.agentOutlay (if r && t then .basisEstablished else .basisPending) := by
  simp [assess, reimbursement, interestBasis, Nat.not_lt_of_le h, Nat.ne_of_gt hp]

example : (assess (some ⟨1, 0, 1⟩) (some true) true true).settlement =
    .repayWithInterest 1 .basisEstablished := by decide

end CnLaw.Semantics.MandateAdvance

namespace CnLaw.Semantics.WarehousePickup

example (e p : Option Bool) (n : Option Notice) (t : Option Timing) (b : Nat) (x : Option Nat) :
    assess e p n t b x =
      (if p = some true then some (fee t b x) else none, nextStep e p n) := rfl

example : assess (some true) (some false) (some .timeElapsed) none 1 none =
    (none, .mayDeposit) := by decide

end CnLaw.Semantics.WarehousePickup

namespace CnLaw.Semantics.MandateDirectBinding

example (c : Case) : (review c).outcome = evaluate c := rfl

example (later : Bool) :
    (review (readyCase .refuted later)).outcome = .principalAndThirdParty ∧
    (review (readyCase .established later)).outcome = .agentAndThirdPartyOnly := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.MandateDirectBinding

namespace CnLaw.Semantics.MultimodalFreight

example (f : Facts) :
    (evaluate f).document = document f.receipt f.requestedKind f.issuance := rfl

example (f : Facts) :
    (evaluate { f with
      receipt := .yes
      requestedKind := some .nonNegotiable
      issuance := .issued .negotiable }).document =
      .issuedMismatch .nonNegotiable .negotiable := rfl

end CnLaw.Semantics.MultimodalFreight

namespace CnLaw.Semantics.FreightPacking

example (d : Declaration) (f o c r done submitted : Fact)
    (a s : Determination) (g : Fact) (p : PackingFacts) :
    assess d f o c r done submitted a s g p =
      (declaration825 d, compensation825 f o c, documents826 r done submitted,
       packing827 a s g p) := rfl

example (d : Declaration) (a s : Determination) (g : Fact) (p : PackingFacts) :
    let result := fun sent => (assess d g g g .yes .yes sent a s g p).2.2.1
    result .no = .violated ∧ result .pending = .pending := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.FreightPacking

namespace CnLaw.Semantics.FreightEvidence

example (sp a s m l : Finding Nat) :
    assessAmount sp a s m l = ⟨amountBasis sp a s m, l⟩ := rfl

example (n market cap : Nat) :
    let a := assessAmount .unavailable .unavailable (.known n) (.known market) (.known cap)
    a.basis = .selected .supplementary n ∧ boundedAmount a = .known (min n cap) := by
  exact ⟨rfl, rfl⟩

example : boundedAmount (assessAmount .unavailable .unavailable (.known 90)
    (.known 100) (.known 95)) = .known 90 := by decide

end CnLaw.Semantics.FreightEvidence

namespace CnLaw.Semantics.PassengerDisruption

example (d : Option Bool) (r : Request) (l a : Option Bool) :
    (delay d r l a).assistance = service d r ∧
    (delay d r l a).liability =
      if d = some false ∨ l = some false ∨ a = some false then .noTrigger
      else if d = some true ∧ l = some true ∧ a = some true then .required
      else .review := by
  exact ⟨rfl, rfl⟩

example (r : Request) : (delay (some true) r (some true) none).liability = .review := rfl

end CnLaw.Semantics.PassengerDisruption

namespace CnLaw.Semantics.SaleFruits

-- 分别累计五个分量，守恒本身排除不了买卖双方互换。
example (d : Option Nat) (xs : List Batch) (h : (xs.map Batch.id).Nodup) :
    assess (some true) d xs = .assessed
      (xs.foldr (fun b t =>
        let a := batchTotals d b
        ⟨a.seller + t.seller, a.buyer + t.buyer, a.pendingQuantity + t.pendingQuantity,
          a.unknownQuantityBatches + t.unknownQuantityBatches, a.pendingBatches + t.pendingBatches⟩)
        ⟨0, 0, 0, 0, 0⟩) := by
  simp only [assess, ite_eq_left h]
  apply congrArg CaseResult.assessed
  clear h
  induction xs with
  | nil => rfl
  | cons b bs ih => exact congrArg (addTotals (batchTotals d b)) ih

example : assess (some true) (some 10)
    [knownBatch 1 1 8 .noneConfirmed, knownBatch 2 2 9 .noneConfirmed,
     knownBatch 3 4 11 .noneConfirmed] = .assessed ⟨3, 4, 0, 0, 0⟩ := by decide

end CnLaw.Semantics.SaleFruits

namespace CnLaw.Semantics.AuctionCommission

example (k : Category) (p : Nat) (s b : Account) :
    sold k p s b =
      (checkSide p (basis k s.terms b.terms).seller s,
       checkSide p (basis k s.terms b.terms).buyer b) := rfl

example : (sold .ordinary 100 ⟨.absent, some 4, none⟩ ⟨.agreed, some 9, some 7⟩).2 =
    .determined 7 2 := by decide

end CnLaw.Semantics.AuctionCommission

namespace CnLaw.Semantics.BillRecourse

example (r : Option Bool) (t : Trigger) (c : Calendar) (n : NoticeEvidence)
    (face : Nat) (loss : Option Nat) :
    assess (some true) r t c n face loss =
      ⟨assessTiming t c n, r, compensation face (assessTiming t c n) loss⟩ := rfl

example : assess (some true) none (.holder .immediatePredecessor (some 10)) .unextended
    (.written 14 none (.posted .agreed) (some true) (some true)) 100 (some 120) =
      ⟨.late, none, .amount 100⟩ := by decide

end CnLaw.Semantics.BillRecourse

namespace CnLaw.SmeInterest

example (b : Branch) (p d : Option Nat) (a : Agreement) (day : Option Nat)
    (f : Nat → Option Rate) :
    assessWithFixings b p d a day f = assess b p d a (day.bind f) := rfl

example :
    let check := assessWithFixings .ordinary (some 1) (some 1) (.stipulated (bp 300)) (some 1)
    check (fun _ => some (bp 300)) = .meetsFloor ∧ check (fun _ => none) = .pending := by
  decide

end CnLaw.SmeInterest

namespace CnLaw.Semantics.CourtFees

example (c : Option Nat) (x : Nat) :
    securityFee c (.known x) = .exact (yuan (min (preservationRaw x) 500_000_000)) := by
  simp only [securityFee, preservation]

example : securityFee none (.known 90_000_000) = .exact 5000 := by decide +kernel

end CnLaw.Semantics.CourtFees

namespace CnLaw.Semantics.FixedPriceAdjustment

example (f : CaseFacts) :
    let a := exceptionEvidence f .agreement
    let h := exceptionEvidence f .hardship
    let j := (hardshipModel.expected f.hardship).2
    reviewWithinScope f = {
      trigger := baseTrigger f
      agreement := a
      hardship := h
      hardshipJudicialRoute := j
      refusal := evidenceAnd (baseTrigger f) (evidenceNot (evidenceOr a h))
      strictRefusal := evidenceAnd (baseTrigger f) (evidenceNot (evidenceOr a j))
    } := rfl

example :
    let f := { baselineCase with
      hardship := { confirmedHardship with reasonableNegotiationFailed := some false } }
    (reviewWithinScope f).hardship = some true ∧
    (reviewWithinScope f).hardshipJudicialRoute = some false := by decide

end CnLaw.Semantics.FixedPriceAdjustment

namespace CnLaw.Semantics.ConstructionAuditAppraisal

example (f : CaseFacts) :
    (assessWithinScope f).deadline =
      (if basisAgreed f = some true then some (deadlineModel.expected f) else none) ∧
    (assessWithinScope f).lateness =
      (if basisAgreed f = some true then some (lateOutcome f) else none) := by
  exact ⟨rfl, rfl⟩

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 8, 2⟩
      basis := .audit
      agreedBases := some [.audit]
      contractorApplication := some true
      reportIssued := some false
      observedOn := some ⟨2026, 8, 2⟩
      nonContractorCause := some true
      manifestMismatchProved := some false
      deadlineAgreed := some true
      agreedDue := some ⟨2026, 8, 1⟩
    }
    (assessWithinScope f).lateness = some (.determined true) := by decide

end CnLaw.Semantics.ConstructionAuditAppraisal

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

example (x : Evidence) :
    votesBinding.expected x =
      x.requiredClasses.bind (fun ids => capitalReductionVotes x.general ids x.ballot) ∧
    documentedBinding.expected x = documented x := by
  exact ⟨rfl, rfl⟩

example :
    let x : Evidence :=
      ⟨some true, some true, some true, some true, some true, some true,
       some ⟨120, 90, 60⟩, some [7, 8], fun i => some ⟨3, 3, if i = 7 then 2 else 1⟩,
       some ⟨10, some 0, some false⟩, some ⟨30, some 0, some false⟩⟩
    votesBinding.expected x = some false ∧ documentedBinding.expected x = false ∧
    votesBinding.expected { x with requiredClasses := some [8, 7] } = some false ∧
    votesBinding.expected { x with ballot := fun i => if i = 7 then some ⟨3, 3, 2⟩ else none } = none ∧
    votesBinding.expected { x with ballot := fun _ => some ⟨3, 3, 2⟩ } = some true := by
  decide

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase

namespace CnLaw.Semantics.TenderAmounts

example (r : SecurityRequirement) (b : Option Nat) :
    checkBidSecurity r b = checkSecurity .bid r b ∧
    checkPerformanceSecurity r b = checkSecurity .performance r b := by
  exact ⟨rfl, rfl⟩

example : checkPerformanceSecurity (.required 1) none = .baseUnverified := rfl

end CnLaw.Semantics.TenderAmounts

namespace CnLaw.Semantics.ExtraditionReview

example (d : Nat) :
    reportEnd d true = d + 6 ∧ reportEnd d false = d + 7 ∧
    opinionEnd d true = d + 9 ∧ opinionEnd d false = d + 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : opinionEnd 0 false = 10 := rfl

end CnLaw.Semantics.ExtraditionReview

-- 罚款计算以分为单位。加处罚款与反垄断上限保留百分之一分。
namespace CnLaw.Semantics.AdministrativePenaltyLateSurcharge

example (f : LateSurchargeFacts) :
    lateSurcharge100 true f =
      some (min (3 * f.daysOverdue * f.fineFen) (100 * f.fineFen)) := rfl

end CnLaw.Semantics.AdministrativePenaltyLateSurcharge

namespace CnLaw.Semantics.ExportControlFineJump

example (x : Nat) :
    fineRangeFen true x =
      some (if x < 50_000_000 then (50_000_000, 500_000_000) else (5 * x, 10 * x)) := by
  by_cases h : x < 50_000_000 <;> simp [fineRangeFen, minFineFen, maxFineFen, h]

end CnLaw.Semantics.ExportControlFineJump

namespace CnLaw.Semantics.NuclearSafetyPenalties

-- 第82、83条单位罚款下限不同，上限均为一百万元。
example : fineRangeFen 82 = some (20_000_000, 100_000_000) ∧
    fineRangeFen 83 = some (50_000_000, 100_000_000) := by decide

end CnLaw.Semantics.NuclearSafetyPenalties

namespace CnLaw.Semantics.AntimonopolyFines

-- 第58条。无排除、限制竞争效果时适用固定上限，有或可能有该效果时须核定销售额。
example (sales : Sales) (fine : Nat) :
    cappedConcentration false sales fine = some (min (100 * fine) 50_000_000_000) := by
  cases sales <;> rfl

example (sales fine : Nat) :
    cappedConcentration true (.amountFen (sales + 1)) fine =
      some (min (100 * fine) (10 * (sales + 1))) := rfl

end CnLaw.Semantics.AntimonopolyFines

namespace CnLaw.Semantics.AntiTelecomFraud
open CnLaw.Organization

example (art : EntityPenaltyArticle) :
    (entityPenaltySpec art .minor).entityFineFen = ⟨5_000_000, 50_000_000⟩ ∧
    (entityPenaltySpec art .serious).entityFineFen = ⟨50_000_000, 500_000_000⟩ := by
  cases art <;> decide

-- 第36条第二款。期限缺证不能单独否定授权，但其他已否定要件仍然有效。
example (lvl : Option PublicSecurityLevel) (conv done : FactStatus) :
    art36p2ExitBanAuthorized lvl conv done none =
      if lvl = some .belowPrefecture ∨ conv = .negated ∨ done = .negated then
        .negated else .undetermined := by
  cases lvl with
  | none => cases conv <;> cases done <;> decide
  | some l => cases l <;> cases conv <;> cases done <;> decide

end CnLaw.Semantics.AntiTelecomFraud

namespace CnLaw.Semantics.IpPunitiveDamages

-- 第13条。检查判赔入口实际返回的考量标志，覆盖两种进入实体审查的程序路径。
example (c : IpPunitiveCase) (b : DeterminedBase) (a : PunitiveAward) (f : FineConsideration)
    (h : evaluateIpPunitiveCase c = .awarded b a f) :
    f = evaluateArt13Fine c.sameActFined c.fineImposed c.fineExecutedInFull := by
  unfold evaluateIpPunitiveCase at h
  repeat' first | contradiction | split at h
  all_goals exact (IpPunitiveVerdict.awarded.inj h).2.2.symm

end CnLaw.Semantics.IpPunitiveDamages

namespace RuleGauge.Contest

-- 财政部令第94号第21条。两项均从收件日之后数，审查完成日不重置通知期限。
example (cal : Calendar) (received reviewed : Nat) (notified : Option Nat) (sp : List Interval) :
    let n := notices cal received reviewed notified sp
    let workdays := available cal received [] false
    n.inspectBy = workdays[4]? ∧ n.forwardBy = workdays[7]? := by
  exact ⟨rfl, rfl⟩

end RuleGauge.Contest

namespace CnLaw.Semantics.PatentReward

-- 专利法第15条。实施本身不能替代单位获授权和职务属性。
example (granted service exploited : Bool) :
    dutyModel.expected granted service exploited =
      (granted && service, granted && service && exploited) := by
  cases granted <;> cases service <;> cases exploited <;> decide

end CnLaw.Semantics.PatentReward

namespace CnLaw.Semantics.AnnualLeaveExclusion
open CnLaw.Semantics.AnnualLeave

-- 累计工龄三档的病假门槛按核定整月计算。
example (b : AnnualLeaveBand) (holiday : Nat) (paid : Bool) (total : Leave) :
    let months := match b with | .five => 2 | .ten => 3 | .fifteen => 4
    currentGround b holiday paid total = decide
      (b.days < holiday ∨ (20 ≤ total.personalDays ∧ paid = true) ∨ months ≤ total.sickMonths) := by
  cases b <;> rfl

end CnLaw.Semantics.AnnualLeaveExclusion

namespace CnLaw.Semantics.PressSubmissions
open CnLaw.Organization

-- 著作权法第35条。转载许可与实际使用后的付酬分别保留三态。
example (published bar used : FactStatus) :
    reuse published bar used =
      (published.and bar.not, (published.and bar.not).and used) := rfl

end CnLaw.Semantics.PressSubmissions

namespace CnLaw.Semantics.ChequeCompletion

-- 支付结算办法第119条。金额或收款人任一空白即禁止，两栏均确定才可排除本条限制。
example (f : Face) :
    transferAndPresentBar f =
      if f.amount = .negated ∨ f.payee = .negated then .established
      else if f.amount = .established ∧ f.payee = .established then .negated
      else .undetermined := by
  unfold transferAndPresentBar
  cases f.amount <;> cases f.payee <;> decide

end CnLaw.Semantics.ChequeCompletion

namespace CnLaw.Semantics.AnnualSettlementThreshold

-- 应补缴时，预缴与本次补缴合计恰为全年税额。
example (f : ReturnFacts) (gap : Nat) (h : assess f = .mustPay gap) :
    cashAfterSettlement f = some ((f.incomeFen : Int) - f.annualTaxFen) := by
  have total := ((pay_iff f gap).mp h).2.2.2
  simp [cashAfterSettlement, h]
  omega

end CnLaw.Semantics.AnnualSettlementThreshold

namespace CnLaw.Semantics.Bankruptcy

-- 两种清偿顺序分别核对。逐笔清偿应累计所有已付款，静态顺位还要受各类债额限制。
example (assets : Nat) (es : List ExpenseEvent) :
    (payAsYouGo assets es).feesFen + (payAsYouGo assets es).commonBenefitFen =
      min assets (es.map ExpenseEvent.amountFen).sum := by
  induction es generalizing assets with
  | nil => simp [payAsYouGo]
  | cons e es ih =>
    have rest := ih (assets - min assets e.amountFen)
    cases h : e.kind <;> simp only [payAsYouGo, h, List.map_cons, List.sum_cons] <;> omega

example (assets : Nat) (es : List ExpenseEvent) :
    let paid := expensesByPriority assets es
    paid.feesFen = min assets (expenseTotalFen .fee es) ∧
    paid.commonBenefitFen = min (assets - paid.feesFen) (expenseTotalFen .commonBenefit es) :=
  ⟨rfl, rfl⟩

-- 按模型传入的天数核对窗口两端，避免自然数减法把受理后的行为算入窗口。
example (w act accepted : Nat) :
    withinAvoidanceWindow w act accepted = true ↔ act ≤ accepted ∧ accepted ≤ act + w := by
  simp only [withinAvoidanceWindow, Bool.and_eq_true, decide_eq_true_eq]
  omega

-- 职工债权未获全额清偿时，第二人缺席和到场反对会改变表决人数分母。
example (c : PlanCreditor) : c.toVoter.attends = c.ballot.isSome := rfl

example :
    let rows := fun b => [PlanCreditor.mk 1 (some true) [⟨.employee, 20000, 0⟩],
                           PlanCreditor.mk 2 b [⟨.employee, 10000, 0⟩]]
    art87EmployeeTaxCondition (rows none) [] = some true ∧
    art87EmployeeTaxCondition (rows (some false)) [] = some false := by decide

end CnLaw.Semantics.Bankruptcy

namespace CnLaw.InterpretiveAuthority

-- 给定授权结论，仅核对效力映射，不预设具体材料已获授权。
example (a : InterpretiveAuthorization) (h : a.matter = .otherLawApplication) :
    effectOf a .authorized = .domainBinding ∧
    effectOf a .authorizedPendingFiling = .domainBinding := by
  simp [effectOf, h]

end CnLaw.InterpretiveAuthority

namespace CnLaw.Semantics.EntryExit
open CnLaw CnLaw.Organization

-- 整段有效期都要传递遣送事实，不能只覆盖首尾年限的几个端点。
example (r : FactStatus) (d e : Nat) (hd : 1 ≤ d ∧ d ≤ 5) :
    (art62p3Model.expected r d e).active = if e < d then r else .negated := by
  by_cases h : e < d <;> cases r <;> simp [art62p3Model, entryBan, hd, h,
    FactStatus.and, FactStatus.ofBool]

end CnLaw.Semantics.EntryExit

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomy

-- 即使出席不足，也要先排除超出全体理事人数的记录。
example (size present yes : Nat) (h : size < present ∨ size < yes) :
    councilMeetingModel.expected size present yes = .undetermined := by
  have bad : ¬ (present ≤ size ∧ yes ≤ size) := by omega
  simp [councilMeetingModel, councilMeetingPasses, bad]

example : councilMeetingModel.expected 5 3 6 = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.CollectiveEconomy

namespace CnLaw.Semantics.RdSuperDeduction

-- 符合条件的两种处理方式都返回增量，不含原始基数。
example (t : RdAccountingTreatment) (amt : Nat) :
    evalExtraSuperDeductionFen ⟨true, true, none⟩ t (some amt) = some amt := by
  cases t <;> rfl

end CnLaw.Semantics.RdSuperDeduction

namespace CnLaw.Semantics.Cooperative.MemberVoting

example (c : Count) (special : Bool) (k : Option Nat)
    (allPresent : c.present = c.members) (mismatch : c.presentExtra ≠ c.extra) :
    meetsThresholds.expected c special k = none := by
  have invalid : consistent c = false := by
    simp [consistent, allPresent, mismatch]
  simp [meetsThresholds, invalid]

end CnLaw.Semantics.Cooperative.MemberVoting

namespace CnLaw.Semantics.BillSettlement

-- 到期拒付且具备拒绝证明或退票理由书，核对向前手背书人追索的证据关口。
example : screen .refusedPaymentAtMaturity .priorEndorser .refusalCertificateOrReturnSlip =
    .notBarred := by decide

end CnLaw.Semantics.BillSettlement

namespace CnLaw.Semantics.VisitationRightEnforcement

example (requested : Bool) (ended : Option Bool) :
    nextStateAfterRestoration ⟨.suspended, requested, ended⟩ =
      if requested = true ∧ ended = some true then .active else .suspended := by
  cases requested <;> cases ended with
  | none => rfl
  | some b => cases b <;> rfl

end CnLaw.Semantics.VisitationRightEnforcement

namespace CnLaw.Semantics.TrafficPropertyCompulsory

-- 只发生重置费用时，同时锁定第二项和总额。
example (commercial : Bool) (replacement : Nat) :
    evalArt12PropertyLoss ⟨some commercial, 0, 0, 0, replacement, 0, 0⟩ =
      some ⟨0, replacement, 0, 0, replacement⟩ := by
  cases commercial <;> simp [evalArt12PropertyLoss]

end CnLaw.Semantics.TrafficPropertyCompulsory

namespace CnLaw.Semantics.LoanInterestStructure

example (party : LoanPartyType) (rate : Nat) :
    resolveInterest party (.clearAgreed rate) = .governedByRate rate := rfl

end CnLaw.Semantics.LoanInterestStructure

namespace CnLaw.Semantics.AcceptanceLateChangeRules

example (m : ContentModificationInput) (h : m.otherSubstantialChange = true) :
    evalContentModification m = (.newOffer, .noContractFormed) := by
  simp [evalContentModification, h]

end CnLaw.Semantics.AcceptanceLateChangeRules

namespace CnLaw.Semantics.MoralDamages

example (c : MoralDamagesCase) (assessed cap : Nat)
    (h : recoverableClaimCeilingFen c = some cap) :
    awardedMoralDamagesFen c assessed = some (min assessed cap) := by
  simp [awardedMoralDamagesFen, h]

end CnLaw.Semantics.MoralDamages

namespace CnLaw.Semantics.EmployeeRepresentativeDirector

-- 人数齐备但相互矛盾，区别于尚缺资料。
example (form : CompanyForm) (employees board reps : Nat) (sup : SupervisoryStructure)
    (h : board < reps) :
    evalBoardCompliance ⟨form, some employees, some board, sup, reps⟩ =
      some .invalidEmployeeDirectorExceedsBoard := by
  by_cases large : 300 ≤ employees <;> cases hs : isExemptBySupervisoryBoard sup <;>
    simp [evalBoardCompliance, evalEmployeeDirectorRequirement, h, large, hs]

end CnLaw.Semantics.EmployeeRepresentativeDirector

namespace CnLaw.Semantics.PublicServices.OrdinaryPassport

-- 加急另核，普通签发的起日和末日均可取。
example (e : Extension) (receipt issued : Nat) :
    issuanceCheck e receipt issued false false = true ↔
      receipt ≤ issued ∧ issued ≤ receipt + (if mayExtend e then 30 else 15) := by
  simp [issuanceCheck, inWindow]

end CnLaw.Semantics.PublicServices.OrdinaryPassport

namespace CnLaw.Semantics.BillLimitationPeriods

-- 核对起算事由本身，不以已输入起算日的计算代替。
example :
    startBasisOf .drawerOrAcceptorMaturity = .maturityDate ∧
    startBasisOf .sightDraftOrNoteIssue = .issueDate ∧
    startBasisOf .checkDrawerIssue = .issueDate ∧
    startBasisOf .recourseAgainstPrior = .dishonorDate ∧
    startBasisOf .reRecourseAgainstPrior = .settlementOrSuitDate := by decide

end CnLaw.Semantics.BillLimitationPeriods

namespace CnLaw.Semantics.UrbanLandUseTaxBrackets

-- 即使允许降低下限，按本档上限计税的入口仍须可用。
example (b : CityBracket) (area : Nat) (approved : Bool) :
    evalAnnualLandUseTaxFen b (some area) (maxAnnualRateFen b) approved =
      some (area * maxAnnualRateFen b) := by
  cases b <;> cases approved <;> rfl

end CnLaw.Semantics.UrbanLandUseTaxBrackets

namespace CnLaw.Semantics.LaborContract

-- 六个月整按一年计，且不得用全区间单调性替代该端点的金额。
example (years : Nat) : countedHalfMonths ⟨years, 6⟩ = (years + 1) * 2 := by
  have rem : (years * 12 + 6) % 12 = 6 := by omega
  have full : (years * 12 + 6) / 12 = years := by omega
  simp [countedHalfMonths, rem, full]

example (w avg : Nat) (h : w ≤ 3 * avg) :
    severanceFen ⟨0, 6⟩ w avg = w := by
  have months : countedHalfMonths ⟨0, 6⟩ = 2 := by decide
  simp [severanceFen, h, months]

end CnLaw.Semantics.LaborContract

namespace CnLaw.Semantics.RoadTrafficBorrowing

-- 在普通路段固定其他要件，分别核对车道不存在、资料不明和行进阶段不明。
example (progress : Progress) (adjacent borrowed encounter : Fact) :
    let laneUse := fun lane =>
      assess ⟨.ordinarySegment, lane, progress, adjacent, borrowed, encounter⟩ .useNonMotorLane
    laneUse .absent = .triggerAbsent ∧ laneUse .unknown = .unknownFacts := by
  exact ⟨rfl, rfl⟩

example (encounter : Fact) :
    assess ⟨.ordinarySegment, .unknown, .withinAffectedPart, .yes, .no, encounter⟩
      .borrowAdjacentMotorLane = .unknownFacts ∧
    assess ⟨.ordinarySegment, .blockedByOccupation, .unknown, .yes, .no, encounter⟩
      .borrowAdjacentMotorLane = .unknownFacts ∧
    assess ⟨.ordinarySegment, .blockedByOccupation, .unknown, .yes, .yes, encounter⟩
      .promptlyReturnToNonMotorLane = .unknownFacts := by
  exact ⟨rfl, rfl, rfl⟩

-- 触发条件与规范性质分别检查。
example : borrowingModelBinding.expected.2.2 .borrowAdjacentMotorLane = .permission := rfl

end CnLaw.Semantics.RoadTrafficBorrowing

namespace CnLaw.Semantics.DivorceEconomicCompensation

-- 三项列举义务按实际成立数计，其他重大负担不计入这三项。
example (p : ExtraDutyProfile) :
    let flags := [p.childRearing, p.elderCare, p.assistingSpouseWork]
    enumeratedDutyCount p = flags.count true ∧
    untriggeredEnumeratedCount p = flags.count false := by
  obtain ⟨a, b, c, d⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end CnLaw.Semantics.DivorceEconomicCompensation

namespace CnLaw.Semantics.MedicalThreeImmunities

-- 成立项与未成立项互换仍会守恒，分别按三项事实核对。
example (p : PresumedFaultProfile) :
    let flags := [p.violateRegulations, p.concealOrRefuseRecords, p.loseForgeAlterDestroyRecords]
    presumedFaultCount p = flags.count true ∧
    unpresumedFaultCount p = flags.count false := by
  obtain ⟨a, b, c⟩ := p
  cases a <;> cases b <;> cases c <;> decide

example (p : ImmunityProfile) :
    let flags := [p.nonCooperation, p.emergencyReasonableCare, p.medicalLevelLimit]
    immunityGroundCount p = flags.count true ∧
    nonImmunityGroundCount p = flags.count false := by
  obtain ⟨a, b, c⟩ := p
  cases a <;> cases b <;> cases c <;> decide

end CnLaw.Semantics.MedicalThreeImmunities

namespace CnLaw.Semantics.TrialSaleRules

-- 仅计四项列举行为，其他处分行为另行判断。
example (c : DeemedPurchaseConduct) :
    let flags := [c.paidPartialPrice, c.soldGoods, c.leasedGoods, c.createdSecurityInterest]
    establishedConductCount c = flags.count true ∧
    unestablishedConductCount c = flags.count false := by
  obtain ⟨a, b, d, e, f⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> decide

-- 起算当日和届满后均在模型的试用期风险规则之外。
example (c : TrialSaleCase) (day : Nat) :
    trialPeriodRiskBearer c (some day) =
      if c.trialStartDay < day ∧ day ≤ c.trialStartDay + c.trialDurationDays then
        some .seller else none := by
  simp [trialPeriodRiskBearer, isWithinTrialPeriod]
  rfl

end CnLaw.Semantics.TrialSaleRules

namespace CnLaw.Semantics.MarriageInterpCore

-- 仅在叠加最长保护期的解释下核对 240 个月与法院延长的组合。
example (c : PostDivorceRedivisionCase) (disc : Nat)
    (hd : c.discoveryMonth = some disc) (ha : c.divorceMonth < disc)
    (hm : HiddenCommonPropertyPenalty.hasPropertyMisconduct c.misconduct = true)
    (hf : disc ≤ c.filingMonth) (ht : c.filingMonth ≤ disc + 36) :
    evalArt84RedivisionSuit .withArt188TwentyYearLongStop c =
      if c.divorceMonth + 240 < c.filingMonth ∧ c.courtExtendedLongStop = false then
        .timeBarredByArt188LongStop else .timelyActionableWithPenalty := by
  simp [evalArt84RedivisionSuit, PostDivorceRedivisionCase.toArt1092Case,
    HiddenCommonPropertyPenalty.canSueForRedivision, hd, ha, hm, art84LimitationMonths,
    Nat.not_lt.mpr hf, Nat.not_lt.mpr ht]
  rfl

example (c : PostDivorceRedivisionCase) :
    evalArt83OmittedPropertyDivision c = true ↔
      c.isOmittedCommonProperty = true ∧ c.divorceMonth < c.filingMonth := by
  simp [evalArt83OmittedPropertyDivision]

end CnLaw.Semantics.MarriageInterpCore

namespace CnLaw.Semantics.BequestSupportAgreement

-- 适格相对人的未决履行状态单独返回待认定，金额已知时也一样。
example (c : AgreementInput) (he : isEligibleCounterparty c.counterparty = true)
    (hp : c.performance = .otherUnresolved) :
    evalBequestSupport c = some .pendingEvaluation := by
  simp [evalBequestSupport, he, hp]

end CnLaw.Semantics.BequestSupportAgreement

namespace CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave

-- 固定模型内的一孩顺产和登记事实，核对北京两种待遇各自的适用日期。
example (day : Nat) :
    totalMaternityEntitlement .beijing .statuteOnly { standardFirstChildFacts with asOfDay := day } =
      if day < 20211126 then none
      else some ⟨158, .statutoryDaysUnspecified, .provincialLocalRegulation⟩ := rfl

example (day : Nat) :
    marriageEntitlement .beijing { standardFirstChildFacts with asOfDay := day } =
      if day < 20211126 then none
      else some ⟨10, .workingDays, .provincialLocalRegulation⟩ := rfl

-- 产假总天数相同仍须保留沪苏地方延长部分的节假日口径。
example (j : Jurisdiction) (layer : JiangsuLayer) (f : FamilyLeaveFacts) (e : LeaveEntitlement)
    (hj : j = .shanghai ∨ j = .jiangsu) (h : totalMaternityEntitlement j layer f = some e) :
    e.unit = .baseCalendarPlusLocalHolidayExcluded := by
  unfold totalMaternityEntitlement at h
  split at h
  · contradiction
  · split at h <;> try contradiction
    have he := Option.some.inj h
    rw [← he]
    rcases hj with rfl | rfl <;> rfl

end CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave

namespace CnLaw.Semantics.ExtraditionHandover

-- 按已核定的历史记录，分别核对约定日当日重新约定、接收和申请延期的效果。
example (start : Nat) :
    let onDay : HandoverFacts :=
      { agreedHandoverDate := some start, currentDay := start, countFirst := true,
        receivedOn := none, uncontrollableCause := true,
        extensionRequestedOn := none, extensionDays := 0, extensionApproved := false }
    let received := { onDay with currentDay := start + 15, receivedOn := some start,
                                  uncontrollableCause := false }
    let extended := { onDay with currentDay := start + 15, extensionRequestedOn := some start,
                                  extensionDays := 5, extensionApproved := true,
                                  extensionApprovedOn := some start }
    (art40Model.expected onDay).reagreementPermitted = true ∧
    (art40Model.expected received).releaseRequired = false ∧
    (art40Model.expected extended).effectiveDeadline = some (start + 19) := by
  simp [art40Model, art40Outcome, canReagree, withinInitial, isAbandoned, effectiveDeadline?,
    initialDeadline?, extensionActive, canExtend, extensionRequestWithinInitial,
    receivedWithinInitial, receivedBy]

-- 两种待核解释共用适用域，是否承认授权部门决定另由候选结论区分。
example (r : DelegationReading) (d : GrantDecision) :
    (art52Candidate r).applies d ↔
      d.stateCouncilItself = true ∨ (d.authorizedDepartment = true ∧ d.authorizationInEffect = true) := by
  simp [art52Candidate]

end CnLaw.Semantics.ExtraditionHandover

namespace CnLaw.Semantics.CriminalProcedureReview

-- 直接核对两种待核候选的命题，区分直接受理与公安案件经检察院审查。
example (f : ReviewFacts) :
    ((upperReviewCandidate false).holds f ↔ f.directlyAccepted = true) ∧
    ((upperReviewCandidate true).holds f ↔
      f.directlyAccepted = true ∨ f.policeCaseReviewed = true) :=
  ⟨Iff.rfl, Iff.rfl⟩

end CnLaw.Semantics.CriminalProcedureReview

namespace CnLaw.Semantics.Desertification

-- 待核字面解释中，行政处分与刑事责任任一渠道成立即可。
example (f : Art44Facts) :
    art44LiteralReading.holds f ↔
      ((f.funds.intercepted = .established ∨ f.funds.misappropriated = .established) ∧
       f.isResponsiblePerson = .established ∧ f.administrativeSanctionSubject = .established ∧
       (f.supervisoryOrganPath = .established ∨ f.superiorDepartmentPath = .established)) ∨
      ((f.funds.intercepted = .established ∨ f.funds.misappropriated = .established) ∧
       f.crimeEstablished = .established) := by
  simp only [art44LiteralReading, art44_admin_sanction_iff, art44_criminal_iff, art37_diversion_iff]

end CnLaw.Semantics.Desertification

namespace CnLaw.Semantics.StatutoryPeriods.CommunityCorrection

example (area original copied : Bool) :
    recommendation area original copied = true ↔
      (area = true ∨ original = true) ∧ copied = true := by
  cases area <;> cases original <;> cases copied <;> decide

end CnLaw.Semantics.StatutoryPeriods.CommunityCorrection

namespace CnLaw.Semantics.StatutoryPeriods.JudicialAssistance

-- 条约末日仍在保护期内，逾期后分别核对阻碍离境的原因与入境后的强制措施。
example (now last : Nat) (force other compulsion : Bool) :
    let s : Stay := { now, clock := .treaty last, forceMajeure := force,
                      otherSpecialCause := other, postEntryCompulsion := compulsion }
    let active := decide (now ≤ last) || force || other
    guarantees s = (active, active && !compulsion) := by
  by_cases h : last < now
  · simp [guarantees, protection, expired, h, Nat.not_le.mpr h]
  · simp [guarantees, protection, expired, h, Nat.le_of_not_gt h]

end CnLaw.Semantics.StatutoryPeriods.JudicialAssistance

namespace CnLaw.Semantics.ParentalHomePurchase

-- 婚后明确约定归另一方时，按出资方核对甲、乙各自的份额。
example (side : ContributorSide) (both exclusive : Bool) (amount : Option Nat) :
    allocatedSharesFen ⟨side, true, both, .clearPersonalToOther, exclusive, amount⟩ =
      amount.map (fun n => match side with
        | .spouseAParents => (0, n)
        | .spouseBParents => (n, 0)) := by
  cases side <;> cases amount <;> rfl

end CnLaw.Semantics.ParentalHomePurchase

namespace CnLaw.Semantics.SchoolLiabilityDualTrack

example (c : SchoolInjuryCase) :
    thirdPartyDirectLiable c = true ↔ c.duringStudyOrLiving = true ∧ c.harmSource = .thirdParty := by
  obtain ⟨cap, during, src, duty⟩ := c
  cases cap <;> cases during <;> cases src <;> cases duty <;> decide

end CnLaw.Semantics.SchoolLiabilityDualTrack

namespace CnLaw.Semantics.HighAltitudeThrowingLayers

-- 起初即查明侵权人时，总损失已知则两项均为零，总损失未明则保留未知。
example (c : HighAltitudeCase) (h : c.tortfeasorIdentified = true) :
    uncoveredLossFen c = c.totalLossFen.map (fun _ => 0) ∧
    recourseAmountFen c = c.totalLossFen.map (fun _ => 0) := by
  cases ht : c.totalLossFen <;>
    simp [uncoveredLossFen, recourseAmountFen, canUsersRecourse, h, ht]

end CnLaw.Semantics.HighAltitudeThrowingLayers

namespace CnLaw.Semantics.IndividualIncomeTaxExempt

-- 减征后提取实纳额，全额征税保留原税额。只有待核定分支没有数值。
example (p red : Nat) :
    outcomePayableFen (.reducedTax red p) = some p ∧
    outcomePayableFen (.standardTax p) = some p ∧
    outcomePayableFen (.fullyExempt p) = some 0 ∧
    outcomePayableFen .pendingApproval = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.IndividualIncomeTaxExempt

namespace CnLaw.Semantics.CustodySupportModification

-- 已有负担能力且请求增额，尚无支持事由时，区分相关基数待核与已查明。
example (orig req : Nat) (inc : orig < req) (cost need : Option Nat) (change : Bool)
    (h₁ : ground1Met orig cost = false) (h₂ : ground2Met orig change need = false) :
    evalSupportModification ⟨some true, some orig, some req, cost, change, need, false⟩ =
      if cost.isNone = true ∨ (change = true ∧ need.isNone = true) then .insufficientData
      else .noStatutoryGround := by
  simp [evalSupportModification, Nat.not_le.mpr inc, h₁, h₂, missingRelevantBaseline]

end CnLaw.Semantics.CustodySupportModification

namespace CnLaw.Semantics.ReconsiderationDefendants

-- 仅有不予受理时另核，与复议维持的共同被告情形分开。
example : defendants (route [.nonAcceptance]) = .verify ∧
    defendants (route [.sameResult .unchanged]) = .joint := by decide

example (r : Route) (i : Issue) (b : Body) :
    canPresentAlone r i b = true ↔
      r = .upheld ∧ (i = .originalAct ∨ b = .reviewing) := by
  cases r <;> cases i <;> cases b <;> decide

end CnLaw.Semantics.ReconsiderationDefendants

namespace CnLaw.Semantics.MedicalDamageCompensation

-- 供方实际支付超过应负份额时，核对按总权重缩放的超付分子。
example (j : JointCausationCase) :
    supplierJointRecourseScaled j =
      j.supplierPaidFen * (j.hospitalWeight + j.supplierWeight) -
        j.totalDamageFen * j.supplierWeight := by
  unfold supplierJointRecourseScaled totalWeight supplierShareScaled
  dsimp only
  split <;> omega

end CnLaw.Semantics.MedicalDamageCompensation

namespace CnLaw.Semantics.CivilRetrialWindow

-- 仅核对模型对调解书起算当日及此前申请的分类，区别于日期缺失。
example (c : RetrialApplicationInput) (start filed : Nat)
    (hk : c.instrumentKind = .mediationStatement)
    (hd : c.mediationViolatedVoluntariness = true ∨ c.mediationContentViolatedLaw = true)
    (hs : retrialStartDay c = some start) (hf : c.applicationDay = some filed)
    (ht : filed ≤ start) :
    evalRetrialApplication c = some .excludedStartOrPrior := by
  rcases hd with h | h <;> simp [evalRetrialApplication, hk, h, hs, hf, ht]

end CnLaw.Semantics.CivilRetrialWindow

namespace CnLaw.Semantics.MediationConfirmationProcedure

example (joint : Bool) (eff filed : Nat) (src : MediationOrigin) (court : CompetentCourt) :
    evalApplicationAdmissibility ⟨false, joint, some eff, some filed, src, court⟩ =
      some .rejectedUnlawfulOrg := rfl

end CnLaw.Semantics.MediationConfirmationProcedure

namespace CnLaw.Semantics.AidReview

-- 申请材料尚未通知补正、已通知待回复、材料齐备待评估是三个不同阶段。
example : nextAction .missingBeforeNotice = .requestAllOrExplanation ∧
    nextAction .awaitingResponse = .awaitResponse ∧ nextAction (.ready none) = .assess := by decide

example : reconsiderObjection (some true) = .orderCorrection ∧
    reconsiderObjection (some false) = .upholdWithReasons ∧
    reconsiderObjection none = .pending := by decide

end CnLaw.Semantics.AidReview

namespace CnLaw.Semantics.VatCrossBorderWithholding

-- 购买方有正整数分扣缴结果时，直接核对四项范围事实、代理例外和金额。
example (f : Facts) (sales : Option Nat) (rate : Option VatRateEdges.Rate) (t : Nat) :
    purchaserTax? f sales rate = some t ↔
      f.underCurrentRules = some true ∧ f.overseasSupplier = some true ∧
      f.domesticTaxableTransaction = some true ∧ f.ordinaryScope = some true ∧
      f.compliantDomesticAgentForFilingAndPayment = some false ∧ 0 < t ∧
      ∃ n r, sales = some n ∧ rate = some r ∧ n * r.pct = t * 100 := by
  rw [tax_iff, purchaser_iff]
  simp only [InScope, and_assoc]

end CnLaw.Semantics.VatCrossBorderWithholding

namespace CnLaw.Semantics.ScienceBenefitRecovery

-- 仅核对字面可指认的退还对象，不采纳扩张解释。
example (f : Fraud55) :
    locatableReturnObject f = true ↔ f.goods = true ∨ 0 < f.cashFen := by
  simp [locatableReturnObject]

end CnLaw.Semantics.ScienceBenefitRecovery

namespace CnLaw.Semantics.PricingAuthority

open CnLaw.Organization

-- 中央和省级定价权限分别核对，均涵盖相应层级的其他有关部门。
example (w i : FactStatus) (approved : Bool) :
    centralPricing.expected .stateCouncilOtherDept w i approved =
      w.and (if approved then .established else i.not) := rfl

example (w i : FactStatus) (approved authorized : Bool) :
    provincialPricing.expected ⟨.provincialPriceDept, w, i, approved, authorized⟩ = w ∧
    provincialPricing.expected ⟨.provincialOtherDept, w, i, approved, authorized⟩ = w :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.PricingAuthority

namespace CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

open CnLaw.Organization

-- 联名人数达标且主席团决定列入时，只有先交专委会的路径依赖其意见状态。
example (n : Nat) (hn : 30 ≤ n) (prior : Bool) (opinion invited : FactStatus) :
    art18DeputyBillEligibility.expected ⟨false, n, .established, prior, opinion, invited⟩ =
      (.established, if prior then opinion else .established) := by
  simp [art18DeputyBillEligibility, hn, FactStatus.ofBool, FactStatus.established_and,
    FactStatus.and_established]

end CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

namespace CnLaw.Semantics.EnvironmentalThreeImmunities

-- 两项计数相加恒为三，仍须区分哪一项统计已举证的抗辩。
example (exempt mitigate unrelated : Bool) :
    let p : DefenseProofProfile := ⟨exempt, mitigate, unrelated⟩
    let proved := ([exempt, mitigate, unrelated].filter id).length
    (provedDefenseCount p, unprovedDefenseCount p) = (proved, 3 - proved) := by
  cases exempt <;> cases mitigate <;> cases unrelated <;> decide

end CnLaw.Semantics.EnvironmentalThreeImmunities

namespace CnLaw.Semantics.EvidenceExchangeDeadline

-- 仅核对逾期说明的分支入口，不断言一定处以罚款。
example (s : OverdueExplanationStatus) :
    triggersSanctionBranch s = true ↔ s = .refusedToExplain ∨ s = .reasonNotEstablished := by
  cases s <;> decide

end CnLaw.Semantics.EvidenceExchangeDeadline

namespace CnLaw.Semantics.CompanyLegalLiability

-- 已取得登记且适用实缴登记制。虚报额以分计，拟处罚款以百分之一分计。
example (base fine : Nat) (h : 0 < base) :
    evalArt250CompanyFineHolds true (.overstatedCapital true base) fine =
      some (5 * base ≤ fine ∧ fine ≤ 15 * base) := by
  simp [evalArt250CompanyFineHolds, proportionalFineOnFenHolds, Nat.ne_of_gt h]

end CnLaw.Semantics.CompanyLegalLiability

namespace CnLaw.Semantics.Constitution.LocalOrgans.Personnel

-- 只核对职务对应的机关类别，本级关系仍须另核。
example (office : JudicialOffice) :
    officeInstitutionRole office = match office with
      | .supervisionDirector => .localSupervisionCommission
      | .courtPresident => .localCourt
      | .procuratorGeneral => .localProcuratorate := by
  cases office <;> rfl

end CnLaw.Semantics.Constitution.LocalOrgans.Personnel

namespace CnLaw.Semantics.MovableSecurityPriority

-- 只检验两条字面顺位关系，保留竞存时的解释分歧。
example (env : EpistemicEnv) (a b : SecurityClaim)
    (kind : isRegistrableKind a.kind = true) (unregistered : a.regTime = none)
    (earlier : a.contractTime < b.contractTime) :
    LiteralArt403Priority env a b ↔ env b.id a.id = true := by
  simp [LiteralArt403Priority, kind, unregistered, earlier]

example (a b : SecurityClaim) (ta tb : Timestamp)
    (ka : isRegistrableKind a.kind = true) (kb : isRegistrableKind b.kind = true)
    (ra : a.regTime = some ta) (rb : b.regTime = some tb) :
    Art414StrictPriority a b ↔ ta < tb := by
  simp [Art414StrictPriority, ka, kb, ra, rb]

end CnLaw.Semantics.MovableSecurityPriority

namespace CnLaw.Semantics.Administrative.SoldierRank

-- 同时核对军士等次、等次序号和衔级序号。
example (r : SergeantRank) :
    sergeantOrderingModel.expected r = match r with
      | .masterSergeant1 => (.senior, 2, 6)
      | .masterSergeant2 => (.senior, 2, 5)
      | .masterSergeant3 => (.senior, 2, 4)
      | .staffSergeant1 => (.intermediate, 1, 3)
      | .staffSergeant2 => (.intermediate, 1, 2)
      | .sergeant => (.junior, 0, 1)
      | .corporal => (.junior, 0, 0) := by
  cases r <;> rfl

-- 两个开放解释在军士内部都须按严格高低比较，不裁断跨类关系。
example (a b : SergeantRank) :
    (literalHigherCandidate.holds (.sergeant a, .sergeant b) ↔ sergeantOrder b < sergeantOrder a) ∧
    (unifiedHigherCandidate.holds (.sergeant a, .sergeant b) ↔ sergeantOrder b < sergeantOrder a) := by
  simp only [literalHigherCandidate, unifiedHigherCandidate]
  cases a <;> cases b <;> decide

end CnLaw.Semantics.Administrative.SoldierRank

namespace CnLaw.Semantics.FirearmsControl

-- 仅核对待核的日常携带限缩解释，各项事实须同时成立。
example (c : Art34Case) :
    art34DailyCarryCandidate.holds c ↔
      c.missionPersonnel = .established ∧ c.intendsExport = .established ∧
      c.mfaExportNotified = .established ∧ c.removalNeededForExport = .established ∧
      c.removedFromMission = .established :=
  Iff.rfl

end CnLaw.Semantics.FirearmsControl

namespace CnLaw.Semantics.PublicOfficeRestoration

-- 待核的两种补发口径分别检验，不据此选定个案补发规则。
example (f : RemedyFacts) :
    ((backPayCandidate true).holds f ↔ f.revoked = .established) ∧
    ((backPayCandidate false).holds f ↔
      f.revoked = .established ∧ f.under57or58 = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

end CnLaw.Semantics.PublicOfficeRestoration

namespace CnLaw.Semantics.DrugControlDefinitions

-- 在待核的限缩解释下，目的与行为同时合法才排除该物质。
example (c : DrugScopeCase) :
    lawfulExcludedCandidate.holds c ↔
      (c.named.isSome = true ∨ c.otherControlled = true) ∧
      ¬ (c.lawfulPurpose = true ∧ c.lawfulConduct = true) := by
  cases hn : c.named <;> cases hp : c.lawfulPurpose <;> cases hc : c.lawfulConduct <;>
    simp [lawfulExcludedCandidate, lawfulUseExcluded, substanceIsDrug, hn, hp, hc]

end CnLaw.Semantics.DrugControlDefinitions

namespace CnLaw.Semantics.ScienceBenefitRecovery

-- 三个待核候选均覆盖现金或实物，税收减免和资格、用地利益的范围分别核对。
example (c : RecoveryCase) :
    let transferred := c.goods = true ∨ 0 < c.cashFen
    (transferredOnlyCandidate.holds c ↔ transferred) ∧
    (includeTaxCandidate.holds c ↔ transferred ∨ 0 < c.taxSavingFen) ∧
    (includeAllNonMonetaryCandidate.holds c ↔
      (transferred ∨ 0 < c.taxSavingFen) ∨ c.qualificationOrLand = true) := by
  simp [transferredOnlyCandidate, includeTaxCandidate, includeAllNonMonetaryCandidate,
    coveredByReturn, or_assoc]

end CnLaw.Semantics.ScienceBenefitRecovery

namespace CnLaw.Semantics.VehiclePurchaseTaxBase

-- 仅核对第六、七条字面候选，不推定一般核定权是否可补足价格。
example (c : AssessmentCase) :
    literalArticlesOnlyCandidate.holds c ↔
      c.missingArticle6Base = false ∨
      (c.declaredPriceObviouslyLow = true ∧ c.noJustifiedReason = true) := by
  simp [literalArticlesOnlyCandidate, statutoryResolution]

end CnLaw.Semantics.VehiclePurchaseTaxBase

section OrganizationReferences

open CnLaw.Semantics.OrganizationAuthority

namespace CnLaw.Semantics.Constitution.CommitteeLists

-- 不得把职务对应的机关类别替换成具名机关，或反过来。
example (office : OfficeClass) :
    incompatibilityOrganizationRefs.referent office =
      some (.organizationType (match office with
        | .administration => stateAdministrativeType
        | .supervision => supervisionType
        | .adjudication => peopleCourtType
        | .prosecution => peopleProcuratorateType)) := by
  cases office <;> rfl

example (target : OversightTarget) :
    oversightOrganizationRefs.referent target =
      some (.organization (match target with
        | .stateCouncil => stateCouncilOrgId
        | .militaryCommission => centralMilitaryCommissionOrgId
        | .supervisionCommission => nationalSupervisionCommissionOrgId
        | .supremeCourt => supremeCourtOrgId
        | .supremeProcuratorate => supremeProcuratorateOrgId)) := by
  cases target <;> rfl

end CnLaw.Semantics.Constitution.CommitteeLists

namespace CnLaw.Semantics.Constitution.LocalOrgans.Personnel

-- 范围外分类仍无引用，已列明的四类地方机关须分别指向对应类型。
example (role : InstitutionalRole) :
    institutionRoleRefs.referent role = match role with
      | .localCongress => some (.organizationType localCongressType)
      | .localSupervisionCommission => some (.organizationType localSupervisionType)
      | .localCourt => some (.organizationType localCourtType)
      | .localProcuratorate => some (.organizationType localProcuratorateType)
      | .other => none := by
  cases role <;> rfl

end CnLaw.Semantics.Constitution.LocalOrgans.Personnel

namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

-- 组成和代表名额指向常委会。选举、罢免关系取被选举或罢免一端。
example :
    committeeCompositionRefs.referent npcscOrgId = some (.organization npcscOrgId) ∧
    minorityRepresentationRefs.referent (npcscOrgId, .appropriateness) =
      some (.organization npcscOrgId) ∧
    committeeElectionRelationRefs.referent (npcOrgId, .elect, npcscOrgId) =
      some (.organization npcscOrgId) ∧
    committeeElectionRelationRefs.referent (npcOrgId, .remove, npcscOrgId) =
      some (.organization npcscOrgId) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- 任期相同和改选前继续行使职权分别引用原规则携带的机关。
example (org : CnLaw.Organization.OrgId) :
    committeeTermRulesRefs.referent (.sameLength org) = some (.organization org) ∧
    committeeTermRulesRefs.referent (.untilReplacementElected org) = some (.organization org) :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.Constitution.StandingCommitteeTerm

namespace CnLaw.Semantics.Administrative.RetiredCadres.ProvisionalRules

-- 特定届次会议保留原指称，不将它直接映射成常设机关。
example :
    resolutionOrganRefs.referent .stateCouncil = some (.organization stateCouncilOrgId) ∧
    resolutionOrganRefs.referent .npcscFifthSixteenth = none :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.RetiredCadres.ProvisionalRules

namespace CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

-- 只检验既有提案机关的身份引用，不从有无引用推断能否列入议程。
example (sponsor : NpcOrganSponsor) :
    npcOrganSponsorRefs.referent sponsor = match sponsor with
      | .npcsc => some (.organization npcscOrgId)
      | .stateCouncil => some (.organization stateCouncilOrgId)
      | .centralMilitaryCommission => some (.organization centralMilitaryCommissionOrgId)
      | .nationalSupervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
      | .supremeCourt => some (.organization supremeCourtOrgId)
      | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)
      | .presidium | .specialCommittee => none := by
  cases sponsor <;> rfl

end CnLaw.Semantics.Constitutional.LegislationLaw.NpcProcedure

end OrganizationReferences

-- 第七批。复核条件组合、分支遗漏与未核定输入。

namespace CnLaw.Semantics.TradeSecretInterpretation

open CnLaw.Organization

-- 非紧急与紧急性待核都不据此判定超时。
example (urgent : FactStatus) (hours : Nat) (h : urgent ≠ .established) :
    urgentRulingWithin48Model.expected urgent hours = .undetermined := by
  cases urgent <;> simp_all [urgentRulingWithin48Model, urgentRulingWithin48]

-- 第 21 条第 2 款。三项行为均被排除时，违反措施本身不足以成立该款民事责任。
example (c k : FactStatus) :
    let result := litigationDisclosureSanctionsModel.expected .established
    (result .negated .negated .negated c k).civilLiability = .negated ∧
    (result .undetermined .negated .negated c k).civilLiability = .undetermined ∧
    (result .negated .undetermined .negated c k).civilLiability = .undetermined ∧
    (result .negated .negated .undetermined c k).civilLiability = .undetermined ∧
    (result .negated .negated .negated c k).compulsoryMeasure = c ∧
    (result .negated .negated .negated c k).criminalLiability = k := by
  cases c <;> cases k <;> decide

example (v d u p c k : FactStatus) :
    let s := litigationDisclosureSanctionsModel.expected v d u p c k
    s.civilLiability = v.and (d.or (u.or p)) ∧
    s.compulsoryMeasure = v.and c ∧ s.criminalLiability = v.and k := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.TradeSecretInterpretation

namespace CnLaw.Semantics.SeaUseRights.Recovery

open CnLaw.Organization

-- 确需改变用途未获确认时不评报批合规，仍须独立判断实际擅改。
example (n z r c u : FactStatus) (h : n ≠ .established) :
    change.expected n z r c u = (.undetermined, c.and u) := by
  simp [change, h, unauthorizedChange]

end CnLaw.Semantics.SeaUseRights.Recovery

namespace CnLaw.Semantics.Social.LegalAid.Eligibility

open CnLaw.Organization

example (s t r : FactStatus) (h : s ≠ .established) :
    collection.expected s t r = .undetermined := by
  simp [collection, h]

end CnLaw.Semantics.Social.LegalAid.Eligibility

namespace CnLaw.Semantics.Administrative.ResettleCadres

-- 只有因工致残一路有给付时，两种就高次序都必须保留该笔金额。
example (p : CadreProfile) (w : Nat)
    (hs : standardPensionFen p = none) (hw : workInjuryPensionFen p = some w) :
    finalAmountPensionFen p = some w ∧ rateFirstPensionFen p = some w := by
  simp [finalAmountPensionFen, rateFirstPensionFen, hs, hw]

end CnLaw.Semantics.Administrative.ResettleCadres

namespace CnLaw.Semantics.Deputies.Duties

open CnLaw.Organization

-- 县级以上代表会期未核时，逮捕和刑事审判的许可手续均待核。
example (p : Procedure) :
    let q := { p with countyPlus := .established, inSession := .undetermined }
    safeguards.expected q (some .underArrest) = (.undetermined, .negated) ∧
    safeguards.expected q (some .onTrial) = (.undetermined, .negated) :=
  ⟨rfl, rfl⟩

-- 乡级三种措施均触发报告义务。立即性与接收渠道效力共同决定手续是否满足。
example (p : Procedure) (e : Exposure) (immediate : FactStatus) :
    safeguards.expected { p with countyPlus := .negated, immediate := immediate } (some e) =
      (immediate.and p.recognizedTownshipChannel, .established) := by
  cases e <;> cases immediate <;> rfl

end CnLaw.Semantics.Deputies.Duties

namespace CnLaw.Semantics.Customs.Clearance

open CnLaw.Organization

-- 区域内已排除犯罪嫌疑时，检查身体仍取决于走私嫌疑，批准不能代替该事实。
example (suspect delegated : FactStatus) (approvalBy : Director → FactStatus) :
    personalPowers.expected .established suspect .negated approvalBy delegated =
      (suspect, .negated) := by
  cases suspect <;> rfl

-- 逾周年日且申请记录未明。即使另有证件环节的记录，也不据此肯定上缴依据。
-- 已核实限制进口且须交证件时，确认不能提供才排除发还，否则保留待核。
example (unable : FactStatus) :
    proceeds.expected ⟨⟨2024, 2, 29⟩, ⟨2025, 3, 1⟩, .undetermined,
      .established, .established, unable⟩ =
      ((if unable = .established then .negated else .undetermined), .undetermined) := by
  cases unable <;> decide

end CnLaw.Semantics.Customs.Clearance

namespace CnLaw.Semantics.FrontierHealthQuarantine.PortResponse

open CnLaw.Organization

-- 患病可能性未获肯定时，发卡和通知的履行状态待核。优先诊治始终另看持卡。
example (possible issued notified holds : FactStatus) :
    priority.expected possible issued notified holds =
      ((match possible with
       | .established => issued.and notified
       | .negated | .undetermined => .undetermined), holds) := by
  cases possible <;> rfl

-- 重大疫情与口岸应急需要均成立才核三方参与。未触发和触发未明均不判未履行。
example (major need : FactStatus) (filed : Applicant → FactStatus) :
    request.expected major need filed =
      (major.and need, match major, need with
       | .established, .established => (filed .customs).and ((filed .health).and (filed .control))
       | _, _ => .undetermined) := by
  cases major <;> cases need <;> rfl

end CnLaw.Semantics.FrontierHealthQuarantine.PortResponse

namespace CnLaw.Semantics.InternationalCriminalAssistance.IncomingRequests

open CnLaw.Organization

-- 三类外国主体均在列，给定任一主体都不会落入列举之外。
example (a : ForeignParty) : a ∈ parties.expected := by
  cases a <;> decide

-- 条约是否适用、适用条约是否规定内容，任一待核时均不预选审查路径。
example (p : Papers) :
    filing.expected { p with treaty := .undetermined } = .undetermined ∧
    filing.expected { p with treaty := .established, prescribesContent := .undetermined } =
      .undetermined ∧
    filing.expected { p with treaty := .established, prescribesContent := .established } =
      p.treatyContentMet :=
  ⟨rfl, rfl, rfl⟩

-- 特别语言安排未核时保留待核。已确认未采用时才合查两份译文。
example (complied request attachments : FactStatus) :
    language.expected .undetermined complied request attachments = .undetermined ∧
    language.expected .negated complied request attachments = request.and attachments ∧
    language.expected .established complied request attachments = complied :=
  ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.InternationalCriminalAssistance.IncomingRequests

-- 第八批。核对待核与明确否定、条件组合和分支输出。

namespace CnLaw.Semantics.CreditorRevocation

open CnLaw.Organization

-- #1868
-- 价格等于市价时，关联关系和不合理认定不得互相替代。
example (related finding : Bool) :
    hasSubstantiveRevocationRight
      (.onerous (.lowPriceTransfer 100 100) true true related finding) = (related && finding) ∧
    hasSubstantiveRevocationRight
      (.onerous (.highPriceAcquisition 100 100) true true related finding) = (related && finding) := by
  cases related <;> cases finding <;> decide

end CnLaw.Semantics.CreditorRevocation

namespace CnLaw.Semantics.Customs.Guarantee

open CnLaw.Organization

-- #1929
example (c p : FactStatus) :
    eligible .unknown c p =
      (if c = .negated ∨ p = .established then .negated else .undetermined) := by
  cases c <;> cases p <;> decide

end CnLaw.Semantics.Customs.Guarantee

namespace CnLaw.Semantics.InfectiousDisease.Construction

open CnLaw.Organization

-- #1931
example (d : FactStatus) :
    enforcer d .unknown = (if d = .negated then .negated else .undetermined) := by
  cases d <;> decide

end CnLaw.Semantics.InfectiousDisease.Construction

namespace CnLaw.Semantics.Water.Facilities

open CnLaw.Organization

-- #1938
example : covered .other = .negated ∧ covered .unknown = .undetermined := by decide

end CnLaw.Semantics.Water.Facilities

namespace CnLaw.Semantics.CommonLanguage

open CnLaw.Organization

-- #1952
-- 仅核对特别规则读法的输出，保留并用读法。
example (c : ConcurrenceCase) :
    art30UnderLexSpecialis { c with
      art21SecondPersonnel := .established,
      speechViolation := .established } = .negated ∧
    art30UnderLexSpecialis { c with
      art21SecondPersonnel := .established,
      speechViolation := .undetermined } = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.CommonLanguage

namespace CnLaw.Semantics.AgriProductQuality.Penalties

open CnLaw.Organization

-- #1962
example (s l : FactStatus) :
    licenseRevocationDue .tier71 s l = .negated ∧ licenseRevocationDue .tier72 s l = .negated :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.AgriProductQuality.Penalties

namespace CnLaw.Semantics.Cybersecurity.SupplyChainReview

open CnLaw.Organization

-- #1963
example :
    subjectToCybersecurityLaw .unresolved = .undetermined ∧
    requiresSecrecyLawToo .unresolved = .undetermined ∧
    requiresSecrecyLawToo .military = .undetermined ∧
    reviewDeficient .passed = .negated ∧ reviewDeficient .unknown = .undetermined := by decide

end CnLaw.Semantics.Cybersecurity.SupplyChainReview

namespace CnLaw.Semantics.IslandProtection

open CnLaw.Organization

-- #1964
example (tour : Bool) :
    art47PenalizesUnapprovedActivity .quarrying tour = some .art47p1 ∧
    art47PenalizesUnapprovedActivity .sandDigging tour = some .art47p1 ∧
    art47PenalizesUnapprovedActivity .logging tour = some .art47p1 := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.IslandProtection

namespace CnLaw.Semantics.AnimalHusbandry.BreedingLicense

open CnLaw.Organization

-- #1969
-- 无证经营与伪造证件的收缴后果分开。
example (c e s : FactStatus) :
    (art82Measures .unlicensedOperation c e s).seizeForgedAltered = .negated ∧
    (art82Measures .forgeLicense c e s).seizeForgedAltered = c ∧
    (art82Measures .alterLicense c e s).seizeForgedAltered = c := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.AnimalHusbandry.BreedingLicense

namespace CnLaw.Semantics.CoalLaw

open CnLaw.Organization

-- #1970
example (f : MiningOperationFacts) (risk : FactStatus) :
    art24p2Violated { f with
      unauthorizedPillar := .negated, usedDangerousMethod := .established,
      mayEndangerAdjacent := risk } = risk := by
  cases risk <;> rfl

end CnLaw.Semantics.CoalLaw

namespace CnLaw.Semantics.PrivateEconomy

open CnLaw.Organization

-- #1987
-- 已有拒付或拖延且未查明其他违约时，援引理由与账款主体须同时核对。
example (a : Account) (h : publicAccount.expected a.payer a.privateCreditor = .established) :
    paymentBreach.expected { a with refusedOrDelayed := .established, otherBreach := .negated } =
      barredReason.expected a.cited a.waiting a.agreed a.otherWaitWithoutAgreement := by
  simp only [paymentBreach, h]
  cases barredReason.expected a.cited a.waiting a.agreed a.otherWaitWithoutAgreement <;> rfl

end CnLaw.Semantics.PrivateEconomy

namespace CnLaw.Semantics.RuralRevitalization

open CnLaw.Organization

-- #1990
example :
    inspection.expected (some .township) .established .established = .negated ∧
    inspection.expected none .established .established = .undetermined := by decide

end CnLaw.Semantics.RuralRevitalization

namespace CnLaw.Semantics.Administrative.DefenseTransport

open CnLaw.Organization

-- #2017
example (v : ViolationKind) (gain : Nat) (damage : Bool) (h : gain ≠ 0) :
    (art55Sanction v gain damage).fineBand = some ⟨gain, 5 * gain⟩ := by
  simp [art55Sanction, h]

end CnLaw.Semantics.Administrative.DefenseTransport

namespace CnLaw.Semantics.ServicememberStatus

open CnLaw.Organization

-- #2023
example (need : FactStatus) :
    (art50HousingPreferential .militaryFamily need .negated).priorityResolution = need ∧
    (art50HousingPreferential .militaryFamily need .negated).preferentialDiscount = .negated ∧
    (art50HousingPreferential .bereavedMartyr need .negated).preferentialDiscount = need := by
  cases need <;> decide

end CnLaw.Semantics.ServicememberStatus

namespace CnLaw.Semantics.NationalIntelligence

open CnLaw.Organization

-- #2024
-- 未提供主体、行为、对象或期限时，其余条件齐备也不能径作否定。
example :
    art15SpecialMeasureAuthorized none .established .established .established = .undetermined ∧
    art16ActionAuthorized none .established .established .established .established = .undetermined ∧
    art17p2RequisitionEligible none .established .established .established = .undetermined ∧
    art18ExemptionRequestEligible none none .established .established = .undetermined ∧
    art23ProtectionDutyTriggered (some .agencyStaff) none .established .established = .undetermined ∧
    art28_29DetentionAuthorized none .established none = .undetermined := by decide

end CnLaw.Semantics.NationalIntelligence

namespace CnLaw.Semantics.Constitutional.ForeignRelations

open CnLaw.Organization

-- #2027
example (e : CoreNationalInterest → FactStatus) :
    countermeasureTriggerBroad .established .negated e = endangersAnyCoreInterest e ∧
    countermeasureTriggerBroad .negated .negated e = .negated := by
  unfold countermeasureTriggerBroad
  cases endangersAnyCoreInterest e <;> decide

end CnLaw.Semantics.Constitutional.ForeignRelations

namespace CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability

open CnLaw.Organization

-- #2029
example (r : PenaltyReferralReading) (e : EnforcementCase) :
    (art38PenaltyCandidate r).applies e →
      e.withinStatutoryDuty = .established ∧ violatesArt37 e.conduct = .established :=
  fun h => ⟨h.1, h.2⟩

end CnLaw.Semantics.Constitutional.PatrioticEducation.ProhibitionsAndLiability

namespace CnLaw.Semantics.Constitutional.LegalPublicity

open CnLaw.Organization

-- #2032
example (improvement feedback : Bool) :
    breachedArt57PromptDuty false improvement feedback = false := rfl

example :
    hasJusticeCompetence (some .stateCouncil) .localAdministrativeRegion = .negated ∧
    mustReportToSameLevelStandingCommittee (some .belowCounty) = .negated ∧
    mustReportToSameLevelStandingCommittee none = .undetermined ∧
    shouldIssuePublicityPrompt none .established .established .established = .undetermined := by decide

end CnLaw.Semantics.Constitutional.LegalPublicity

namespace CnLaw.Semantics.Constitutional.EthnicUnity.LiabilityAndRemedies

open CnLaw.Organization

-- #2033
example (f : Art62Facts) :
    evalArt62CriminalLiability
      { f with mode := .undetermined, activity := .undetermined, constitutesCrime := .established } =
      .undetermined := rfl

end CnLaw.Semantics.Constitutional.EthnicUnity.LiabilityAndRemedies

namespace CnLaw.Semantics.HongKongGarrison.Jurisdiction

open CnLaw.Organization

-- #2036
example (duty : FactStatus) :
    onDutyTortDamagesApplyHksarLaw .established .established duty = duty ∧
    onDutyTortDamagesApplyHksarLaw .established .negated duty = .negated := by
  cases duty <;> decide

end CnLaw.Semantics.HongKongGarrison.Jurisdiction

namespace CnLaw.Semantics.Constitutional.AntiSecession

open CnLaw.Organization

-- #2037
example :
    statutoryOrganRef .npcStandingCommittee = some (.organization OrganizationAuthority.npcscOrgId) :=
  rfl

end CnLaw.Semantics.Constitutional.AntiSecession

namespace CnLaw.Semantics.Constitutional.HongKongNationalSecurity.JurisdictionAndProcedure

open CnLaw.Organization

-- #2038
example (f : ScopeFacts) (time : FactStatus) :
    temporalScope none time = .undetermined ∧
    extraterritorialApplicable { f with actor := none } = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.Constitutional.HongKongNationalSecurity.JurisdictionAndProcedure

namespace CnLaw.Semantics.Social.HomeLeave

open CnLaw.Organization

-- #2057
example (option : Bool) :
    selectSchedule .spouse true option = some .spouseAnnual ∧
    selectSchedule .parents false option =
      some (if option then .unmarriedParentsBiennial else .unmarriedParentsAnnual) := by
  cases option <;> decide

end CnLaw.Semantics.Social.HomeLeave

namespace CnLaw.Semantics.MeritMedal

open CnLaw.Organization

-- #2058
example (f : RedStarFacts) (level demotion : FactStatus) :
    matchesArt3Literal
      { f with
        seniorColonelOrBelowOrUnranked := .negated
        majorGeneralOrAbove := .negated
        provincialMinisterialOrAbove := level
        demotedAfter19650522 := demotion } = level.and demotion := by
  cases level <;> cases demotion <;> rfl

end CnLaw.Semantics.MeritMedal

namespace CnLaw.Semantics.SecuritiesFunds.HolderMeeting

open CnLaw.Organization

-- #2130
example (total units : Nat) (h : total = 0 ∨ total < units) :
    tenth total units = .undetermined := by simp [tenth, h]

example (three six day : Nat) (atThree : FactStatus) (h : six ≤ three) :
    window three six day atThree = .undetermined := by simp [window, h]

end CnLaw.Semantics.SecuritiesFunds.HolderMeeting

namespace CnLaw.Semantics.CivilProcedure.AppealAndCapacity

open CnLaw.Organization

-- #2228
example (f : AppealWithdrawalFacts) :
    withdrawalGateExtension { f with againstRuling := true } = f.beforeRulingIssued ∧
    withdrawalGateExtension { f with againstRuling := false } = f.beforeJudgmentDeclared :=
  ⟨rfl, rfl⟩

example (f : CapacityFacts) (request proof : FactStatus) :
    degreeChangeRequest
      { f with
        thePersonHimself := .established
        priorNoCapacity := .established
        priorLimitedCapacity := .negated
        seekNoToLimited := request } = request ∧
    degreeChangeProven
      { f with
        thePersonHimself := .established
        priorNoCapacity := .negated
        priorLimitedCapacity := .established
        seekLimitedToNo := request
        aggravationProven := proof } = request.and proof := by
  cases request <;> cases proof <;> exact ⟨rfl, rfl⟩

end CnLaw.Semantics.CivilProcedure.AppealAndCapacity

namespace CnLaw.Semantics.PrivateEducation.SchoolClosure

open CnLaw.Organization

-- #2266
example (d : FactStatus) : finalSteps.expected .established .established d = d := by
  cases d <;> rfl

end CnLaw.Semantics.PrivateEducation.SchoolClosure

namespace CnLaw.Semantics.Cooperative.MembershipExit

open CnLaw.Organization

-- #2274
example (f : Notice) :
    application.expected { f with specialCharter := .undetermined } = .undetermined := rfl

end CnLaw.Semantics.Cooperative.MembershipExit

namespace CnLaw.Semantics.LaborArbitration.FormationRecusal

open CnLaw.Organization

-- #2276
example :
    formationNotice.expected (some 5) none .established .established = .undetermined := rfl

end CnLaw.Semantics.LaborArbitration.FormationRecusal

namespace CnLaw.Semantics.Ecology.WasteRecovery.Duties

open CnLaw.Organization

-- #2308
example (d m s o a : FactStatus) :
    (handover.expected .established d m s o a).1 = d := by
  cases d <;> rfl

end CnLaw.Semantics.Ecology.WasteRecovery.Duties

namespace CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards

open CnLaw.Organization

-- #2314
example (s : FactStatus) (t : Team) :
    teamCheck.expected s { t with assignedSpecialists := 1, otherAssigned := 0 } = .negated := rfl

end CnLaw.Semantics.Economic.AssetAppraisal.ReportSafeguards

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership

open CnLaw.Organization

-- #2317
example :
    extension.expected ⟨.established, .established, .established, .established, none, 7⟩ =
      .undetermined := rfl

end CnLaw.Semantics.CivilCommercial.CollectiveEconomy.Membership

namespace CnLaw.Semantics.WorkerRetirement.Separation

open CnLaw.Organization

-- #2335
example (m r : FactStatus) (amount : Nat) (h : amount ≠ 15000) (k : amount ≠ 30000) :
    retirementMove.expected m r amount = .negated := by
  cases m <;> simp [retirementMove, h, k, FactStatus.and]

end CnLaw.Semantics.WorkerRetirement.Separation

namespace CnLaw.Semantics.ExportControl.Licensing

open CnLaw.Organization

-- #2382
example (m d : FactStatus) (r : Ground → FactStatus) :
    (removal.expected .undetermined m r d).2.2 = .undetermined := rfl

end CnLaw.Semantics.ExportControl.Licensing

namespace CnLaw.Semantics.SpecialEquipment.UseSafety

open CnLaw.Organization

-- #2384
example (passed : FactStatus) :
    stop.expected .undetermined passed = .undetermined := rfl

example (a j : FactStatus) :
    investigation.expected (some .general) (some .national) a j = .undetermined := rfl

end CnLaw.Semantics.SpecialEquipment.UseSafety

namespace CnLaw.Semantics.MineralResources.Rights

open CnLaw.Organization

-- #2386
-- 第一、二项均不适用时，仍须核对国务院自然资源主管部门的规定。
example (x : FactStatus) :
    noExplorationRightNeeded.expected ⟨.negated, .negated, .negated, .negated,
      fun | .council => .negated | .resourcesDepartment => x⟩ = x := by
  cases x <;> rfl

example (years : Option Nat) (due remains : FactStatus) :
    (mining.expected years due remains .established).2 = .undetermined ∧
    (mining.expected years due remains .undetermined).2 = .undetermined ∧
    conversion.expected due remains .established = .undetermined ∧
    conversion.expected due remains .undetermined = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

example (extendReading exempt licensed : FactStatus) :
    unlicensed.expected extendReading .undetermined exempt licensed = .undetermined := rfl

end CnLaw.Semantics.MineralResources.Rights

namespace CnLaw.Semantics.WildlifeProtection.Permits

open CnLaw.Organization

-- #2387
example (migrating exception : FactStatus) :
    huntingBars.expected (fun _ => .negated) exception migrating .established =
      (.negated, migrating) := by
  cases migrating <;> cases exception <;> rfl

-- 购买不走凭标识出售、利用的路径。特殊需要均排除时，三种读法下均否。
example (reading : MarkReading) (f : Trade) :
    nationalTrade.expected reading .purchase
      { f with need := fun _ => .negated, traceable := .established } = .negated := rfl

end CnLaw.Semantics.WildlifeProtection.Permits

namespace CnLaw.Semantics.HighwayProtection

open CnLaw.Organization

-- #2398
example (need : FactStatus) :
    routes.expected .tunnel (fun _ => .established) need .established =
      (.established, .negated, need) ∧
    routes.expected .tunnel (fun _ => .negated) need .established =
      (.negated, .negated, .negated) := by
  cases need <;> decide

example (a b c d : FactStatus) :
    carriage.expected .negated a b c d = .undetermined ∧
    facilityCheck.expected (fun _ => .negated) a b c d = .undetermined ∧
    loadSafeguards.expected .undetermined a b c = .undetermined := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.HighwayProtection

namespace CnLaw.Semantics.Lawyer.Practice

open CnLaw.Organization

-- #2400
example (court agency defence : FactStatus) (e : SpeechException → FactStatus) :
    immunity.expected .negated court agency defence e = .undetermined ∧
    immunity.expected .undetermined court agency defence e = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.Lawyer.Practice

namespace CnLaw.Semantics.Administrative.Prison.Intake

open CnLaw.Organization

-- #2401
example (c f : FactStatus) :
    belongings.expected .negated c f = (.negated, c.and f, c.not.or f.not) := by
  cases c <;> cases f <;> rfl

example (a b : FactStatus) :
    namedNotice.expected .undetermined a = .undetermined ∧
    review.expected .negated a b = (.negated, .undetermined) ∧
    competentTransfer.expected .established .negated a b = .undetermined ∧
    notice.expected (some 5) .negated .undetermined a b =
      (.undetermined, .established, .undetermined) := ⟨rfl, rfl, rfl, rfl⟩

-- 案件类型未明且两种控诉文书仅送达一种，其他文书齐备仍待核。
example :
    papers.expected .undetermined (fun _ => .negated)
      (fun p => if p = .indictment then .negated else .established) =
      .undetermined := by decide

end CnLaw.Semantics.Administrative.Prison.Intake

namespace CnLaw.Semantics.PublicOffice.SanctionChoices

open CnLaw.Organization

-- #2402
example (v : FactStatus) (g : Grade) :
    grassrootsChoice.expected .undetermined v g = .undetermined ∧
    grassrootsChoice.expected .negated v g = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.PublicOffice.SanctionChoices

namespace CnLaw.Semantics.FoodSafety.Control

open CnLaw.Organization

-- #2404
example (possible confirmed : FactStatus) :
    controls.expected .established .established possible confirmed = (possible, confirmed) := by
  cases possible <;> cases confirmed <;> rfl

example (a b c : FactStatus) :
    distribution.expected .undetermined .negated a b c =
      ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    selection.expected .undetermined a b c = .undetermined ∧
    repeatMethod.expected .negated a = .undetermined ∧
    firstReport.expected (fun _ => .negated) a b = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

example (s : Sampling) :
    samplingCheck.expected .undetermined s = .undetermined := rfl

end CnLaw.Semantics.FoodSafety.Control

namespace CnLaw.Semantics.CustomsDuty.Collection

open CnLaw.Organization

-- #2405
example (specialResult last : FactStatus) :
    origin.expected .negated specialResult .established .negated last = .established := rfl

end CnLaw.Semantics.CustomsDuty.Collection

namespace CnLaw.Semantics.Assembly.Permits

open CnLaw.Organization

-- #2408
example :
    appointment.expected .established .undetermined = (.undetermined, .negated) := by decide

end CnLaw.Semantics.Assembly.Permits

namespace CnLaw.Semantics.AdministrativeLitigation.FilingReview

open CnLaw.Organization

-- #2412
example (clock : Clock) (a b c : FactStatus) :
    deferred.expected clock .negated a b = (.negated, .undetermined) ∧
    oral.expected .undetermined a b c = (.undetermined, .undetermined) := ⟨rfl, rfl⟩

end CnLaw.Semantics.AdministrativeLitigation.FilingReview

namespace CnLaw.Semantics.Economic.ECommerceDuties.Transactions

open CnLaw.Organization

-- #2413
example (loss proved : FactStatus) :
    paymentError.expected .established .undetermined loss proved =
      (.undetermined, .undetermined) ∧
    paymentError.expected .established .negated .negated .negated =
      (.negated, .negated) := ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.ECommerceDuties.Transactions

namespace CnLaw.Semantics.SurveyingMapping.Access

open CnLaw.Organization

-- #2415
example (x : FactStatus) :
    basicMarkAuthority.expected .negated x = x ∧
    regulationSupply.expected .established .negated .negated x = x := by
  cases x <;> exact ⟨rfl, rfl⟩

example (r : Release) :
    publication.expected { r with
      importantInArea := .established,
      councilApprovedSubmission := .negated, issuedAfterApproval := fun _ => .established } =
      .undetermined := rfl

end CnLaw.Semantics.SurveyingMapping.Access

namespace CnLaw.Semantics.Economic.CivilAviation.CarrierLiability

open CnLaw.Organization

-- #2416
example (custody : FactStatus) :
    carriage.expected .established custody .negated .negated .negated .negated =
      (custody, custody) := by
  cases custody <;> rfl

end CnLaw.Semantics.Economic.CivilAviation.CarrierLiability

namespace CnLaw.Semantics.StandingSupervision

open CnLaw.Organization

-- #2421
example (b m w : FactStatus) :
    defence.expected .negated b m w = .undetermined ∧
    defence.expected .undetermined b m w = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.StandingSupervision

namespace CnLaw.Semantics.Economic.ProductQuality.Remedies

open CnLaw.Organization

-- #2422
example (x : Shortfall) (p f r : FactStatus) :
    (reimbursement.expected x p f r .established).2 = .undetermined ∧
    (reimbursement.expected x p f r .undetermined).2 = .undetermined ∧
    extinction.expected none (some none) = .undetermined := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.ProductQuality.Remedies

namespace CnLaw.Semantics.MineSafety.Production

open CnLaw.Organization

-- #2428
example (labour : FactStatus) :
    acceptance.expected .established .established labour .established .established =
      (labour, .negated) := by
  cases labour <;> rfl

end CnLaw.Semantics.MineSafety.Production

namespace CnLaw.Semantics.ForeignInvestment.Regime

open CnLaw.Organization

-- #2429
example (x : FactStatus) :
    performance.expected .negated x = .undetermined ∧
    performance.expected .undetermined x = .undetermined ∧
    coordination.expected .negated x = .undetermined ∧
    coordination.expected .undetermined x = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.ForeignInvestment.Regime

namespace CnLaw.Semantics.Procuratorate.Organization

open CnLaw.Organization

-- #2433
example (x y : FactStatus) :
    (supervision.expected .negated .protest .established .established x y).fulfilled =
      .undetermined ∧
    form.expected .undetermined x = .undetermined ∧
    form.expected .negated x = .undetermined := ⟨rfl, rfl, rfl⟩

example (g : Grounds) :
    power.expected { g with hierarchy := .established } .approve = .undetermined := rfl

end CnLaw.Semantics.Procuratorate.Organization

namespace CnLaw.Semantics.EnterpriseIncomeTax.AnnualAssessment

open CnLaw.Organization

-- #2437
-- 其他境内所得可用于确定非居民身份，与本笔境外所得分别核对。
example (due : FactStatus) :
    scope.expected ⟨.negated, .negated, .negated, .established, .negated,
      .negated, .negated⟩ = (.negated, .negated) ∧
    withholding.expected ⟨.negated, .negated, .negated, .undetermined, .negated,
      .negated, .negated⟩ due = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.EnterpriseIncomeTax.AnnualAssessment

namespace CnLaw.Semantics.PublicCulture.FacilityAccess

open CnLaw.Organization

-- #2438
example (p : ProvisionFacts) :
    provisionCheck.expected { p with publicInterestUnit := .negated } = .undetermined ∧
    provisionCheck.expected { p with publicInterestUnit := .undetermined } = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.PublicCulture.FacilityAccess

namespace CnLaw.Semantics.Counterterrorism.Measures

open CnLaw.Organization

-- #2442
example (a b c d : FactStatus) (r : Outcome) :
    station.expected .negated a b = .undetermined ∧
    finality.expected .undetermined (some r) = .undetermined ∧
    announcement.expected .undetermined a b = .undetermined ∧
    operator.expected .negated a b c = .undetermined ∧
    order.expected .undetermined a b c d = .undetermined := ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Counterterrorism.Measures

namespace CnLaw.Semantics.Administrative.CoastGuard.MaritimePowers

open CnLaw.Organization

-- #2448
example (z : Zone) :
    designation.expected { z with valid := .established, relativeToProvince := some .lt } =
      .negated := rfl

end CnLaw.Semantics.Administrative.CoastGuard.MaritimePowers

namespace CnLaw.Semantics.Economic.SeedLaw.Varieties

open CnLaw.Organization

-- #2449
example :
    statutory.expected ⟨.established, .established, .established⟩ none =
      (.established, .undetermined) := rfl

end CnLaw.Semantics.Economic.SeedLaw.Varieties

namespace CnLaw.Semantics.RuralRevitalization.LandUse

open CnLaw.Organization

-- #2453
-- 只查对照解释的适用域，不改变现行解释。
example (s m w p : FactStatus) :
    bothRequired.expected.applies (s, m, w, p) ↔ s = .established ∧ m = .established := by
  exact FactStatus.and_eq_established_iff s m

end CnLaw.Semantics.RuralRevitalization.LandUse

namespace CnLaw.Semantics.EthnicRegionalAutonomy.Organs

open CnLaw.Organization

-- #2454
example (p a r : FactStatus) :
    (boundaryChange.expected .established p .undetermined a r).2 = .undetermined ∧
    standing.expected .province (fun _ => a) = .undetermined ∧
    regional.expected .negated (fun _ => r) = .undetermined ∧
    (lower.expected .established .autonomousCounty a (fun _ => r)).1 = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

example (s : Staffing) :
    members.expected { s with inScope := .undetermined } = .undetermined := rfl

end CnLaw.Semantics.EthnicRegionalAutonomy.Organs

namespace CnLaw.Semantics.FireProtection.Regime

open CnLaw.Organization

-- #2457
example (finished : FactStatus) :
    completion.expected .established finished .negated =
      (finished, .negated, .negated) := by
  cases finished <;> rfl

end CnLaw.Semantics.FireProtection.Regime

namespace CnLaw.Semantics.Tourism.ContractPerformance

open CnLaw.Organization

-- #2460
example (failure harm : FactStatus) :
    selfActivity.expected .negated failure harm .undetermined = .negated ∧
    selfActivity.expected .negated failure harm .established = .negated := ⟨rfl, rfl⟩

end CnLaw.Semantics.Tourism.ContractPerformance

namespace CnLaw.Semantics.CulturalRelics.Protection

open CnLaw.Organization

-- #2461
example (r : Removal) (approved : FactStatus) :
    removal.expected (some .provincial)
      { r with priorCentralConsent := .established, provincialApproval := approved } =
      (approved, approved) := by
  cases approved <;> rfl

example (w : Works) (r : Research) :
    protectedArea.expected .undetermined { w with specialNeed := .established, safe := .established } =
      .undetermined ∧
    research.expected .undetermined { r with
      planByExcavator := .established,
      consultedBefore := .established } = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.CulturalRelics.Protection

namespace CnLaw.Semantics.VeteransProtection.Support

open CnLaw.Organization

-- #2462
example (a b c : FactStatus) (basis : Decision → FactStatus) (d : Decision) :
    treatment.expected .undetermined a basis d = .undetermined ∧
    fileTransfer.expected .negated a b = .undetermined ∧
    fileHandling.expected .undetermined a b c = .undetermined := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.VeteransProtection.Support

namespace CnLaw.Semantics.Biosecurity.Regime

open CnLaw.Organization

-- #2467
example (cluster : FactStatus) :
    discovery.expected .negated cluster .established = (cluster, cluster) := by
  cases cluster <;> rfl

end CnLaw.Semantics.Biosecurity.Regime

namespace CnLaw.Semantics.Cybersecurity.Operations

open CnLaw.Organization

-- #2469
-- 预案不存在却记录已演练，保留冲突。
example (logs : LogEvidence) (f : Incident) :
    (layers.expected .established .established logs
      { f with plan := .negated } .established).2 = .undetermined := rfl

end CnLaw.Semantics.Cybersecurity.Operations

namespace CnLaw.Semantics.EarthquakeEmergency.Response

open CnLaw.Organization

-- #2470
example (published based : FactStatus) :
    declaration.expected .undetermined published based = .undetermined ∧
    declaration.expected .negated published based = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.EarthquakeEmergency.Response

namespace CnLaw.Semantics.AntiOrganizedCrime.Prevention

open CnLaw.Organization

-- #2473
example (a b c : FactStatus) (x : Asset) :
    management.expected (fun _ => .negated) (fun _ => .established) a b c =
      .undetermined ∧
    recovery.expected { x with defendant := .undetermined } = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.AntiOrganizedCrime.Prevention

namespace CnLaw.Semantics.Social.DisabilitySafeguards.Participation

open CnLaw.Organization

-- #2477
example (impairment : FactStatus) :
    definitionTest.expected impairment .established .established = .undetermined := rfl

end CnLaw.Semantics.Social.DisabilitySafeguards.Participation

namespace CnLaw.Semantics.PrivateEducation.Operation

open CnLaw.Organization

-- #2480
example :
    experience.expected none = .undetermined ∧
    experience.expected (some []) = .undetermined ∧
    experience.expected (some [4]) = .negated := by decide

end CnLaw.Semantics.PrivateEducation.Operation

namespace CnLaw.Semantics.NationalSecurity.Duties

open CnLaw.Organization

-- #2483
example (m : CrisisMatter) (x y : FactStatus) :
    emergencyRole.expected CnLaw.Semantics.OrganizationAuthority.npcOrgId
      (some .subprovincial) = .undetermined ∧
    warRole.expected CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId
      x y x y = .undetermined ∧
    presidentialBasis.expected CnLaw.Semantics.OrganizationAuthority.npcOrgId
      m (fun _ _ => x) = .undetermined ∧
    unifiedCommand.expected CnLaw.Semantics.OrganizationAuthority.npcOrgId x y =
      .undetermined := ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.NationalSecurity.Duties

namespace CnLaw.Semantics.AnimalHusbandry.ResourcesAndFarms

open CnLaw.Organization

-- #2489
example (useFact : BeeArticle → FactStatus) :
    beeBan.expected .undetermined useFact = .undetermined ∧
    beeBan.expected .negated useFact = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.AnimalHusbandry.ResourcesAndFarms

namespace CnLaw.Semantics.Economic.PostalServices.Access

open CnLaw.Organization

-- #2491
example (a b c d : FactStatus) :
    withdrawal.expected .undetermined a b c d = .undetermined ∧
    filing.expected none a b .established .established = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.PostalServices.Access

namespace CnLaw.Semantics.AgriProductQuality.SafetyControls

open CnLaw.Organization

-- #2494
example (a b c d e : FactStatus) :
    (productionTest.expected (some .service) a b c d e).1 = .undetermined ∧
    (productionTest.expected (some .household) a b c d e).1 = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.AgriProductQuality.SafetyControls

namespace CnLaw.Semantics.CompulsoryEducation.SchoolManagement

open CnLaw.Organization

-- #2495
example (a b : FactStatus) :
    textbookUse.expected .established a .established b = (a.not, b.not) := by
  cases a <;> cases b <;> rfl

end CnLaw.Semantics.CompulsoryEducation.SchoolManagement

namespace CnLaw.Semantics.Ports.PlanningOperation

open CnLaw.Organization

-- #2498
example (i w r : FactStatus) :
    followUp.expected .undetermined i w r = .undetermined := rfl

end CnLaw.Semantics.Ports.PlanningOperation

namespace CnLaw.Semantics.StateSecrets.Control

open CnLaw.Organization

-- #2500
example (a b c : FactStatus) :
    referral.expected .established .undetermined a b c = .undetermined ∧
    unclear.expected .secret .undetermined a .established .established .established
      (some 10) (some 10) = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.StateSecrets.Control

namespace CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies

open CnLaw.Organization

-- #2508
example (lawful needed : FactStatus) :
    inquiry.expected lawful needed .negated .negated = .undetermined ∧
    inquiry.expected lawful needed .undetermined .negated = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.Economic.ForeignTrade.ControlsAndRemedies

namespace CnLaw.Semantics.Social.AccessibilityConstruction.FacilitiesAndInformation

open CnLaw.Organization

-- #2511
example (a b : FactStatus) :
    plan.expected (fun _ => .established) .negated .established .negated
      .undetermined a b = (.established, .undetermined) ∧
    ownerCooperation.expected .undetermined .established (fun _ => .established) a b =
      .undetermined ∧
    response.expected .undetermined (fun _ => .established) a b =
      (.established, .undetermined) ∧
    medicine.expected .negated (fun _ => a) (fun _ => b) = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

example (n : FactStatus) :
    allocation.expected ⟨fun _ => .negated, .negated, .established, n⟩ =
      (.negated, .undetermined) ∧
    allocation.expected ⟨fun _ => .negated, .negated, .negated, .negated⟩ =
      (.negated, .undetermined) ∧
    allocation.expected ⟨fun _ => .negated, .negated, .undetermined, n⟩ =
      (.negated, .undetermined) := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Social.AccessibilityConstruction.FacilitiesAndInformation

namespace CnLaw.Semantics.TCM.Practice

open CnLaw.Organization

-- #2513
example (a b c : FactStatus) :
    reprocessing.expected .established .established a = a ∧
    reprocessing.expected .negated a b = .undetermined ∧
    inHouse.expected .undetermined a b c = .undetermined ∧
    filingDuty.expected .negated a = .undetermined ∧
    selection.expected .undetermined a b = .undetermined := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.TCM.Practice

namespace CnLaw.Semantics.CoalLaw.ProductionTrade

open CnLaw.Organization

-- #2515
example (a b : FactStatus) (x : LandUse) (d : Delivery) :
    posting.expected .undetermined a b = .undetermined ∧
    land.expected { x with constructionUse := .undetermined } = .undetermined ∧
    prohibited.expected (fun _ => .negated) (fun _ => a) = .undetermined ∧
    quality.expected { d with supplier := fun _ => .negated } = .undetermined := ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.CoalLaw.ProductionTrade

namespace CnLaw.Semantics.SciencePopularization

open CnLaw.Organization

-- #2518
example (listed : FactStatus) :
    budget.expected (fun _ => .negated) listed = .undetermined ∧
    budget.expected (fun _ => .undetermined) listed = .undetermined := ⟨rfl, rfl⟩

end CnLaw.Semantics.SciencePopularization

namespace CnLaw.Semantics.Archives.Administration

open CnLaw.Organization

-- #2521
-- 出售国有档案复制件时，主体资格未确认不能据此认定禁止出售。
example (actor purpose national provincial : FactStatus) (h : actor ≠ .established) :
    copySale.expected actor purpose national provincial = .undetermined := by
  simp [copySale, h]

end CnLaw.Semantics.Archives.Administration

namespace CnLaw.Semantics.Waterways.Protection

open CnLaw.Organization

-- #2524
-- 建设活动成立时，禁令判断仍取决于是否危及航道安全。
example (risk : FactStatus) : danger.expected .established risk = risk := by
  cases risk <;> decide

end CnLaw.Semantics.Waterways.Protection

namespace CnLaw.Semantics.Meteorology.Services

open CnLaw.Organization

-- #2525
-- 国家基本气象站本身即可满足条例规定的中央审批站类条件。
example (reference background : FactStatus) :
    regulationCentral.expected reference .established background = .established := by
  cases reference <;> cases background <;> decide

-- 两类主管部门所属台站的身份均未证实时，内部专项授权保持未定。
example (national provincial specific ownSystem : FactStatus)
    (h : national.or provincial ≠ .established) :
    specialist.expected national provincial specific ownSystem = .undetermined := by
  simp [specialist, h]

end CnLaw.Semantics.Meteorology.Services

namespace CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice

open CnLaw.Organization

-- #2528
-- 婚检后符合病期要件时，医师已提出意见只排除漏提，不消灭暂缓义务。
example (disorder advised : FactStatus) :
    deferral.expected .established .established disorder advised =
      (.established, advised.not) := by
  cases disorder <;> cases advised <;> decide

end CnLaw.Semantics.Social.MaternalInfantHealth.MedicalAdvice

namespace CnLaw.Semantics.CopyrightOwnership

open CnLaw.Organization

-- #2535
example (kinds : OriginalKind → FactStatus) (byAuthor unpublished exhibits : FactStatus)
    (h : exhibits ≠ .established) :
    publicationDefence.expected kinds byAuthor unpublished exhibits = .undetermined := by
  simp [publicationDefence, h]

-- 已识别的一般职务作品，期间不能判定时保留未知。
example (w : CnLaw.Semantics.EmploymentWork.Work)
    (h : CnLaw.Semantics.EmploymentWork.rights w = .authorWithUnitPriority)
    (r : CnLaw.TimePeriod.TimeUnknownReason) (same consent : FactStatus) :
    sameModeBar.expected (some w) (.unknown r) same consent = .undetermined := by
  simp [sameModeBar, h]

end CnLaw.Semantics.CopyrightOwnership

namespace CnLaw.Semantics.Economic.AssetAppraisal.Practice

open CnLaw.Organization

-- #2536
-- 分开核对评估专业人员签署和评估机构出具的主体条件。
example (person signed handled : FactStatus) (r : Report) (h : person ≠ .established) :
    unhandled.expected person signed handled = .undetermined ∧
    improperSignature.expected person signed r = .undetermined := by
  simp [unhandled, improperSignature, h]

example (agency issued : FactStatus) (r : Report) (h : agency ≠ .established) :
    improperIssue.expected agency issued r = .undetermined := by
  simp [improperIssue, h]

end CnLaw.Semantics.Economic.AssetAppraisal.Practice

namespace CnLaw.Semantics.LaborArbitration.MediationAccess

open CnLaw.Organization

-- #2537
-- 没有指定期限却确认逾期未提供，证据冲突使后果待核。
example (related controlled unable : FactStatus) :
    (tribunalEvidence.expected related controlled unable .negated .established).2 =
      .undetermined := by rfl

end CnLaw.Semantics.LaborArbitration.MediationAccess

namespace CnLaw.Semantics.Administrative.Degree.GrantingProcedure

open CnLaw.Organization

-- #2539
example (members yes : Nat) (h : members = 0 ∨ members < yes) :
    defenseVote.expected members yes = .undetermined := by
  simp [defenseVote, h]

end CnLaw.Semantics.Administrative.Degree.GrantingProcedure

namespace CnLaw.Semantics.ProcuratorOffice.SelectionAndRecusal

open CnLaw.Organization

-- #2543
-- 年限缺证与确定不足五年分列。
example : fiveYears.expected none = .undetermined ∧
    fiveYears.expected (some 4) = .negated := by decide

end CnLaw.Semantics.ProcuratorOffice.SelectionAndRecusal

namespace CnLaw.Semantics.Desertification.Project

open CnLaw.Organization

-- #2550
example (publicBenefit competent : FactStatus) (provided : Service → FactStatus)
    (h : publicBenefit.and competent ≠ .established) :
    support.expected publicBenefit competent provided = .undetermined := by
  simp [support, h]

end CnLaw.Semantics.Desertification.Project

namespace CnLaw.Semantics.IslandProtection.PlanningAndWorks

open CnLaw.Organization

-- #2551
-- 排除改变岸线时，填海连岛仍是独立的限制事由。
example (link : FactStatus) : strictRestriction.expected .negated link = link := by
  cases link <;> decide

end CnLaw.Semantics.IslandProtection.PlanningAndWorks

namespace CnLaw.Semantics.ReturnedOverseasChinese.Safeguards

open CnLaw.Organization

-- #2555
-- 归侨的私有房屋仍需核对是否在境内。
example (domestic : FactStatus) :
    ownership.expected ⟨.established, .negated⟩ .established domestic = domestic := by
  cases domestic <;> decide

end CnLaw.Semantics.ReturnedOverseasChinese.Safeguards

namespace CnLaw.Semantics.HeroesMartyrs.MemorialAndRemedies

open CnLaw.Organization

-- #2562
example (relative : FactStatus) (injury : Interest → FactStatus)
    (h : relative ≠ .established) :
    familySuit.expected relative injury = .undetermined := by
  simp [familySuit, h]

-- 无近亲属与已有近亲属起诉记录矛盾，不能确定顺位。
example : priority.expected .negated .established = .undetermined := by decide

end CnLaw.Semantics.HeroesMartyrs.MemorialAndRemedies

namespace CnLaw.Semantics.Administrative.PoliceRank.Progression

open CnLaw.Organization

-- #2567
-- 处正职现衔低于选升起点时不判，达到起点但拟升衔越过本职上限时则否定。
example (evidence : Basis → FactStatus) :
    selection.expected .«处正» .«二级警督» .«一级警督» evidence = .undetermined ∧
    selection.expected .«处正» .«一级警督» .«二级警监» evidence = .negated :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.PoliceRank.Progression

namespace CnLaw.Semantics.EmergencyResponse.Measures

open CnLaw.Organization

-- #2584
-- 已发布且已宣布时，区分未知级别与已知不属于本组的级别。
example :
    ordinary.expected ⟨.established, .established, .established, none⟩ = .undetermined ∧
    ordinary.expected ⟨.established, .established, .established, some .one⟩ = .negated ∧
    heightened.expected ⟨.established, .established, .established, some .three⟩ = .negated := by
  decide

end CnLaw.Semantics.EmergencyResponse.Measures

namespace CnLaw.Semantics.WorkplaceSafety.HazardResponse

open CnLaw.Organization

-- #2588
-- 各条监督或报告义务均须先核适用主体，复工另查此前是否适用暂停措施。
example (subject a b c : FactStatus) (h : subject ≠ .established) :
    internalReport.expected subject a b = .undetermined ∧
    escalation.expected subject a b c = .undetermined ∧
    orders.expected subject a b = .undetermined := by
  simp [internalReport, escalation, orders, h]

example (covered removed approved : FactStatus) (h : covered ≠ .established) :
    resumption.expected covered removed approved = .undetermined := by
  simp [resumption, h]

end CnLaw.Semantics.WorkplaceSafety.HazardResponse

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge

open CnLaw.Organization

-- #2591
example : improperHandling.expected .negated .undetermined = .negated := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxDischarge

namespace CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling

open CnLaw.Organization

-- #2592
-- 已确认境内取得并自用，排气量缺证与恰为 150 毫升分开处理。
example : motorcycle.expected .established .established none = .undetermined ∧
    motorcycle.expected .established .established (some (150, 1)) = .negated := by decide

example : repeatBar.expected .negated .undetermined = .negated := rfl

end CnLaw.Semantics.Economic.Taxation.VehicleAcquisitionFiling

namespace CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming

open CnLaw.Organization

-- #2594
-- 已随增值税同时扣缴时，该项没有缺口，消费税事实不影响判断。
example (consumption withConsumption : FactStatus) :
    (withholding.expected .established consumption .established withConsumption).vatGap =
      .negated := by rfl

example (x : PairEvidence) (a b : Nat) (h : a ≠ b) :
    timing.expected
      { x with principalAccrual := some a, localAccrual := some b, paidTogether := .undetermined } =
      .negated := by
  simp [timing, h, FactStatus.and]

end CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming

namespace CnLaw.Semantics.Administrative.UrbanRealEstate.DevelopmentTransfer

open CnLaw.Organization

-- #2618
example (granted recovered : FactStatus) (f : Transfer) (h : granted ≠ .established) :
    bars granted recovered f = (.undetermined, recovered) := by
  simp [bars, h]

example (allocated auction paid : FactStatus) (h : allocated ≠ .established) :
    priorityStep allocated auction paid = .undetermined := by
  simp [priorityStep, h]

end CnLaw.Semantics.Administrative.UrbanRealEstate.DevelopmentTransfer

namespace CnLaw.Semantics.Arbitration.ForeignReview

open CnLaw.Organization

-- #2620
-- 组庭当日的记录缺少日内先后，不能直接据此认定备案逾期。
example (s : CnLaw.TimePeriod.Ymd) (cal : CnLaw.TimePeriod.DaySchedule)
    (a : FactStatus) (p : Particular → FactStatus) :
    filing.expected s cal s a p = .undetermined := by
  cases h : filingEnd.expected s cal <;> simp [filing, h]

end CnLaw.Semantics.Arbitration.ForeignReview

namespace CnLaw.Semantics.NationalFlag.Display

open CnLaw.Organization

-- #2623
example (simultaneous : FactStatus) (atPlace : Position → FactStatus)
    (h : simultaneous ≠ .established) :
    placement.expected simultaneous atPlace = .undetermined := by
  cases simultaneous <;> first | rfl | exact (h rfl).elim

end CnLaw.Semantics.NationalFlag.Display

namespace CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices

open CnLaw.Organization

-- #2631
-- 地方政府层级过低与层级未知、机关类别不符分别核对。
example :
    countyScope ⟨.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType,
      some .belowCounty⟩ = .negated ∧
    countyScope ⟨.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localGovernmentType,
      none⟩ = .undetermined ∧
    countyScope ⟨.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localCongressType,
      none⟩ = .undetermined := by decide

example (organize guide : Participation → FactStatus) :
    participation.expected
      ⟨.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId, none⟩
      organize guide = .undetermined := by rfl

end CnLaw.Semantics.Constitutional.EthnicUnity.CommunityServices

namespace CnLaw.Semantics.EnergySaving.Management

open CnLaw.Organization

-- #2632
-- 须审且未发现程序违规或审查不通过时，是否已建成都不触发这两项禁令。
example (built : FactStatus) :
    review.expected .established .negated .negated built = (.negated, .negated) := by
  cases built <;> decide

example (built : FactStatus) :
    review.expected .negated .established .negated built = (.undetermined, .undetermined) := rfl

end CnLaw.Semantics.EnergySaving.Management

namespace CnLaw.Semantics.Ecology.LandManagement.PenaltyTriggers

open CnLaw.Organization

-- #2884
-- 构成犯罪待核不能覆盖主体或行为已排除的结论。
example (a b c : FactStatus) :
    article80.expected .negated .negated .undetermined = ⟨.negated, .negated⟩ ∧
    article84.expected .negated a b c .undetermined = ⟨.negated, .negated⟩ := ⟨rfl, rfl⟩

end CnLaw.Semantics.Ecology.LandManagement.PenaltyTriggers
