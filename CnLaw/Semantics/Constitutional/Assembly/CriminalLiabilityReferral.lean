import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第二十九条：刑事责任的转致规定

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第二十九条：

举行集会、游行、示威，有犯罪行为的，依照刑法有关规定追究刑事责任。

携带武器、管制刀具或者爆炸物的，依照刑法有关规定追究刑事责任。

未依照本法规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。

包围、冲击国家机关，致使国家机关的公务活动或者国事活动不能正常进行的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。

占领公共场所、拦截车辆行人或者聚众堵塞交通，严重破坏公共场所秩序、交通秩序的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。

本模块分款核验第29条：
- 第1款：举行集会、游行、示威 ∧ 有犯罪行为 ∧ 依照刑法有关规定追究刑事责任 → 第1款要求成立。
- 第2款：携带武器、管制刀具或者爆炸物 ∧ 依照刑法有关规定追究刑事责任 → 第2款要求成立。
- 第3款：未申请或申请未获许可或未按许可起止时间、地点、路线进行 ∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第3款要求成立。
- 第4款：包围、冲击国家机关 ∧ 致使公务或国事活动不能正常进行 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第4款要求成立。
- 第5款：占领公共场所、拦截车辆行人或者聚众堵塞交通 ∧ 严重破坏公共场所秩序或交通秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任 → 第5款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 29, "1"⟩
  quotation := "举行集会、游行、示威，有犯罪行为的，依照刑法有关规定追究刑事责任。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 29, "2"⟩
  quotation := "携带武器、管制刀具或者爆炸物的，依照刑法有关规定追究刑事责任。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 29, "3"⟩
  quotation := "未依照本法规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 29, "4"⟩
  quotation := "包围、冲击国家机关，致使国家机关的公务活动或者国事活动不能正常进行的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。"

@[legal_source] def paragraph5Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 29, "5"⟩
  quotation := "占领公共场所、拦截车辆行人或者聚众堵塞交通，严重破坏公共场所秩序、交通秩序的，对集会、游行、示威的负责人和直接责任人员依照刑法有关规定追究刑事责任。"

@[legal_model] structure HoldingWithCrimeFacts where
  /-- 举行集会、游行、示威，有犯罪行为。 -/
  holdingAssemblyWithCriminalAct : FactStatus
  /-- 依照刑法有关规定追究刑事责任。 -/
  criminalLiabilityPursuedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29HoldingWithCrime :
    LegalModel (HoldingWithCrimeFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "举行集会、游行、示威有犯罪行为 ∧ 依照刑法有关规定追究刑事责任的，第29条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第1款两要件：犯罪行为与依照刑法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["举行集会、游行、示威是否有犯罪行为，是否依照刑法有关规定追究刑事责任。"] },
   fun f =>
     f.holdingAssemblyWithCriminalAct.and f.criminalLiabilityPursuedPerCriminalLaw⟩

theorem art29_holding_with_crime_iff (f : HoldingWithCrimeFacts) :
    art29HoldingWithCrime.expected f = .established ↔
      (f.holdingAssemblyWithCriminalAct = .established ∧
        f.criminalLiabilityPursuedPerCriminalLaw = .established) := by
  unfold art29HoldingWithCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art29_holding_with_crime_negated_iff (f : HoldingWithCrimeFacts) :
    art29HoldingWithCrime.expected f = .negated ↔
      (f.holdingAssemblyWithCriminalAct = .negated ∨
        f.criminalLiabilityPursuedPerCriminalLaw = .negated) := by
  unfold art29HoldingWithCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_holding_with_crime_edges :
    art29HoldingWithCrime.expected ⟨.established, .established⟩ = .established ∧
    art29HoldingWithCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art29HoldingWithCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art29HoldingWithCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CarryingWeaponsFacts where
  /-- 携带武器、管制刀具或者爆炸物。 -/
  carriesWeaponControlledKnifeOrExplosive : FactStatus
  /-- 依照刑法有关规定追究刑事责任。 -/
  criminalLiabilityPursuedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29CarryingWeapons :
    LegalModel (CarryingWeaponsFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "携带武器、管制刀具或者爆炸物 ∧ 依照刑法有关规定追究刑事责任的，第29条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第29条第2款两要件：携带武器、管制刀具或爆炸物及追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否携带武器、管制刀具或者爆炸物，是否依照刑法有关规定追究刑事责任。"] },
   fun f =>
     f.carriesWeaponControlledKnifeOrExplosive.and
       f.criminalLiabilityPursuedPerCriminalLaw⟩

theorem art29_carrying_weapons_iff (f : CarryingWeaponsFacts) :
    art29CarryingWeapons.expected f = .established ↔
      (f.carriesWeaponControlledKnifeOrExplosive = .established ∧
        f.criminalLiabilityPursuedPerCriminalLaw = .established) := by
  unfold art29CarryingWeapons
  simp only [FactStatus.and_eq_established_iff]

theorem art29_carrying_weapons_negated_iff (f : CarryingWeaponsFacts) :
    art29CarryingWeapons.expected f = .negated ↔
      (f.carriesWeaponControlledKnifeOrExplosive = .negated ∨
        f.criminalLiabilityPursuedPerCriminalLaw = .negated) := by
  unfold art29CarryingWeapons
  simp only [FactStatus.and_eq_negated_iff]

theorem art29_carrying_weapons_edges :
    art29CarryingWeapons.expected ⟨.established, .established⟩ = .established ∧
    art29CarryingWeapons.expected ⟨.negated, .established⟩ = .negated ∧
    art29CarryingWeapons.expected ⟨.established, .negated⟩ = .negated ∧
    art29CarryingWeapons.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure UnauthorisedOrDeviatingConductFacts where
  /-- 未申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行。 -/
  unauthorisedOrDeviatingConduct : FactStatus
  /-- 拒不服从解散命令。 -/
  refusesDissentOrder : FactStatus
  /-- 严重破坏社会秩序。 -/
  seriouslyDisruptsSocialOrder : FactStatus
  /-- 对负责人和直接责任人员依照刑法有关规定追究刑事责任。 -/
  responsiblePersonsProsecutedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29UnauthorisedOrDeviatingConduct :
    LegalModel (UnauthorisedOrDeviatingConductFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "未申请或申请未获许可或未按许可起止时间、地点、路线进行 ∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任的，第29条第3款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第29条第3款四要件：未申请或偏离许可、拒不服从解散命令、严重破坏社会秩序及追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未申请或者申请未获许可，或者未按许可起止时间、地点、路线进行，是否拒不服从解散命令，是否严重破坏社会秩序，是否对负责人和直接责任人员追究刑事责任。"] },
   fun f =>
     ((f.unauthorisedOrDeviatingConduct.and f.refusesDissentOrder).and
        f.seriouslyDisruptsSocialOrder).and
        f.responsiblePersonsProsecutedPerCriminalLaw⟩

theorem art29_unauthorised_or_deviating_conduct_iff
    (f : UnauthorisedOrDeviatingConductFacts) :
    art29UnauthorisedOrDeviatingConduct.expected f = .established ↔
      (f.unauthorisedOrDeviatingConduct = .established ∧
        f.refusesDissentOrder = .established ∧
        f.seriouslyDisruptsSocialOrder = .established ∧
        f.responsiblePersonsProsecutedPerCriminalLaw = .established) := by
  unfold art29UnauthorisedOrDeviatingConduct
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_unauthorised_or_deviating_conduct_negated_iff
    (f : UnauthorisedOrDeviatingConductFacts) :
    art29UnauthorisedOrDeviatingConduct.expected f = .negated ↔
      (f.unauthorisedOrDeviatingConduct = .negated ∨
        f.refusesDissentOrder = .negated ∨
        f.seriouslyDisruptsSocialOrder = .negated ∨
        f.responsiblePersonsProsecutedPerCriminalLaw = .negated) := by
  unfold art29UnauthorisedOrDeviatingConduct
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_unauthorised_or_deviating_conduct_edges :
    art29UnauthorisedOrDeviatingConduct.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art29UnauthorisedOrDeviatingConduct.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art29UnauthorisedOrDeviatingConduct.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art29UnauthorisedOrDeviatingConduct.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art29UnauthorisedOrDeviatingConduct.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art29UnauthorisedOrDeviatingConduct.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SurroundingOrAttackingOrgansFacts where
  /-- 包围、冲击国家机关。 -/
  surroundsOrAttacksStateOrgans : FactStatus
  /-- 致使国家机关的公务活动或者国事活动不能正常进行。 -/
  preventsNormalOfficialOrStateActivities : FactStatus
  /-- 对负责人和直接责任人员依照刑法有关规定追究刑事责任。 -/
  responsiblePersonsProsecutedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29SurroundingOrAttackingOrgans :
    LegalModel (SurroundingOrAttackingOrgansFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "包围、冲击国家机关 ∧ 致使公务活动或者国事活动不能正常进行 ∧ 对负责人和直接责任人员依照刑法追究刑事责任的，第29条第4款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第29条第4款三要件：包围冲击国家机关、致使活动不能正常进行及追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否包围、冲击国家机关，是否致使国家机关的公务活动或者国事活动不能正常进行，是否对负责人和直接责任人员追究刑事责任。"] },
   fun f =>
     (f.surroundsOrAttacksStateOrgans.and
        f.preventsNormalOfficialOrStateActivities).and
        f.responsiblePersonsProsecutedPerCriminalLaw⟩

theorem art29_surrounding_or_attacking_organs_iff
    (f : SurroundingOrAttackingOrgansFacts) :
    art29SurroundingOrAttackingOrgans.expected f = .established ↔
      (f.surroundsOrAttacksStateOrgans = .established ∧
        f.preventsNormalOfficialOrStateActivities = .established ∧
        f.responsiblePersonsProsecutedPerCriminalLaw = .established) := by
  unfold art29SurroundingOrAttackingOrgans
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_surrounding_or_attacking_organs_negated_iff
    (f : SurroundingOrAttackingOrgansFacts) :
    art29SurroundingOrAttackingOrgans.expected f = .negated ↔
      (f.surroundsOrAttacksStateOrgans = .negated ∨
        f.preventsNormalOfficialOrStateActivities = .negated ∨
        f.responsiblePersonsProsecutedPerCriminalLaw = .negated) := by
  unfold art29SurroundingOrAttackingOrgans
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_surrounding_or_attacking_organs_edges :
    art29SurroundingOrAttackingOrgans.expected ⟨.established, .established, .established⟩ = .established ∧
    art29SurroundingOrAttackingOrgans.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art29SurroundingOrAttackingOrgans.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art29SurroundingOrAttackingOrgans.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29SurroundingOrAttackingOrgans.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure OccupyingPlacesOrBlockingTrafficFacts where
  /-- 占领公共场所、拦截车辆行人或者聚众堵塞交通。 -/
  occupiesPlacesInterceptsVehiclesOrBlocksTraffic : FactStatus
  /-- 严重破坏公共场所秩序、交通秩序。 -/
  seriouslyDisruptsPublicPlaceOrTrafficOrder : FactStatus
  /-- 对负责人和直接责任人员依照刑法有关规定追究刑事责任。 -/
  responsiblePersonsProsecutedPerCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29OccupyingPlacesOrBlockingTraffic :
    LegalModel (OccupyingPlacesOrBlockingTrafficFacts → FactStatus) :=
  ⟨{ source := paragraph5Text, methods := [.literal]
     conclusion := "占领公共场所、拦截车辆行人或者聚众堵塞交通 ∧ 严重破坏公共场所秩序或交通秩序 ∧ 对负责人和直接责任人员依照刑法追究刑事责任的，第29条第5款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第29条第5款三要件：占领公共场所拦截车辆或聚众堵塞交通、严重破坏秩序及追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否占领公共场所、拦截车辆行人或者聚众堵塞交通，是否严重破坏公共场所秩序、交通秩序，是否对负责人和直接责任人员追究刑事责任。"] },
   fun f =>
     (f.occupiesPlacesInterceptsVehiclesOrBlocksTraffic.and
        f.seriouslyDisruptsPublicPlaceOrTrafficOrder).and
        f.responsiblePersonsProsecutedPerCriminalLaw⟩

theorem art29_occupying_places_or_blocking_traffic_iff
    (f : OccupyingPlacesOrBlockingTrafficFacts) :
    art29OccupyingPlacesOrBlockingTraffic.expected f = .established ↔
      (f.occupiesPlacesInterceptsVehiclesOrBlocksTraffic = .established ∧
        f.seriouslyDisruptsPublicPlaceOrTrafficOrder = .established ∧
        f.responsiblePersonsProsecutedPerCriminalLaw = .established) := by
  unfold art29OccupyingPlacesOrBlockingTraffic
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art29_occupying_places_or_blocking_traffic_negated_iff
    (f : OccupyingPlacesOrBlockingTrafficFacts) :
    art29OccupyingPlacesOrBlockingTraffic.expected f = .negated ↔
      (f.occupiesPlacesInterceptsVehiclesOrBlocksTraffic = .negated ∨
        f.seriouslyDisruptsPublicPlaceOrTrafficOrder = .negated ∨
        f.responsiblePersonsProsecutedPerCriminalLaw = .negated) := by
  unfold art29OccupyingPlacesOrBlockingTraffic
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art29_occupying_places_or_blocking_traffic_edges :
    art29OccupyingPlacesOrBlockingTraffic.expected ⟨.established, .established, .established⟩ = .established ∧
    art29OccupyingPlacesOrBlockingTraffic.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art29OccupyingPlacesOrBlockingTraffic.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art29OccupyingPlacesOrBlockingTraffic.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art29OccupyingPlacesOrBlockingTraffic.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art29HoldingWithCrime.reading.source.provision.article.base,
        art29HoldingWithCrime.reading.source.provision.paragraph),
     (art29CarryingWeapons.reading.source.provision.article.base,
        art29CarryingWeapons.reading.source.provision.paragraph),
     (art29UnauthorisedOrDeviatingConduct.reading.source.provision.article.base,
        art29UnauthorisedOrDeviatingConduct.reading.source.provision.paragraph),
     (art29SurroundingOrAttackingOrgans.reading.source.provision.article.base,
        art29SurroundingOrAttackingOrgans.reading.source.provision.paragraph),
     (art29OccupyingPlacesOrBlockingTraffic.reading.source.provision.article.base,
        art29OccupyingPlacesOrBlockingTraffic.reading.source.provision.paragraph)] =
      [(29, "1"), (29, "2"), (29, "3"), (29, "4"), (29, "5")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.CriminalLiabilityReferral
