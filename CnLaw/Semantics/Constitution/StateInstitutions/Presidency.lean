import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第79至84条。第79条分别规定选举资格和任期；第80条所列行为须有相应机关的决定。 -/
namespace CnLaw.Semantics.Constitution.Presidency

/-! ## 已核对法源 -/

@[legal_source] def eligibilityBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"2"⟩
  quotation := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。"

@[legal_source] def termCeilingBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同。"

@[legal_source] def source2018Art80p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨80,0⟩,"1"⟩
  quotation := "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令。"

@[legal_source] def source2018Art81p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨81,0⟩,"1"⟩
  quotation := "中华人民共和国主席代表中华人民共和国，进行国事活动，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。"

@[legal_source] def source2018Art82p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨82,0⟩,"1"⟩
  quotation := "中华人民共和国副主席协助主席工作。"

@[legal_source] def source2018Art82p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨82,0⟩,"2"⟩
  quotation := "中华人民共和国副主席受主席的委托，可以代行主席的部分职权。"

@[legal_source] def source2018Art83p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨83,0⟩,"1"⟩
  quotation := "中华人民共和国主席、副主席行使职权到下届全国人民代表大会选出的主席、副主席就职为止。"

@[legal_source] def source2018Art84p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"1"⟩
  quotation := "中华人民共和国主席缺位的时候，由副主席继任主席的职位。"

@[legal_source] def source2018Art84p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"2"⟩
  quotation := "中华人民共和国副主席缺位的时候，由全国人民代表大会补选。"

@[legal_source] def source2018Art84p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨84,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。"

@[legal_source] def source1982Art79p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"

@[legal_source] def source2004Art79p3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

/-! ## 形式化模型 -/

@[legal_model] def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

@[legal_model] def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]

/-- 这里只核对所引版本第79条第三款明定的连续任职届数；某版未列上限，仍须另查个案资格。 -/
@[legal_model] inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
@[legal_model] def consecutiveCeiling : Edition → Option Nat
  | .enacted1982 | .amended2004 => some 2
  | .amended2018 => none

@[legal_model] def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

abbrev sameTerm := StandingCommitteeTerm.sameTerm

@[legal_model] inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- 证据须针对该行为及其对象，并证明有权机关作出了适用的决定。第80条列出决定机关，具体事项上的权限须另查依据。 -/
@[legal_model] def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)
@[legal_model] inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- 第81条的代表身份、外国相对方及协定重要性均须针对具体对象核定，决定也须适用于该行为。 -/
@[legal_model] def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]

/-- 第82条区分协助主席工作与受委托代行主席的部分职权。 -/
@[legal_model] def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president

@[legal_model] def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]

/-- 第83条以新一届全国人大选出的主席、副主席就职作为上一届继续行使职权的终点。 -/
@[legal_model] def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not

@[legal_model] inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- 第84条临时代行主席职位者为全国人大常委会委员长；末项输入指主席、副主席均缺位时的补选。 -/
@[legal_model] def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]

/-! ## 各款解释与模型绑定 -/

@[legal_model] def eligibilityBinding : CnLaw.LegalModel (Bound) :=
  ⟨{ source := eligibilityBindingSource, methods := [.literal]
     conclusion := "年满四十五周岁，包含四十五周岁。"
     scopeNote := "仅年龄门槛，其他资格须独立判断。" },
   minimumAge⟩

@[legal_model] def presidentEligibilityModelBinding : CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := eligibilityBindingSource, methods := [.literal]
     conclusion := "中国公民、有选举权和被选举权、年满四十五周岁四项合取。"
     scopeNote := "实际公民身份、选举权、被选举权和年龄均须认定。" },
   candidate⟩

@[legal_model] def termCeilingBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "2018年本款未明列连续任职届数上限。"
     scopeNote := "不等于无条件可以连任，也不删除每届任期。" },
   consecutiveCeiling .amended2018⟩

@[legal_model] def presidentTermLimitModelBinding : CnLaw.LegalModel (Edition → Nat → Option Bool) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "各版明示连续任职限制分别适用；2018年本款未明列上限。"
     scopeNote := "仅所列版本与条文，不判断实际任职资格。"
     supporting := [⟨source1982Art79p3,.relatedProvision,"1982年明定两届。"⟩,⟨source2004Art79p3,.relatedProvision,"2004年保留两届。"⟩] },
   satisfiesExpressCeiling⟩

@[legal_model] def presidentialTermCorrespondenceModelBinding : CnLaw.LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := termCeilingBindingSource, methods := [.literal]
     conclusion := "主席和副主席的每届任期同全国人大每届任期相同。"
     scopeNote := "任期相等，不推定实际起止。" },
   StandingCommitteeTerm.sameTerm⟩

@[legal_model] def originalPresidentTermBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := source1982Art79p3, methods := [.literal]
     conclusion := "1982年连续任职不得超过两届。"
     scopeNote := "仅1982年正文上限。" },
   consecutiveCeiling .enacted1982⟩

@[legal_model] def historicPresidentTermBinding : CnLaw.LegalModel (Option Nat) :=
  ⟨{ source := source2004Art79p3, methods := [.literal]
     conclusion := "2004年连续任职不得超过两届。"
     scopeNote := "仅2004年正文上限。" },
   consecutiveCeiling .amended2004⟩

@[legal_model] def presidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → Act → OrgId → (OrgId → Act → FactStatus) → FactStatus) :=
  ⟨{ source := source2018Art80p1, methods := [.literal]
     conclusion := "主席根据全国人大或常委会的适用决定实施明列行为。"
     scopeNote := "列出决定机关不等于两机关均有各项决定权；须核对具体事项。"
     externalFacts := ["针对行为及对象的适用决定。"] },
   exercise⟩

@[legal_model] def foreignPresidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → ForeignAct → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art81p1, methods := [.literal]
     conclusion := "代表、国事活动和接受使节与须常委会决定的派遣召回、条约协定事项分列。"
     scopeNote := "全权代表、外国缔约方、协定重要性和决定须针对具体对象认定。" },
   foreignPower⟩

@[legal_model] def viceAssistanceModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → Bool) :=
  ⟨{ source := source2018Art82p1, methods := [.literal]
     conclusion := "副主席协助主席工作。"
     scopeNote := "协助并非自动代行职权。" },
   assistsPresident⟩

@[legal_model] def delegatedPresidentPowerModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art82p2, methods := [.literal]
     conclusion := "副主席受主席委托可代行部分职权。"
     scopeNote := "委托及范围须另有证据。" },
   entrustedExercise⟩

@[legal_model] def presidentContinuanceModelBinding : CnLaw.LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := source2018Art83p1, methods := [.literal]
     conclusion := "下届人大选出的主席、副主席就职为继续行权终点。"
     scopeNote := "继任者选出且就职须核定。" },
   continuesUntilInauguration⟩

@[legal_model] def presidentialVacancyModelBinding : CnLaw.LegalModel (VacancyStep → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art84p1, methods := [.literal]
     conclusion := "区分主席缺位、副主席缺位与两者缺位时的继任、补选、暂时代理。"
     scopeNote := "具体缺位与补选是否已完成为外部事实。"
     supporting := [⟨source2018Art84p2,.relatedProvision,"副主席缺位。"⟩,⟨source2018Art84p3,.relatedProvision,"两者均缺位及暂时代理。"⟩] },
   vacancyStep⟩

/-! ## 模型回归 -/
example : candidate .established .established .established (some 45) = .established := by decide
example : candidate .established .negated .established (some 45) = .negated := by decide
example : consecutiveCeiling .amended2018 = none := by decide

end CnLaw.Semantics.Constitution.Presidency
