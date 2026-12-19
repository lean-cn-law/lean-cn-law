import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第1至15条 · 总则、条件、义务与权利

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第16至84、91、92、94、97至110条专题不触碰；
本专题接续其未覆盖的第1至15条。第12条引文为镜像
四句拼接、各句均为镜像子串；第13、14、15条引文
止于镜像冒号，列举项据镜像条件字段逐项独立入参、
不补造项文，并在各模型范围说明披露收窄。

本专题只核上述十五条：第1条立法目的与依据；第2条
公务员定义与地位；第3条适用范围与另有规定；第4条
指导原则；第5条管理原则；第6条监督约束与激励保障
并重；第7条任用原则；第8条分类管理；第9条宪法
宣誓；第10条依法履职受法律保护；第11条经费保障；
第12条主管部门职责；第13条应当具备的条件；第14条
应当履行的义务；第15条享有的权利。并列主体、对象
与处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
或者关系不建模为同时必然发生，可以系裁量许可、
不建模为必然。结论字段依次为第一至第四项义务、
权利、许可、禁止或者触发状态，未设该项者记为
否定；否定只表示本条该项未触发，不表示其他条文
无相应义务或者权利，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.GeneralDutiesRights
open CnLaw CnLaw.Organization

/-- 总则、条件、义务与权利结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure GeneralDutiesRightsOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 1, "1"⟩, "为了规范公务员的管理，保障公务员的合法权益，加强对公务员的监督，促进公务员正确履职尽责，建设信念坚定、为民服务、勤政务实、敢于担当、清正廉洁的高素质专业化公务员队伍，根据宪法，制定本法。"⟩
     methods := [.literal]
     conclusion := "为了规范公务员的管理，保障公务员的合法权益，加强对公务员的监督，促进公务员正确履职尽责，建设信念坚定、为民服务、勤政务实、敢于担当、清正廉洁的高素质专业化公务员队伍，根据宪法，制定本法。"
     scopeNote := "只核第1条立法目的与制定依据：第一项为规范管理、保障权益、加强监督、促进履职与建设队伍五项目的的合取，第二项为根据宪法制定，第三项为目的与依据的合取；队伍五项品质要求不在本条结论内逐项建模。"
     externalFacts := ["是否以规范公务员的管理为目的", "是否以保障公务员的合法权益为目的", "是否以加强对公务员的监督为目的", "是否以促进公务员正确履职尽责为目的", "是否以建设高素质专业化公务员队伍为目的", "是否根据宪法制定本法"] },
   fun regulateManagement protectRights strengthenSupervision promotePerformance buildTeam underConstitution => ⟨((((regulateManagement.and protectRights).and strengthenSupervision).and promotePerformance).and buildTeam), underConstitution, (((((regulateManagement.and protectRights).and strengthenSupervision).and promotePerformance).and buildTeam).and underConstitution), .negated⟩⟩


theorem article1_established :
    article1.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article1.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article1_gates :
    (article1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article1.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article1_characterization (regulateManagement : FactStatus) (protectRights : FactStatus) (strengthenSupervision : FactStatus) (promotePerformance : FactStatus) (buildTeam : FactStatus) (underConstitution : FactStatus) :
    (article1.expected regulateManagement protectRights strengthenSupervision promotePerformance buildTeam underConstitution).first = ((((regulateManagement.and protectRights).and strengthenSupervision).and promotePerformance).and buildTeam) :=
  rfl



@[legal_model] def article2Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 2, "1"⟩, "本法所称公务员，是指依法履行公职、纳入国家行政编制、由国家财政负担工资福利的工作人员。"⟩
     methods := [.literal]
     conclusion := "本法所称公务员，是指依法履行公职、纳入国家行政编制、由国家财政负担工资福利的工作人员。"
     scopeNote := "只核第2条第1款公务员定义：第一项为依法履行公职、纳入国家行政编制与由国家财政负担工资福利三要素的合取，第二项为前两要素合取，第三项为财政负担工资福利；任一要素未定只在可能影响合取时传播。"
     externalFacts := ["是否依法履行公职", "是否纳入国家行政编制", "是否由国家财政负担工资福利"] },
   fun performsPublicDuty inAdministrativeEstablishment paidByStateFinance => ⟨((performsPublicDuty.and inAdministrativeEstablishment).and paidByStateFinance), (performsPublicDuty.and inAdministrativeEstablishment), paidByStateFinance, .negated⟩⟩


theorem article2Paragraph1_established :
    article2Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article2Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article2Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2Paragraph1_gates :
    (article2Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article2Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article2Paragraph1_characterization (performsPublicDuty : FactStatus) (inAdministrativeEstablishment : FactStatus) (paidByStateFinance : FactStatus) :
    (article2Paragraph1.expected performsPublicDuty inAdministrativeEstablishment paidByStateFinance).first = ((performsPublicDuty.and inAdministrativeEstablishment).and paidByStateFinance) :=
  rfl



@[legal_model] def article2Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 2, "2"⟩, "公务员是干部队伍的重要组成部分，是社会主义事业的中坚力量，是人民的公仆。"⟩
     methods := [.literal]
     conclusion := "公务员是干部队伍的重要组成部分，是社会主义事业的中坚力量，是人民的公仆。"
     scopeNote := "只核第2条第2款公务员地位：第一项为干部队伍重要组成部分、社会主义事业中坚力量与人民公仆三项的合取，第二项为三项的析取。"
     externalFacts := ["是否为干部队伍的重要组成部分", "是否为社会主义事业的中坚力量", "是否为人民的公仆"] },
   fun partOfCadreTeam backboneOfSocialistCause servantOfPeople => ⟨((partOfCadreTeam.and backboneOfSocialistCause).and servantOfPeople), ((partOfCadreTeam.or backboneOfSocialistCause).or servantOfPeople), .negated, .negated⟩⟩


theorem article2Paragraph2_established :
    article2Paragraph2.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article2Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article2Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article2Paragraph2_gates :
    (article2Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article2Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article2Paragraph2_characterization (partOfCadreTeam : FactStatus) (backboneOfSocialistCause : FactStatus) (servantOfPeople : FactStatus) :
    (article2Paragraph2.expected partOfCadreTeam backboneOfSocialistCause servantOfPeople).first = ((partOfCadreTeam.and backboneOfSocialistCause).and servantOfPeople) :=
  rfl



@[legal_model] def article3Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 3, "1"⟩, "公务员的义务、权利和管理，适用本法。"⟩
     methods := [.literal]
     conclusion := "公务员的义务、权利和管理，适用本法。"
     scopeNote := "只核第3条第1款适用范围：第一项为义务、权利与管理均适用本法的合取，第二项为三者的析取；法律另有规定见第2款模型。"
     externalFacts := ["公务员的义务是否适用本法", "公务员的权利是否适用本法", "公务员的管理是否适用本法"] },
   fun dutiesApply rightsApply managementApplies => ⟨((dutiesApply.and rightsApply).and managementApplies), ((dutiesApply.or rightsApply).or managementApplies), .negated, .negated⟩⟩


theorem article3Paragraph1_established :
    article3Paragraph1.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article3Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article3Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article3Paragraph1_gates :
    (article3Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article3Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article3Paragraph1_characterization (dutiesApply : FactStatus) (rightsApply : FactStatus) (managementApplies : FactStatus) :
    (article3Paragraph1.expected dutiesApply rightsApply managementApplies).first = ((dutiesApply.and rightsApply).and managementApplies) :=
  rfl



@[legal_model] def article3Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 3, "2"⟩, "法律对公务员中领导成员的产生、任免、监督以及监察官、法官、检察官等的义务、权利和管理另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "法律对公务员中领导成员的产生、任免、监督以及监察官、法官、检察官等的义务、权利和管理另有规定的，从其规定。"
     scopeNote := "只核第3条第2款另有规定从其规定：第一项为法律另有规定与所列主体类别析取的合取，第二项为领导成员、监察官、法官、检察官并列独立入参的析取，第三项为法律另有规定本身；等开放列举不在本条结论内穷尽，另有规定未确立时不编码为适用本法。"
     externalFacts := ["法律是否另有规定", "是否涉及公务员中领导成员的产生、任免、监督", "是否涉及监察官的义务、权利和管理", "是否涉及法官的义务、权利和管理", "是否涉及检察官的义务、权利和管理"] },
   fun otherLawProvides leadershipMembers supervisors judges procurators => ⟨(otherLawProvides.and (((leadershipMembers.or supervisors).or judges).or procurators)), (((leadershipMembers.or supervisors).or judges).or procurators), otherLawProvides, .negated⟩⟩


theorem article3Paragraph2_established :
    article3Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article3Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article3Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article3Paragraph2_gates :
    (article3Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article3Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article3Paragraph2_characterization (otherLawProvides : FactStatus) (leadershipMembers : FactStatus) (supervisors : FactStatus) (judges : FactStatus) (procurators : FactStatus) :
    (article3Paragraph2.expected otherLawProvides leadershipMembers supervisors judges procurators).first = (otherLawProvides.and (((leadershipMembers.or supervisors).or judges).or procurators)) :=
  rfl



@[legal_model] def article4 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 4, "1"⟩, "公务员制度坚持中国共产党领导，坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，贯彻社会主义初级阶段的基本路线，贯彻新时代中国共产党的组织路线，坚持党管干部原则。"⟩
     methods := [.literal]
     conclusion := "公务员制度坚持中国共产党领导，坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导，贯彻社会主义初级阶段的基本路线，贯彻新时代中国共产党的组织路线，坚持党管干部原则。"
     scopeNote := "只核第4条公务员制度指导原则：第一项为坚持中国共产党领导与坚持党管干部原则的合取，第二项为坚持以所列思想为指导，第三项为五项的合取；所列思想逐项不在本条结论内拆分建模。"
     externalFacts := ["公务员制度是否坚持中国共产党领导", "是否坚持以马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想为指导", "是否贯彻社会主义初级阶段的基本路线", "是否贯彻新时代中国共产党的组织路线", "是否坚持党管干部原则"] },
   fun partyLeadership guidingIdeology basicLine organisationalLine partyManagesCadres => ⟨(partyLeadership.and partyManagesCadres), guidingIdeology, ((((partyLeadership.and guidingIdeology).and basicLine).and organisationalLine).and partyManagesCadres), .negated⟩⟩


theorem article4_established :
    article4.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article4.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article4.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4_gates :
    (article4.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article4.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article4_characterization (partyLeadership : FactStatus) (guidingIdeology : FactStatus) (basicLine : FactStatus) (organisationalLine : FactStatus) (partyManagesCadres : FactStatus) :
    (article4.expected partyLeadership guidingIdeology basicLine organisationalLine partyManagesCadres).first = (partyLeadership.and partyManagesCadres) :=
  rfl



@[legal_model] def article5 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 5, "1"⟩, "公务员的管理，坚持公开、平等、竞争、择优的原则，依照法定的权限、条件、标准和程序进行。"⟩
     methods := [.literal]
     conclusion := "公务员的管理，坚持公开、平等、竞争、择优的原则，依照法定的权限、条件、标准和程序进行。"
     scopeNote := "只核第5条管理原则与法定依据：第一项为公开、平等、竞争、择优四原则的合取，第二项为依照法定的权限、条件、标准和程序四项的合取，第三项为两组合取。"
     externalFacts := ["管理是否坚持公开原则", "管理是否坚持平等原则", "管理是否坚持竞争原则", "管理是否坚持择优原则", "是否依照法定的权限进行", "是否依照法定的条件进行", "是否依照法定的标准进行", "是否依照法定的程序进行"] },
   fun openness equality competition meritSelection statutoryAuthority statutoryConditions statutoryStandards statutoryProcedure => ⟨(((openness.and equality).and competition).and meritSelection), (((statutoryAuthority.and statutoryConditions).and statutoryStandards).and statutoryProcedure), (((((((openness.and equality).and competition).and meritSelection).and statutoryAuthority).and statutoryConditions).and statutoryStandards).and statutoryProcedure), .negated⟩⟩


theorem article5_established :
    article5.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article5.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article5.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article5_gates :
    (article5.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article5.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article5_characterization (openness : FactStatus) (equality : FactStatus) (competition : FactStatus) (meritSelection : FactStatus) (statutoryAuthority : FactStatus) (statutoryConditions : FactStatus) (statutoryStandards : FactStatus) (statutoryProcedure : FactStatus) :
    (article5.expected openness equality competition meritSelection statutoryAuthority statutoryConditions statutoryStandards statutoryProcedure).first = (((openness.and equality).and competition).and meritSelection) :=
  rfl



@[legal_model] def article6 :
    LegalModel (FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 6, "1"⟩, "公务员的管理，坚持监督约束与激励保障并重的原则。"⟩
     methods := [.literal]
     conclusion := "公务员的管理，坚持监督约束与激励保障并重的原则。"
     scopeNote := "只核第6条监督约束与激励保障并重：第一项为两者的合取，第二、三项分别为监督约束与激励保障。"
     externalFacts := ["管理是否坚持监督约束", "管理是否坚持激励保障"] },
   fun supervisionAndConstraint incentiveAndGuarantee => ⟨(supervisionAndConstraint.and incentiveAndGuarantee), supervisionAndConstraint, incentiveAndGuarantee, .negated⟩⟩


theorem article6_established :
    article6.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article6.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article6.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6_gates :
    (article6.expected .undetermined .undetermined).first = .undetermined ∧
    (article6.expected .negated .negated).first = .negated := by
  decide

theorem article6_characterization (supervisionAndConstraint : FactStatus) (incentiveAndGuarantee : FactStatus) :
    (article6.expected supervisionAndConstraint incentiveAndGuarantee).first = (supervisionAndConstraint.and incentiveAndGuarantee) :=
  rfl



@[legal_model] def article7 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 7, "1"⟩, "公务员的任用，坚持德才兼备、以德为先，坚持五湖四海、任人唯贤，坚持事业为上、公道正派，突出政治标准，注重工作实绩。"⟩
     methods := [.literal]
     conclusion := "公务员的任用，坚持德才兼备、以德为先，坚持五湖四海、任人唯贤，坚持事业为上、公道正派，突出政治标准，注重工作实绩。"
     scopeNote := "只核第7条任用原则：第一项为德才兼备与以德为先的合取，第二项为五湖四海、任人唯贤、事业为上与公道正派的合取，第三项为突出政治标准与注重工作实绩的合取，第四项为八项总合取。"
     externalFacts := ["任用是否坚持德才兼备", "任用是否坚持以德为先", "任用是否坚持五湖四海", "任用是否坚持任人唯贤", "任用是否坚持事业为上", "任用是否坚持公道正派", "任用是否突出政治标准", "任用是否注重工作实绩"] },
   fun virtueAndTalent virtueFirst broadSelection meritocracy causeFirst fairnessAndUprightness politicalStandard workPerformance => ⟨(virtueAndTalent.and virtueFirst), (((broadSelection.and meritocracy).and causeFirst).and fairnessAndUprightness), (politicalStandard.and workPerformance), (((((((virtueAndTalent.and virtueFirst).and broadSelection).and meritocracy).and causeFirst).and fairnessAndUprightness).and politicalStandard).and workPerformance)⟩⟩


theorem article7_established :
    article7.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article7.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article7_gates :
    (article7.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article7.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article7_characterization (virtueAndTalent : FactStatus) (virtueFirst : FactStatus) (broadSelection : FactStatus) (meritocracy : FactStatus) (causeFirst : FactStatus) (fairnessAndUprightness : FactStatus) (politicalStandard : FactStatus) (workPerformance : FactStatus) :
    (article7.expected virtueAndTalent virtueFirst broadSelection meritocracy causeFirst fairnessAndUprightness politicalStandard workPerformance).first = (virtueAndTalent.and virtueFirst) :=
  rfl



@[legal_model] def article8 :
    LegalModel (FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 8, "1"⟩, "国家对公务员实行分类管理，提高管理效能和科学化水平。"⟩
     methods := [.literal]
     conclusion := "国家对公务员实行分类管理，提高管理效能和科学化水平。"
     scopeNote := "只核第8条分类管理：第一项为实行分类管理、提高管理效能与提高科学化水平三项的合取，第二项为实行分类管理，第三项为提高效能与科学化水平的析取。"
     externalFacts := ["国家是否对公务员实行分类管理", "是否提高管理效能", "是否提高科学化水平"] },
   fun classifiedManagement improveEfficiency improveScientificLevel => ⟨((classifiedManagement.and improveEfficiency).and improveScientificLevel), classifiedManagement, (improveEfficiency.or improveScientificLevel), .negated⟩⟩


theorem article8_established :
    article8.expected .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article8.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article8.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article8_gates :
    (article8.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article8.expected .negated .negated .negated).first = .negated := by
  decide

theorem article8_characterization (classifiedManagement : FactStatus) (improveEfficiency : FactStatus) (improveScientificLevel : FactStatus) :
    (article8.expected classifiedManagement improveEfficiency improveScientificLevel).first = ((classifiedManagement.and improveEfficiency).and improveScientificLevel) :=
  rfl



@[legal_model] def article9 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 9, "1"⟩, "公务员就职时应当依照法律规定公开进行宪法宣誓。"⟩
     methods := [.literal]
     conclusion := "公务员就职时应当依照法律规定公开进行宪法宣誓。"
     scopeNote := "只核第9条宪法宣誓：第一项为就职时、依照法律规定、公开与进行宪法宣誓四项的合取，第二项为就职时进行宪法宣誓的合取，第三项为公开进行。"
     externalFacts := ["是否为公务员就职时", "是否依照法律规定", "是否公开进行", "是否进行宪法宣誓"] },
   fun onTakingOffice asProvidedByLaw publicly constitutionalOath => ⟨(((onTakingOffice.and asProvidedByLaw).and publicly).and constitutionalOath), (onTakingOffice.and constitutionalOath), publicly, .negated⟩⟩


theorem article9_established :
    article9.expected .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article9.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article9.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article9_gates :
    (article9.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article9.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article9_characterization (onTakingOffice : FactStatus) (asProvidedByLaw : FactStatus) (publicly : FactStatus) (constitutionalOath : FactStatus) :
    (article9.expected onTakingOffice asProvidedByLaw publicly constitutionalOath).first = (((onTakingOffice.and asProvidedByLaw).and publicly).and constitutionalOath) :=
  rfl



@[legal_model] def article10 :
    LegalModel (FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 10, "1"⟩, "公务员依法履行职责的行为，受法律保护。"⟩
     methods := [.literal]
     conclusion := "公务员依法履行职责的行为，受法律保护。"
     scopeNote := "只核第10条依法履职受法律保护：第一项为依法履行职责与行为受法律保护的合取，第二、三项分别为依法履行职责与受法律保护；未依法履行职责时不编码为行为不受任何法律保护。"
     externalFacts := ["是否为公务员依法履行职责的行为", "该行为是否受法律保护"] },
   fun lawfulPerformance protectedByLaw => ⟨(lawfulPerformance.and protectedByLaw), lawfulPerformance, protectedByLaw, .negated⟩⟩


theorem article10_established :
    article10.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article10.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article10.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article10_gates :
    (article10.expected .undetermined .undetermined).first = .undetermined ∧
    (article10.expected .negated .negated).first = .negated := by
  decide

theorem article10_characterization (lawfulPerformance : FactStatus) (protectedByLaw : FactStatus) :
    (article10.expected lawfulPerformance protectedByLaw).first = (lawfulPerformance.and protectedByLaw) :=
  rfl



@[legal_model] def article11 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 11, "1"⟩, "公务员工资、福利、保险以及录用、奖励、培训、辞退等所需经费，列入财政预算，予以保障。"⟩
     methods := [.literal]
     conclusion := "公务员工资、福利、保险以及录用、奖励、培训、辞退等所需经费，列入财政预算，予以保障。"
     scopeNote := "只核第11条经费保障：第一项为工资、福利、保险、录用、奖励、培训、辞退并列独立入参的析取，第二项为列入财政预算与予以保障的合取，第三项为所列经费与预算保障的合取；等开放列举不在本条结论内穷尽。"
     externalFacts := ["是否为公务员工资所需经费", "是否为公务员福利所需经费", "是否为公务员保险所需经费", "是否为公务员录用所需经费", "是否为公务员奖励所需经费", "是否为公务员培训所需经费", "是否为公务员辞退所需经费", "是否列入财政预算", "是否予以保障"] },
   fun salaryFunds welfareFunds insuranceFunds recruitmentFunds rewardFunds trainingFunds dismissalFunds inFiscalBudget guaranteed => ⟨((((((salaryFunds.or welfareFunds).or insuranceFunds).or recruitmentFunds).or rewardFunds).or trainingFunds).or dismissalFunds), (inFiscalBudget.and guaranteed), ((((((((salaryFunds.or welfareFunds).or insuranceFunds).or recruitmentFunds).or rewardFunds).or trainingFunds).or dismissalFunds).and inFiscalBudget).and guaranteed), .negated⟩⟩


theorem article11_established :
    article11.expected .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article11.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article11.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11_gates :
    (article11.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article11.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article11_characterization (salaryFunds : FactStatus) (welfareFunds : FactStatus) (insuranceFunds : FactStatus) (recruitmentFunds : FactStatus) (rewardFunds : FactStatus) (trainingFunds : FactStatus) (dismissalFunds : FactStatus) (inFiscalBudget : FactStatus) (guaranteed : FactStatus) :
    (article11.expected salaryFunds welfareFunds insuranceFunds recruitmentFunds rewardFunds trainingFunds dismissalFunds inFiscalBudget guaranteed).first = ((((((salaryFunds.or welfareFunds).or insuranceFunds).or recruitmentFunds).or rewardFunds).or trainingFunds).or dismissalFunds) :=
  rfl



@[legal_model] def article12 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 12, "1"⟩, "中央公务员主管部门负责全国公务员的综合管理工作。县级以上地方各级公务员主管部门负责本辖区内公务员的综合管理工作。上级公务员主管部门指导下级公务员主管部门的公务员管理工作。各级公务员主管部门指导同级各机关的公务员管理工作。"⟩
     methods := [.literal]
     conclusion := "中央公务员主管部门负责全国公务员的综合管理工作。县级以上地方各级公务员主管部门负责本辖区内公务员的综合管理工作。上级公务员主管部门指导下级公务员主管部门的公务员管理工作。各级公务员主管部门指导同级各机关的公务员管理工作。"
     scopeNote := "只核第12条主管部门职责，引文为镜像四句拼接、各句均为镜像子串：第一项为中央主管部门负责全国综合管理，第二项为县级以上地方各级主管部门负责本辖区综合管理，第三项为上级指导下级，第四项为各级指导同级各机关；四项并列独立入参。"
     externalFacts := ["中央公务员主管部门是否负责全国公务员的综合管理工作", "县级以上地方各级公务员主管部门是否负责本辖区内公务员的综合管理工作", "上级公务员主管部门是否指导下级公务员主管部门的公务员管理工作", "各级公务员主管部门是否指导同级各机关的公务员管理工作"] },
   fun centralAuthorityNationwide localAuthorityJurisdiction higherGuidesLower guidesSameLevelAgencies => ⟨centralAuthorityNationwide, localAuthorityJurisdiction, higherGuidesLower, guidesSameLevelAgencies⟩⟩


theorem article12_established :
    article12.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12_gates :
    (article12.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article12.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article12_characterization (centralAuthorityNationwide : FactStatus) (localAuthorityJurisdiction : FactStatus) (higherGuidesLower : FactStatus) (guidesSameLevelAgencies : FactStatus) :
    (article12.expected centralAuthorityNationwide localAuthorityJurisdiction higherGuidesLower guidesSameLevelAgencies).first = centralAuthorityNationwide :=
  rfl



@[legal_model] def article13 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 13, "1"⟩, "公务员应当具备下列条件："⟩
     methods := [.literal]
     conclusion := "公务员应当具备下列条件："
     scopeNote := "只核第13条应当具备的条件，引文止于镜像冒号，七项条件据镜像条件字段逐项独立入参、不补造项文：第一项为具有中华人民共和国国籍、年满十八周岁、拥护宪法、拥护中国共产党领导和社会主义制度、良好政治素质和道德品行、正常履行职责的身体条件和心理素质、符合职位要求的文化程度和工作能力与法律规定的其他条件的合取，第二项为国籍、年满十八周岁与拥护宪法的合取；年满十八周岁的历法起算待法学复核。"
     externalFacts := ["是否具有中华人民共和国国籍", "是否年满十八周岁", "是否拥护中华人民共和国宪法", "是否拥护中国共产党领导和社会主义制度", "是否具有良好的政治素质和道德品行", "是否具有正常履行职责的身体条件和心理素质", "是否具有符合职位要求的文化程度和工作能力", "是否具备法律规定的其他条件"] },
   fun chineseNationality agedEighteenOrAbove upholdsConstitution upholdsPartyAndSocialism politicalQualityAndConduct physicalAndMentalFitness educationAndAbility otherStatutoryConditions => ⟨(((((((chineseNationality.and agedEighteenOrAbove).and upholdsConstitution).and upholdsPartyAndSocialism).and politicalQualityAndConduct).and physicalAndMentalFitness).and educationAndAbility).and otherStatutoryConditions), ((chineseNationality.and agedEighteenOrAbove).and upholdsConstitution), .negated, .negated⟩⟩


theorem article13_established :
    article13.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article13.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article13.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article13_gates :
    (article13.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article13.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article13_characterization (chineseNationality : FactStatus) (agedEighteenOrAbove : FactStatus) (upholdsConstitution : FactStatus) (upholdsPartyAndSocialism : FactStatus) (politicalQualityAndConduct : FactStatus) (physicalAndMentalFitness : FactStatus) (educationAndAbility : FactStatus) (otherStatutoryConditions : FactStatus) :
    (article13.expected chineseNationality agedEighteenOrAbove upholdsConstitution upholdsPartyAndSocialism politicalQualityAndConduct physicalAndMentalFitness educationAndAbility otherStatutoryConditions).first = (((((((chineseNationality.and agedEighteenOrAbove).and upholdsConstitution).and upholdsPartyAndSocialism).and politicalQualityAndConduct).and physicalAndMentalFitness).and educationAndAbility).and otherStatutoryConditions) :=
  rfl



@[legal_model] def article14 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 14, "1"⟩, "公务员应当履行下列义务："⟩
     methods := [.literal]
     conclusion := "公务员应当履行下列义务："
     scopeNote := "只核第14条应当履行的义务，引文止于镜像冒号，八项义务据镜像条件字段逐项独立入参、不补造项文：第一项为八项义务的合取，第二项为忠于宪法、忠于国家、忠于人民与忠于职守的析取，第三项为保守秘密、践行社会主义核心价值观、清正廉洁公道正派与法律规定的其他义务的析取。"
     externalFacts := ["是否履行忠于宪法，模范遵守、自觉维护宪法和法律，自觉接受中国共产党领导的义务", "是否履行忠于国家，维护国家的安全、荣誉和利益的义务", "是否履行忠于人民，全心全意为人民服务，接受人民监督的义务", "是否履行忠于职守，勤勉尽责，服从和执行上级依法作出的决定和命令，按照规定的权限和程序履行职责，努力提高工作质量和效率的义务", "是否履行保守国家秘密和工作秘密的义务", "是否履行带头践行社会主义核心价值观，坚守法治，遵守纪律，恪守职业道德，模范遵守社会公德、家庭美德的义务", "是否履行清正廉洁，公道正派的义务", "是否履行法律规定的其他义务"] },
   fun loyalToConstitution loyalToState loyalToPeople loyalToDuties keepSecrets coreValuesAndEthics cleanAndFair otherStatutoryDuties => ⟨(((((((loyalToConstitution.and loyalToState).and loyalToPeople).and loyalToDuties).and keepSecrets).and coreValuesAndEthics).and cleanAndFair).and otherStatutoryDuties), (((loyalToConstitution.or loyalToState).or loyalToPeople).or loyalToDuties), (((keepSecrets.or coreValuesAndEthics).or cleanAndFair).or otherStatutoryDuties), .negated⟩⟩


theorem article14_established :
    article14.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article14.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article14.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article14_gates :
    (article14.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article14.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article14_characterization (loyalToConstitution : FactStatus) (loyalToState : FactStatus) (loyalToPeople : FactStatus) (loyalToDuties : FactStatus) (keepSecrets : FactStatus) (coreValuesAndEthics : FactStatus) (cleanAndFair : FactStatus) (otherStatutoryDuties : FactStatus) :
    (article14.expected loyalToConstitution loyalToState loyalToPeople loyalToDuties keepSecrets coreValuesAndEthics cleanAndFair otherStatutoryDuties).first = (((((((loyalToConstitution.and loyalToState).and loyalToPeople).and loyalToDuties).and keepSecrets).and coreValuesAndEthics).and cleanAndFair).and otherStatutoryDuties) :=
  rfl



@[legal_model] def article15 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → GeneralDutiesRightsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 15, "1"⟩, "公务员享有下列权利："⟩
     methods := [.literal]
     conclusion := "公务员享有下列权利："
     scopeNote := "只核第15条享有的权利，引文止于镜像冒号，八项权利据镜像条件字段逐项独立入参、不补造项文：第一项为八项权利的析取，第二项为获得工作条件、不被免职降职辞退或者处分、获得工资报酬享受福利保险待遇与参加培训的析取，第三项为提出批评和建议、提出申诉和控告、申请辞职与法律规定的其他权利的析取；或者关系不建模为同时必然行使。"
     externalFacts := ["是否享有获得履行职责应当具有的工作条件的权利", "是否享有非因法定事由、非经法定程序，不被免职、降职、辞退或者处分的权利", "是否享有获得工资报酬，享受福利、保险待遇的权利", "是否享有参加培训的权利", "是否享有对机关工作和领导人员提出批评和建议的权利", "是否享有提出申诉和控告的权利", "是否享有申请辞职的权利", "是否享有法律规定的其他权利"] },
   fun workingConditions notRemovedWithoutCause payWelfareInsurance training criticismAndSuggestions appealAndComplaint resignation otherStatutoryRights => ⟨(((((((workingConditions.or notRemovedWithoutCause).or payWelfareInsurance).or training).or criticismAndSuggestions).or appealAndComplaint).or resignation).or otherStatutoryRights), (((workingConditions.or notRemovedWithoutCause).or payWelfareInsurance).or training), (((criticismAndSuggestions.or appealAndComplaint).or resignation).or otherStatutoryRights), .negated⟩⟩


theorem article15_established :
    article15.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article15.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article15.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article15_gates :
    (article15.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article15.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article15_characterization (workingConditions : FactStatus) (notRemovedWithoutCause : FactStatus) (payWelfareInsurance : FactStatus) (training : FactStatus) (criticismAndSuggestions : FactStatus) (appealAndComplaint : FactStatus) (resignation : FactStatus) (otherStatutoryRights : FactStatus) :
    (article15.expected workingConditions notRemovedWithoutCause payWelfareInsurance training criticismAndSuggestions appealAndComplaint resignation otherStatutoryRights).first = (((((((workingConditions.or notRemovedWithoutCause).or payWelfareInsurance).or training).or criticismAndSuggestions).or appealAndComplaint).or resignation).or otherStatutoryRights) :=
  rfl


end CnLaw.Semantics.Administrative.CivilServant.GeneralDutiesRights
