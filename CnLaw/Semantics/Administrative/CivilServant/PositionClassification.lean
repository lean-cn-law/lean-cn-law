import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第16至24条 · 职位分类、职务职级与录用组织

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34至46、47至84、91、92、
94、97至110条专题不触碰；本专题接续其未覆盖的
第16至24条。第16条第2款后句、第21条第1款后句与
第3款后句镜像未逐句收录，本专题只核镜像所载句，
并在各模型范围说明披露收窄。第24条引文为镜像
相邻两句拼接、各句均为镜像子串。

本专题只核上述九条：第16条职位分类制度与类别
划分；第17条职务与职级并行制度；第18条领导职务
设置依据与层次；第19条职级设置范围与序列；第20条
具体职位设置；第21条职务职级对应级别、转任兼任
与晋升许可、级别确定与待遇依据；第22条衔级设置；
第23条录用办法与少数民族报考者照顾；第24条录用
组织。并列主体、对象与处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。结论字段依次为
第一至第四项义务、权利、许可、禁止或者触发状态，
未设该项者记为否定；否定只表示本条该项未触发，
不表示其他条文无相应义务或者权利，见各模型
范围说明。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.PositionClassification
open CnLaw CnLaw.Organization

/-- 职位分类、职务职级与录用组织结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure PositionClassificationOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr



@[legal_model] def article16Paragraph1 :
    LegalModel (FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 16, "1"⟩, "国家实行公务员职位分类制度。"⟩
     methods := [.literal]
     conclusion := "国家实行公务员职位分类制度。"
     scopeNote := "只核第16条第1款职位分类制度：第一项为实行公务员职位分类制度的触发状态；各职位类别划分见第2款模型。"
     externalFacts := ["是否实行公务员职位分类制度"] },
   fun positionClassificationImplemented => ⟨positionClassificationImplemented, .negated, .negated, .negated⟩⟩


theorem article16Paragraph1_established :
    article16Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article16Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article16Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16Paragraph1_gates :
    (article16Paragraph1.expected .undetermined).first = .undetermined ∧
    (article16Paragraph1.expected .negated).first = .negated := by
  decide

theorem article16Paragraph1_characterization (positionClassificationImplemented : FactStatus) :
    (article16Paragraph1.expected positionClassificationImplemented).first = positionClassificationImplemented :=
  rfl


@[legal_model] def article16Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 16, "2"⟩, "公务员职位类别按照公务员职位的性质、特点和管理需要，划分为综合管理类、专业技术类和行政执法类等类别。"⟩
     methods := [.literal]
     conclusion := "公务员职位类别按照公务员职位的性质、特点和管理需要，划分为综合管理类、专业技术类和行政执法类等类别。"
     scopeNote := "只核第16条第2款第一句职位类别划分：第一项为按照职位性质、特点和管理需要划分的合取，第二项为综合管理类、专业技术类、行政执法类并列独立入参的析取，第三项为划分依据与所列类别的合取；等类别的开放列举与增设其他类别、适用范围另行规定不在本条结论内穷尽。"
     externalFacts := ["是否按照公务员职位的性质划分", "是否按照公务员职位的特点划分", "是否按照管理需要划分", "是否为综合管理类", "是否为专业技术类", "是否为行政执法类"] },
   fun byPositionNature byPositionCharacteristics byManagementNeeds isGeneralManagementCategory isProfessionalTechnicalCategory isAdministrativeLawEnforcementCategory => ⟨((byPositionNature.and byPositionCharacteristics).and byManagementNeeds), ((isGeneralManagementCategory.or isProfessionalTechnicalCategory).or isAdministrativeLawEnforcementCategory), (((byPositionNature.and byPositionCharacteristics).and byManagementNeeds).and ((isGeneralManagementCategory.or isProfessionalTechnicalCategory).or isAdministrativeLawEnforcementCategory)), .negated⟩⟩


theorem article16Paragraph2_established :
    article16Paragraph2.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article16Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article16Paragraph2.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article16Paragraph2_gates :
    (article16Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article16Paragraph2.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article16Paragraph2_characterization (byPositionNature : FactStatus) (byPositionCharacteristics : FactStatus) (byManagementNeeds : FactStatus) (isGeneralManagementCategory : FactStatus) (isProfessionalTechnicalCategory : FactStatus) (isAdministrativeLawEnforcementCategory : FactStatus) :
    (article16Paragraph2.expected byPositionNature byPositionCharacteristics byManagementNeeds isGeneralManagementCategory isProfessionalTechnicalCategory isAdministrativeLawEnforcementCategory).first = ((byPositionNature.and byPositionCharacteristics).and byManagementNeeds) :=
  rfl


@[legal_model] def article17 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 17, "1"⟩, "国家实行公务员职务与职级并行制度，根据公务员职位类别和职责设置公务员领导职务、职级序列。"⟩
     methods := [.literal]
     conclusion := "国家实行公务员职务与职级并行制度，根据公务员职位类别和职责设置公务员领导职务、职级序列。"
     scopeNote := "只核第17条职务与职级并行制度：第一项为并行制度触发，第二项为根据职位类别和职责设置领导职务序列与职级序列的合取，第三项为两序列并设的合取。"
     externalFacts := ["是否实行公务员职务与职级并行制度", "是否根据公务员职位类别设置", "是否根据职责设置", "是否设置公务员领导职务序列", "是否设置公务员职级序列"] },
   fun parallelPostRankSystem byPositionCategory byResponsibilities leadershipPostSequenceSet rankSequenceSet => ⟨parallelPostRankSystem, ((((parallelPostRankSystem.and byPositionCategory).and byResponsibilities).and leadershipPostSequenceSet).and rankSequenceSet), (leadershipPostSequenceSet.and rankSequenceSet), .negated⟩⟩


theorem article17_established :
    article17.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article17.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article17.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article17_gates :
    (article17.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article17.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article17_characterization (parallelPostRankSystem : FactStatus) (byPositionCategory : FactStatus) (byResponsibilities : FactStatus) (leadershipPostSequenceSet : FactStatus) (rankSequenceSet : FactStatus) :
    (article17.expected parallelPostRankSystem byPositionCategory byResponsibilities leadershipPostSequenceSet rankSequenceSet).first = parallelPostRankSystem :=
  rfl


@[legal_model] def article18Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 18, "1"⟩, "公务员领导职务根据宪法、有关法律和机构规格设置。"⟩
     methods := [.literal]
     conclusion := "公务员领导职务根据宪法、有关法律和机构规格设置。"
     scopeNote := "只核第18条第1款领导职务设置依据：第一项为领导职务设置触发，第二项为根据宪法、有关法律和机构规格设置的合取。"
     externalFacts := ["是否设置公务员领导职务", "是否根据宪法设置", "是否根据有关法律设置", "是否根据机构规格设置"] },
   fun leadershipPostSet perConstitution perRelevantLaws perInstitutionSpecifications => ⟨leadershipPostSet, (((leadershipPostSet.and perConstitution).and perRelevantLaws).and perInstitutionSpecifications), .negated, .negated⟩⟩


theorem article18Paragraph1_established :
    article18Paragraph1.expected .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article18Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article18Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18Paragraph1_gates :
    (article18Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article18Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article18Paragraph1_characterization (leadershipPostSet : FactStatus) (perConstitution : FactStatus) (perRelevantLaws : FactStatus) (perInstitutionSpecifications : FactStatus) :
    (article18Paragraph1.expected leadershipPostSet perConstitution perRelevantLaws perInstitutionSpecifications).first = leadershipPostSet :=
  rfl


@[legal_model] def article18Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 18, "2"⟩, "领导职务层次分为：国家级正职、国家级副职、省部级正职、省部级副职、厅局级正职、厅局级副职、县处级正职、县处级副职、乡科级正职、乡科级副职。"⟩
     methods := [.literal]
     conclusion := "领导职务层次分为：国家级正职、国家级副职、省部级正职、省部级副职、厅局级正职、厅局级副职、县处级正职、县处级副职、乡科级正职、乡科级副职。"
     scopeNote := "只核第18条第2款领导职务层次：十个层次并列独立入参，第一项为任一层次触发，第二项为国家级与省部级四层次析取，第三项为厅局级与县处级四层次析取，第四项为乡科级两层次析取；层次之间不建模为同时必然成立。"
     externalFacts := ["是否为国家级正职", "是否为国家级副职", "是否为省部级正职", "是否为省部级副职", "是否为厅局级正职", "是否为厅局级副职", "是否为县处级正职", "是否为县处级副职", "是否为乡科级正职", "是否为乡科级副职"] },
   fun nationalPrincipal nationalDeputy provincialPrincipal provincialDeputy departmentPrincipal departmentDeputy countyPrincipal countyDeputy townshipPrincipal townshipDeputy => ⟨(((((((((nationalPrincipal.or nationalDeputy).or provincialPrincipal).or provincialDeputy).or departmentPrincipal).or departmentDeputy).or countyPrincipal).or countyDeputy).or townshipPrincipal).or townshipDeputy), (((nationalPrincipal.or nationalDeputy).or provincialPrincipal).or provincialDeputy), (((departmentPrincipal.or departmentDeputy).or countyPrincipal).or countyDeputy), (townshipPrincipal.or townshipDeputy)⟩⟩


theorem article18Paragraph2_established :
    article18Paragraph2.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article18Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article18Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article18Paragraph2_gates :
    (article18Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article18Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article18Paragraph2_characterization (nationalPrincipal : FactStatus) (nationalDeputy : FactStatus) (provincialPrincipal : FactStatus) (provincialDeputy : FactStatus) (departmentPrincipal : FactStatus) (departmentDeputy : FactStatus) (countyPrincipal : FactStatus) (countyDeputy : FactStatus) (townshipPrincipal : FactStatus) (townshipDeputy : FactStatus) :
    (article18Paragraph2.expected nationalPrincipal nationalDeputy provincialPrincipal provincialDeputy departmentPrincipal departmentDeputy countyPrincipal countyDeputy townshipPrincipal townshipDeputy).first = (((((((((nationalPrincipal.or nationalDeputy).or provincialPrincipal).or provincialDeputy).or departmentPrincipal).or departmentDeputy).or countyPrincipal).or countyDeputy).or townshipPrincipal).or townshipDeputy) :=
  rfl


@[legal_model] def article19Paragraph1 :
    LegalModel (FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 19, "1"⟩, "公务员职级在厅局级以下设置。"⟩
     methods := [.literal]
     conclusion := "公务员职级在厅局级以下设置。"
     scopeNote := "只核第19条第1款职级设置范围：第一项为职级设置触发，第二项为在厅局级以下设置的合取；以下是否含厅局级本级不在本条结论内另行判定。"
     externalFacts := ["是否设置公务员职级", "是否在厅局级以下设置"] },
   fun rankSet atOrBelowDepartmentLevel => ⟨rankSet, (rankSet.and atOrBelowDepartmentLevel), .negated, .negated⟩⟩


theorem article19Paragraph1_established :
    article19Paragraph1.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article19Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article19Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article19Paragraph1_gates :
    (article19Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article19Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article19Paragraph1_characterization (rankSet : FactStatus) (atOrBelowDepartmentLevel : FactStatus) :
    (article19Paragraph1.expected rankSet atOrBelowDepartmentLevel).first = rankSet :=
  rfl


@[legal_model] def article19Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 19, "2"⟩, "综合管理类公务员职级序列分为：一级巡视员、二级巡视员、一级调研员、二级调研员、三级调研员、四级调研员、一级主任科员、二级主任科员、三级主任科员、四级主任科员、一级科员、二级科员。"⟩
     methods := [.literal]
     conclusion := "综合管理类公务员职级序列分为：一级巡视员、二级巡视员、一级调研员、二级调研员、三级调研员、四级调研员、一级主任科员、二级主任科员、三级主任科员、四级主任科员、一级科员、二级科员。"
     scopeNote := "只核第19条第2款综合管理类职级序列：十二个职级并列独立入参，第一项为任一职级触发，第二项为巡视员两职级析取，第三项为调研员四职级析取，第四项为主任科员与科员六职级析取；职级之间不建模为同时必然成立。"
     externalFacts := ["是否为一级巡视员", "是否为二级巡视员", "是否为一级调研员", "是否为二级调研员", "是否为三级调研员", "是否为四级调研员", "是否为一级主任科员", "是否为二级主任科员", "是否为三级主任科员", "是否为四级主任科员", "是否为一级科员", "是否为二级科员"] },
   fun firstClassInspector secondClassInspector firstClassResearcher secondClassResearcher thirdClassResearcher fourthClassResearcher firstClassPrincipalStaff secondClassPrincipalStaff thirdClassPrincipalStaff fourthClassPrincipalStaff firstClassStaff secondClassStaff => ⟨(((((((((((firstClassInspector.or secondClassInspector).or firstClassResearcher).or secondClassResearcher).or thirdClassResearcher).or fourthClassResearcher).or firstClassPrincipalStaff).or secondClassPrincipalStaff).or thirdClassPrincipalStaff).or fourthClassPrincipalStaff).or firstClassStaff).or secondClassStaff), (firstClassInspector.or secondClassInspector), (((firstClassResearcher.or secondClassResearcher).or thirdClassResearcher).or fourthClassResearcher), (((((firstClassPrincipalStaff.or secondClassPrincipalStaff).or thirdClassPrincipalStaff).or fourthClassPrincipalStaff).or firstClassStaff).or secondClassStaff)⟩⟩


theorem article19Paragraph2_established :
    article19Paragraph2.expected .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article19Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article19Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article19Paragraph2_gates :
    (article19Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article19Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article19Paragraph2_characterization (firstClassInspector : FactStatus) (secondClassInspector : FactStatus) (firstClassResearcher : FactStatus) (secondClassResearcher : FactStatus) (thirdClassResearcher : FactStatus) (fourthClassResearcher : FactStatus) (firstClassPrincipalStaff : FactStatus) (secondClassPrincipalStaff : FactStatus) (thirdClassPrincipalStaff : FactStatus) (fourthClassPrincipalStaff : FactStatus) (firstClassStaff : FactStatus) (secondClassStaff : FactStatus) :
    (article19Paragraph2.expected firstClassInspector secondClassInspector firstClassResearcher secondClassResearcher thirdClassResearcher fourthClassResearcher firstClassPrincipalStaff secondClassPrincipalStaff thirdClassPrincipalStaff fourthClassPrincipalStaff firstClassStaff secondClassStaff).first = (((((((((((firstClassInspector.or secondClassInspector).or firstClassResearcher).or secondClassResearcher).or thirdClassResearcher).or fourthClassResearcher).or firstClassPrincipalStaff).or secondClassPrincipalStaff).or thirdClassPrincipalStaff).or fourthClassPrincipalStaff).or firstClassStaff).or secondClassStaff) :=
  rfl


@[legal_model] def article19Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 19, "3"⟩, "综合管理类以外其他职位类别公务员的职级序列，根据本法由国家另行规定。"⟩
     methods := [.literal]
     conclusion := "综合管理类以外其他职位类别公务员的职级序列，根据本法由国家另行规定。"
     scopeNote := "只核第19条第3款其他职位类别职级序列：第一项为综合管理类以外其他职位类别触发，第二项为根据本法由国家另行规定的合取；另行规定的具体序列不在本条结论内。"
     externalFacts := ["是否为综合管理类以外其他职位类别公务员", "是否根据本法规定", "是否由国家另行规定职级序列"] },
   fun otherPositionCategory perThisLaw separatelyPrescribedByState => ⟨otherPositionCategory, ((otherPositionCategory.and perThisLaw).and separatelyPrescribedByState), .negated, .negated⟩⟩


theorem article19Paragraph3_established :
    article19Paragraph3.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article19Paragraph3.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article19Paragraph3.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article19Paragraph3_gates :
    (article19Paragraph3.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article19Paragraph3.expected .negated .negated .negated).first = .negated := by
  decide

theorem article19Paragraph3_characterization (otherPositionCategory : FactStatus) (perThisLaw : FactStatus) (separatelyPrescribedByState : FactStatus) :
    (article19Paragraph3.expected otherPositionCategory perThisLaw separatelyPrescribedByState).first = otherPositionCategory :=
  rfl


@[legal_model] def article20 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 20, "1"⟩, "各机关依照确定的职能、规格、编制限额、职数以及结构比例，设置本机关公务员的具体职位，并确定各职位的工作职责和任职资格条件。"⟩
     methods := [.literal]
     conclusion := "各机关依照确定的职能、规格、编制限额、职数以及结构比例，设置本机关公务员的具体职位，并确定各职位的工作职责和任职资格条件。"
     scopeNote := "只核第20条具体职位设置：第一项为设置本机关公务员具体职位触发，第二项为依照确定的职能、规格、编制限额、职数以及结构比例设置的合取，第三项为确定各职位工作职责和任职资格条件的合取；编制限额、职数与结构比例的具体数额不在本条结论内。"
     externalFacts := ["是否设置本机关公务员的具体职位", "是否依照确定的职能设置", "是否依照确定的规格设置", "是否依照确定的编制限额设置", "是否依照确定的职数设置", "是否依照确定的结构比例设置", "是否确定各职位的工作职责", "是否确定各职位的任职资格条件"] },
   fun specificPositionsSet perDeterminedFunctions perSpecifications withinEstablishmentLimit withinPostQuota perStructureRatio positionDutiesDetermined qualificationConditionsDetermined => ⟨specificPositionsSet, (((((specificPositionsSet.and perDeterminedFunctions).and perSpecifications).and withinEstablishmentLimit).and withinPostQuota).and perStructureRatio), ((specificPositionsSet.and positionDutiesDetermined).and qualificationConditionsDetermined), .negated⟩⟩


theorem article20_established :
    article20.expected .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article20.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article20.expected .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article20_gates :
    (article20.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article20.expected .negated .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article20_characterization (specificPositionsSet : FactStatus) (perDeterminedFunctions : FactStatus) (perSpecifications : FactStatus) (withinEstablishmentLimit : FactStatus) (withinPostQuota : FactStatus) (perStructureRatio : FactStatus) (positionDutiesDetermined : FactStatus) (qualificationConditionsDetermined : FactStatus) :
    (article20.expected specificPositionsSet perDeterminedFunctions perSpecifications withinEstablishmentLimit withinPostQuota perStructureRatio positionDutiesDetermined qualificationConditionsDetermined).first = specificPositionsSet :=
  rfl


@[legal_model] def article21Paragraph1 :
    LegalModel (FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 21, "1"⟩, "公务员的领导职务、职级应当对应相应的级别。"⟩
     methods := [.literal]
     conclusion := "公务员的领导职务、职级应当对应相应的级别。"
     scopeNote := "只核第21条第1款第一句职务职级对应级别：第一项为领导职务对应相应级别，第二项为职级对应相应级别，第三项为两者均对应的合取；对应关系由国家规定的具体内容不在本条结论内。"
     externalFacts := ["公务员的领导职务是否对应相应的级别", "公务员的职级是否对应相应的级别"] },
   fun leadershipPostCorrespondsToLevel rankCorrespondsToLevel => ⟨leadershipPostCorrespondsToLevel, rankCorrespondsToLevel, (leadershipPostCorrespondsToLevel.and rankCorrespondsToLevel), .negated⟩⟩


theorem article21Paragraph1_established :
    article21Paragraph1.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article21Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article21Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph1_gates :
    (article21Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article21Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article21Paragraph1_characterization (leadershipPostCorrespondsToLevel : FactStatus) (rankCorrespondsToLevel : FactStatus) :
    (article21Paragraph1.expected leadershipPostCorrespondsToLevel rankCorrespondsToLevel).first = leadershipPostCorrespondsToLevel :=
  rfl


@[legal_model] def article21Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 21, "2"⟩, "根据工作需要和领导职务与职级的对应关系，公务员担任的领导职务和职级可以互相转任、兼任；符合规定资格条件的，可以晋升领导职务或者职级。"⟩
     methods := [.literal]
     conclusion := "根据工作需要和领导职务与职级的对应关系，公务员担任的领导职务和职级可以互相转任、兼任；符合规定资格条件的，可以晋升领导职务或者职级。"
     scopeNote := "只核第21条第2款转任兼任与晋升许可：第一项为根据工作需要和领导职务与职级的对应关系可以互相转任或者兼任，第二、三项分别为符合规定资格条件时可以晋升领导职务、可以晋升职级；可以系裁量许可、不建模为必然，转任与兼任、晋升领导职务与晋升职级不建模为同时必然发生。"
     externalFacts := ["是否根据工作需要", "是否根据领导职务与职级的对应关系", "是否互相转任", "是否兼任", "是否符合规定资格条件", "是否晋升领导职务", "是否晋升职级"] },
   fun workNeed postRankCorrespondence transferBetweenPostAndRank concurrentlyHoldPostAndRank meetsPrescribedQualifications promoteToLeadershipPost promoteInRank => ⟨((workNeed.and postRankCorrespondence).and (transferBetweenPostAndRank.or concurrentlyHoldPostAndRank)), (meetsPrescribedQualifications.and promoteToLeadershipPost), (meetsPrescribedQualifications.and promoteInRank), .negated⟩⟩


theorem article21Paragraph2_established :
    article21Paragraph2.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article21Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article21Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph2_gates :
    (article21Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article21Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article21Paragraph2_characterization (workNeed : FactStatus) (postRankCorrespondence : FactStatus) (transferBetweenPostAndRank : FactStatus) (concurrentlyHoldPostAndRank : FactStatus) (meetsPrescribedQualifications : FactStatus) (promoteToLeadershipPost : FactStatus) (promoteInRank : FactStatus) :
    (article21Paragraph2.expected workNeed postRankCorrespondence transferBetweenPostAndRank concurrentlyHoldPostAndRank meetsPrescribedQualifications promoteToLeadershipPost promoteInRank).first = ((workNeed.and postRankCorrespondence).and (transferBetweenPostAndRank.or concurrentlyHoldPostAndRank)) :=
  rfl


@[legal_model] def article21Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 21, "3"⟩, "公务员的级别根据所任领导职务、职级及其德才表现、工作实绩和资历确定。"⟩
     methods := [.literal]
     conclusion := "公务员的级别根据所任领导职务、职级及其德才表现、工作实绩和资历确定。"
     scopeNote := "只核第21条第3款第一句级别确定依据：第一项为级别确定触发，第二项为根据所任领导职务或者职级及其德才表现、工作实绩和资历确定的合取；同一领导职务、职级上晋升级别的规定不在本条结论内。"
     externalFacts := ["是否确定公务员的级别", "是否根据所任领导职务确定", "是否根据所任职级确定", "是否根据德才表现确定", "是否根据工作实绩确定", "是否根据资历确定"] },
   fun levelDetermined byLeadershipPostHeld byRankHeld byVirtueAndTalent byWorkPerformance bySeniority => ⟨levelDetermined, ((((levelDetermined.and (byLeadershipPostHeld.or byRankHeld)).and byVirtueAndTalent).and byWorkPerformance).and bySeniority), .negated, .negated⟩⟩


theorem article21Paragraph3_established :
    article21Paragraph3.expected .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article21Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article21Paragraph3.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph3_gates :
    (article21Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article21Paragraph3.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article21Paragraph3_characterization (levelDetermined : FactStatus) (byLeadershipPostHeld : FactStatus) (byRankHeld : FactStatus) (byVirtueAndTalent : FactStatus) (byWorkPerformance : FactStatus) (bySeniority : FactStatus) :
    (article21Paragraph3.expected levelDetermined byLeadershipPostHeld byRankHeld byVirtueAndTalent byWorkPerformance bySeniority).first = levelDetermined :=
  rfl


@[legal_model] def article21Paragraph4 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 21, "4"⟩, "公务员的领导职务、职级与级别是确定公务员工资以及其他待遇的依据。"⟩
     methods := [.literal]
     conclusion := "公务员的领导职务、职级与级别是确定公务员工资以及其他待遇的依据。"
     scopeNote := "只核第21条第4款待遇依据：第一项为领导职务、职级与级别三者合取触发，第二项为作为确定公务员工资依据的合取，第三项为作为确定其他待遇依据的合取；工资与其他待遇的具体数额不在本条结论内，三者是否须同时具备待法学复核。"
     externalFacts := ["是否有公务员的领导职务", "是否有公务员的职级", "是否有公务员的级别", "是否为确定公务员工资的依据", "是否为确定其他待遇的依据"] },
   fun hasLeadershipPost hasRank hasLevel basisForSalary basisForOtherBenefits => ⟨((hasLeadershipPost.and hasRank).and hasLevel), (((hasLeadershipPost.and hasRank).and hasLevel).and basisForSalary), (((hasLeadershipPost.and hasRank).and hasLevel).and basisForOtherBenefits), .negated⟩⟩


theorem article21Paragraph4_established :
    article21Paragraph4.expected .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article21Paragraph4.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article21Paragraph4.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article21Paragraph4_gates :
    (article21Paragraph4.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article21Paragraph4.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article21Paragraph4_characterization (hasLeadershipPost : FactStatus) (hasRank : FactStatus) (hasLevel : FactStatus) (basisForSalary : FactStatus) (basisForOtherBenefits : FactStatus) :
    (article21Paragraph4.expected hasLeadershipPost hasRank hasLevel basisForSalary basisForOtherBenefits).first = ((hasLeadershipPost.and hasRank).and hasLevel) :=
  rfl


@[legal_model] def article22 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 22, "1"⟩, "国家根据人民警察、消防救援人员以及海关、驻外外交机构等公务员的工作特点，设置与其领导职务、职级相对应的衔级。"⟩
     methods := [.literal]
     conclusion := "国家根据人民警察、消防救援人员以及海关、驻外外交机构等公务员的工作特点，设置与其领导职务、职级相对应的衔级。"
     scopeNote := "只核第22条衔级设置：人民警察、消防救援人员、海关、驻外外交机构四类公务员并列独立入参，第一项为所列类别与工作特点的合取，第二项为设置与其领导职务、职级相对应的衔级的合取；等公务员的开放列举不在本条结论内穷尽。"
     externalFacts := ["是否为人民警察", "是否为消防救援人员", "是否为海关公务员", "是否为驻外外交机构公务员", "是否根据其工作特点", "是否设置与其领导职务、职级相对应的衔级"] },
   fun isPolice isFireRescue isCustoms isDiplomaticMission byWorkCharacteristics correspondingGradeSet => ⟨((((isPolice.or isFireRescue).or isCustoms).or isDiplomaticMission).and byWorkCharacteristics), (((((isPolice.or isFireRescue).or isCustoms).or isDiplomaticMission).and byWorkCharacteristics).and correspondingGradeSet), .negated, .negated⟩⟩


theorem article22_established :
    article22.expected .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article22.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article22.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22_gates :
    (article22.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article22.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article22_characterization (isPolice : FactStatus) (isFireRescue : FactStatus) (isCustoms : FactStatus) (isDiplomaticMission : FactStatus) (byWorkCharacteristics : FactStatus) (correspondingGradeSet : FactStatus) :
    (article22.expected isPolice isFireRescue isCustoms isDiplomaticMission byWorkCharacteristics correspondingGradeSet).first = ((((isPolice.or isFireRescue).or isCustoms).or isDiplomaticMission).and byWorkCharacteristics) :=
  rfl


@[legal_model] def article23Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 23, "1"⟩, "录用担任一级主任科员以下及其他相当职级层次的公务员，采取公开考试、严格考察、平等竞争、择优录取的办法。"⟩
     methods := [.literal]
     conclusion := "录用担任一级主任科员以下及其他相当职级层次的公务员，采取公开考试、严格考察、平等竞争、择优录取的办法。"
     scopeNote := "只核第23条第1款录用办法：第一项为录用担任一级主任科员以下及其他相当职级层次公务员触发，第二项为采取公开考试、严格考察、平等竞争、择优录取办法的合取；以下及其他相当职级层次的认定不在本条结论内。"
     externalFacts := ["是否录用担任一级主任科员以下及其他相当职级层次的公务员", "是否采取公开考试办法", "是否采取严格考察办法", "是否采取平等竞争办法", "是否采取择优录取办法"] },
   fun recruitAtOrBelowFirstClassPrincipalStaff openExamination strictInspection equalCompetition meritSelection => ⟨recruitAtOrBelowFirstClassPrincipalStaff, ((((recruitAtOrBelowFirstClassPrincipalStaff.and openExamination).and strictInspection).and equalCompetition).and meritSelection), .negated, .negated⟩⟩


theorem article23Paragraph1_established :
    article23Paragraph1.expected .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article23Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article23Paragraph1.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23Paragraph1_gates :
    (article23Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article23Paragraph1.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article23Paragraph1_characterization (recruitAtOrBelowFirstClassPrincipalStaff : FactStatus) (openExamination : FactStatus) (strictInspection : FactStatus) (equalCompetition : FactStatus) (meritSelection : FactStatus) :
    (article23Paragraph1.expected recruitAtOrBelowFirstClassPrincipalStaff openExamination strictInspection equalCompetition meritSelection).first = recruitAtOrBelowFirstClassPrincipalStaff :=
  rfl


@[legal_model] def article23Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 23, "2"⟩, "民族自治地方依照前款规定录用公务员时，依照法律和有关规定对少数民族报考者予以适当照顾。"⟩
     methods := [.literal]
     conclusion := "民族自治地方依照前款规定录用公务员时，依照法律和有关规定对少数民族报考者予以适当照顾。"
     scopeNote := "只核第23条第2款少数民族报考者照顾：第一项为民族自治地方依照前款规定录用公务员且报考者为少数民族的合取，第二项为依照法律和有关规定予以适当照顾的合取；适当照顾的具体方式不在本条结论内。"
     externalFacts := ["是否为民族自治地方", "是否依照前款规定录用公务员", "报考者是否为少数民族", "是否依照法律", "是否依照有关规定", "是否予以适当照顾"] },
   fun isEthnicAutonomousArea recruitingUnderPrecedingParagraph isMinorityApplicant perLaw perRelevantRegulations appropriateCareGiven => ⟨((isEthnicAutonomousArea.and recruitingUnderPrecedingParagraph).and isMinorityApplicant), (((((isEthnicAutonomousArea.and recruitingUnderPrecedingParagraph).and isMinorityApplicant).and perLaw).and perRelevantRegulations).and appropriateCareGiven), .negated, .negated⟩⟩


theorem article23Paragraph2_established :
    article23Paragraph2.expected .established .established .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article23Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article23Paragraph2.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23Paragraph2_gates :
    (article23Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article23Paragraph2.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article23Paragraph2_characterization (isEthnicAutonomousArea : FactStatus) (recruitingUnderPrecedingParagraph : FactStatus) (isMinorityApplicant : FactStatus) (perLaw : FactStatus) (perRelevantRegulations : FactStatus) (appropriateCareGiven : FactStatus) :
    (article23Paragraph2.expected isEthnicAutonomousArea recruitingUnderPrecedingParagraph isMinorityApplicant perLaw perRelevantRegulations appropriateCareGiven).first = ((isEthnicAutonomousArea.and recruitingUnderPrecedingParagraph).and isMinorityApplicant) :=
  rfl


@[legal_model] def article24 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PositionClassificationOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 24, "1"⟩, "中央机关及其直属机构公务员的录用，由中央公务员主管部门负责组织。地方各级机关公务员的录用，由省级公务员主管部门负责组织，必要时省级公务员主管部门可以授权设区的市级公务员主管部门组织。"⟩
     methods := [.literal]
     conclusion := "中央机关及其直属机构公务员的录用，由中央公务员主管部门负责组织。地方各级机关公务员的录用，由省级公务员主管部门负责组织，必要时省级公务员主管部门可以授权设区的市级公务员主管部门组织。"
     scopeNote := "只核第24条录用组织：第一项为中央机关及其直属机构公务员录用由中央公务员主管部门负责组织，第二项为地方各级机关公务员录用由省级公务员主管部门负责组织，第三项为必要时经省级公务员主管部门授权由设区的市级公务员主管部门组织；可以系裁量许可、不建模为必然授权。"
     externalFacts := ["是否为中央机关及其直属机构公务员的录用", "是否由中央公务员主管部门负责组织", "是否为地方各级机关公务员的录用", "是否由省级公务员主管部门负责组织", "是否必要时", "是否经省级公务员主管部门授权", "是否由设区的市级公务员主管部门组织"] },
   fun centralAgencyRecruitment organizedByCentralAuthority localAgencyRecruitment organizedByProvincialAuthority necessityArises authorizedByProvincialAuthority organizedByPrefectureAuthority => ⟨(centralAgencyRecruitment.and organizedByCentralAuthority), (localAgencyRecruitment.and organizedByProvincialAuthority), (((localAgencyRecruitment.and necessityArises).and authorizedByProvincialAuthority).and organizedByPrefectureAuthority), .negated⟩⟩


theorem article24_established :
    article24.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article24.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article24.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article24_gates :
    (article24.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article24.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article24_characterization (centralAgencyRecruitment : FactStatus) (organizedByCentralAuthority : FactStatus) (localAgencyRecruitment : FactStatus) (organizedByProvincialAuthority : FactStatus) (necessityArises : FactStatus) (authorizedByProvincialAuthority : FactStatus) (organizedByPrefectureAuthority : FactStatus) :
    (article24.expected centralAgencyRecruitment organizedByCentralAuthority localAgencyRecruitment organizedByProvincialAuthority necessityArises authorizedByProvincialAuthority organizedByPrefectureAuthority).first = (centralAgencyRecruitment.and organizedByCentralAuthority) :=
  rfl
