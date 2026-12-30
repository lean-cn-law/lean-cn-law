import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 学位法第29、30条 学位授予信息报送、档案保存与博士论文交存
2024-04-26 通过，2025-01-01 施行。2026-12-30 核对教育部公布的法律及主席令第二十二号。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202404/t20240426_1127804.html
https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202404/t20240426_1127760.html

以同一申请及对应授予事项为单位。缺口仅指在所核范围内已有证据表明要求未满足，不判断学位效力或责任。
-/

namespace CnLaw.Semantics.Administrative.Degree.ReportingAndArchives
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive RecordDuty where
  | grant
  | filing
  | archive
  | deposit
  | secrecy
  deriving Repr, DecidableEq

@[legal_model] def grantClause : LegalModel (List RecordDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ (ArticleId.ordinary 29) "1"
       "学位授予单位应当根据学位评定委员会授予学士、硕士、博士学位的决议，公布授予学位的人员名单，颁发学位证书，并向省级学位委员会报送学位授予信息。"
     methods := [.literal]
     conclusion := "学位授予单位依据授予决议公布名单、发证并向省级学位委员会报送信息。"
     scopeNote := "仅有答辩决议不足以替代学位评定委员会的授予决议。" },
    [.grant]⟩

@[legal_model] def grantMapping : LegalModel.EnumerationMapping grantClause :=
  grantClause.mapSingleExplicit
    "学位授予单位应当根据学位评定委员会授予学士、硕士、博士学位的决议，公布授予学位的人员名单，颁发学位证书，并向省级学位委员会报送学位授予信息" [.grant]

@[norm_projection] def grantProjection :
    LegalModel.EnumerationProjection grantClause :=
  grantMapping.statement .duty "学位授予单位"
    (decode := grantMapping.decodeExact
      "公布授予学位的人员名单，颁发学位证书，并向省级学位委员会报送学位授予信息"
      "学位授予单位应当根据学位评定委员会授予学士、硕士、博士学位的决议，公布授予学位的人员名单，颁发学位证书，并向省级学位委员会报送学位授予信息")
    (prerequisites := ["根据学位评定委员会授予学士、硕士、博士学位的决议"])
    (wrongActors := ["答辩委员会"])

@[legal_model] def filingClause : LegalModel (List RecordDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ (ArticleId.ordinary 29) "1"
       "省级学位委员会将本行政区域的学位授予信息报国务院学位委员会备案。"
     methods := [.literal]
     conclusion := "省级学位委员会应将本行政区域的学位授予信息报国务院学位委员会备案。"
     scopeNote := "分别核对行政区域、接收机关及备案报送。" },
    [.filing]⟩

@[legal_model] def filingMapping : LegalModel.EnumerationMapping filingClause :=
  filingClause.mapSingleExplicit
    "省级学位委员会将本行政区域的学位授予信息报国务院学位委员会备案" [.filing]

@[norm_projection] def filingProjection :
    LegalModel.EnumerationProjection filingClause :=
  filingMapping.statement .duty "省级学位委员会"
    (decode := filingMapping.decodeExact
      "将本行政区域的学位授予信息报国务院学位委员会备案"
      "省级学位委员会将本行政区域的学位授予信息报国务院学位委员会备案")
    (wrongActors := ["学位申请人"])

@[legal_model] def archiveClause : LegalModel (List RecordDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ (ArticleId.ordinary 30) "1"
       "学位授予单位应当保存学位申请人的申请材料和学位论文、实践成果等档案资料；"
     methods := [.literal]
     conclusion := "学位授予单位保存申请材料与适用的学位论文、实践成果等档案资料。"
     scopeNote := "保存不以获得学位为附加条件。" },
    [.archive]⟩

@[legal_model] def archiveMapping : LegalModel.EnumerationMapping archiveClause :=
  archiveClause.mapSingleExplicit
    "学位授予单位应当保存学位申请人的申请材料和学位论文、实践成果等档案资料；" [.archive]

@[norm_projection] def archiveProjection :
    LegalModel.EnumerationProjection archiveClause :=
  archiveMapping.statement .duty "学位授予单位"
    (decode := archiveMapping.decodeExact
      "保存学位申请人的申请材料和学位论文、实践成果等档案资料"
      "学位授予单位应当保存学位申请人的申请材料和学位论文、实践成果等档案资料；")
    (wrongActors := ["学位申请人"])

@[legal_model] def depositClause : LegalModel (List RecordDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ (ArticleId.ordinary 30) "1"
       "博士学位论文应当同时交存国家图书馆和有关专业图书馆。"
     methods := [.literal]
     conclusion := "博士学位论文须同时交存国家图书馆和有关专业图书馆。"
     scopeNote := "核实交存时应适用的保密限制，不将交存等同于公开。" },
    [.deposit]⟩

@[legal_model] def depositMapping : LegalModel.EnumerationMapping depositClause :=
  depositClause.mapSingleExplicit
    "博士学位论文应当同时交存国家图书馆和有关专业图书馆" [.deposit]

@[norm_projection] def depositProjection :
    LegalModel.EnumerationProjection depositClause :=
  depositMapping.statement .duty "学位授予单位"
    (decode := depositMapping.decodeExact
      "将博士学位论文同时交存国家图书馆和有关专业图书馆"
      "博士学位论文应当同时交存国家图书馆和有关专业图书馆")
    (prerequisites := ["博士学位论文"])
    (wrongActors := ["答辩委员会"])

@[legal_model] def secrecyClause : LegalModel (List RecordDuty) :=
  ⟨{ source := .inEdition ⟨"cn_04_079", "2024-04-26"⟩ (ArticleId.ordinary 30) "2"
       "涉密学位论文、实践成果及学位授予过程应当依照保密法律、行政法规和国家有关保密规定，加强保密管理。"
     methods := [.literal]
     conclusion := "涉密学位论文、实践成果及学位授予过程须依法加强保密管理。"
     scopeNote := "只评估学位授予单位职责内的涉密事项，不排除其他主体的责任。" },
    [.secrecy]⟩

@[legal_model] def secrecyMapping : LegalModel.EnumerationMapping secrecyClause :=
  secrecyClause.mapSingleExplicit
    "涉密学位论文、实践成果及学位授予过程应当依照保密法律、行政法规和国家有关保密规定，加强保密管理" [.secrecy]

@[norm_projection] def secrecyProjection :
    LegalModel.EnumerationProjection secrecyClause :=
  secrecyMapping.statement .duty "学位授予单位"
    (decode := secrecyMapping.decodeExact
      "依照保密法律、行政法规和国家有关保密规定，加强保密管理"
      "涉密学位论文、实践成果及学位授予过程应当依照保密法律、行政法规和国家有关保密规定，加强保密管理")
    (prerequisites := ["涉密学位论文、实践成果及学位授予过程"])
    (wrongActors := ["无关单位"])

example :
    [grantClause.expected, filingClause.expected, archiveClause.expected,
     depositClause.expected, secrecyClause.expected].flatten =
     [.grant, .filing, .archive, .deposit, .secrecy] := rfl

/-! ## 第29条 授予单位履行三项义务与省级报备案 -/

@[legal_model] structure AwardRecord where
  grantingUnit : FactStatus
  awardResolution : FactStatus
  listAnnounced : FactStatus
  certificateIssued : FactStatus
  sentToProvince : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def awardGap : LegalModel (AwardRecord → FactStatus) :=
  ⟨{ source := grantClause.reading.source
     methods := [.literal]
     conclusion := "已有相应授予决议时，公布获授名单、颁发证书、向省级学位委员会报送授予信息有一项未做到即有缺口。"
     scopeNote := "各项对应同一决议，学士、硕士、博士均适用。不从持有证书倒推授予决议。"
     externalFacts := ["学位授予单位身份，学位评定委员会是否已就该学士、硕士或博士学位作出授予决议。",
       "依决议公布名单、颁发学位证书及向省级学位委员会报送学位授予信息的各项记录。"] },
    fun a => (a.grantingUnit.and a.awardResolution).and
      (a.listAnnounced.and (a.certificateIssued.and a.sentToProvince)).not⟩

theorem award_gap_iff (a : AwardRecord) :
    awardGap.expected a = .established ↔
      (a.grantingUnit = .established ∧ a.awardResolution = .established) ∧
      (a.listAnnounced = .negated ∨ a.certificateIssued = .negated ∨
       a.sentToProvince = .negated) := by
  simp only [awardGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem award_gap_excluded (a : AwardRecord) :
    awardGap.expected a = .negated ↔
      (a.grantingUnit = .negated ∨ a.awardResolution = .negated) ∨
      (a.listAnnounced = .established ∧ a.certificateIssued = .established ∧
       a.sentToProvince = .established) := by
  simp only [awardGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem award_evidence :
    let a : AwardRecord :=
      ⟨.established, .established, .established, .established, .negated⟩
    awardGap.expected a = .established ∧
    awardGap.expected { a with sentToProvince := .undetermined } = .undetermined ∧
    awardGap.expected { a with awardResolution := .negated } = .negated ∧
    awardGap.expected { a with awardResolution := .undetermined } = .undetermined := by decide

@[legal_model] def filingGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := filingClause.reading.source
     methods := [.literal]
     conclusion := "省级学位委员会须将本行政区域的学位授予信息报国务院学位委员会备案。"
     scopeNote := "核实备案报送行为，不要求国务院学位委员会另行批准，不以收到学校报送代替。"
     externalFacts := ["是否省级学位委员会、是否属于本行政区域的学位授予信息、是否已将该信息报国务院学位委员会备案。"] },
    fun provincial localAward reported => (provincial.and localAward).and reported.not⟩

theorem filing_gap_iff (p l r : FactStatus) :
    (filingGap.expected p l r = .established ↔
      (p = .established ∧ l = .established) ∧ r = .negated) ∧
    (filingGap.expected p l r = .negated ↔
      (p = .negated ∨ l = .negated) ∨ r = .established) := by
  simp only [filingGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem two_reporting_steps :
    awardGap.expected ⟨.established, .established, .established, .established, .established⟩ =
      .negated ∧
    filingGap.expected .established .established .negated = .established ∧
    filingGap.expected .established .negated .negated = .negated ∧
    filingGap.expected .established .established .undetermined = .undetermined := by decide

/-! ## 第30条 申请档案、博士学位论文与涉密事项 -/

@[legal_model] structure ArchiveRecord where
  grantingUnit : FactStatus
  applicationKept : FactStatus
  thesisRequired : FactStatus
  thesisKept : FactStatus
  workRequired : FactStatus
  workKept : FactStatus
  otherRecordsInOrder : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def archiveGap : LegalModel (ArchiveRecord → FactStatus) :=
  ⟨{ source := archiveClause.reading.source
     methods := [.literal]
     conclusion := "申请材料、按该申请应存的论文和实践成果以及其他应存档案，缺少任一应存项目均有保存缺口。"
     scopeNote := "区分不适用与应存未存。对未获学位的申请也可核查，不要求申请人一律同时提交论文和实践成果。"
     externalFacts := ["学位授予单位身份，申请材料是否保存，论文和实践成果各自是否属于应存范围以及各自的保存事实。",
       "其他应存资料是否均已保存。查明确无其他应存资料时该项满足。"] },
    fun a => a.grantingUnit.and
      ((a.applicationKept.and a.otherRecordsInOrder).not.or
        ((a.thesisRequired.and a.thesisKept.not).or (a.workRequired.and a.workKept.not)))⟩

theorem archive_gap_iff (a : ArchiveRecord) :
    archiveGap.expected a = .established ↔ a.grantingUnit = .established ∧
      ((a.applicationKept = .negated ∨ a.otherRecordsInOrder = .negated) ∨
       (a.thesisRequired = .established ∧ a.thesisKept = .negated) ∨
       (a.workRequired = .established ∧ a.workKept = .negated)) := by
  simp only [archiveGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem archive_gap_excluded (a : ArchiveRecord) :
    archiveGap.expected a = .negated ↔ a.grantingUnit = .negated ∨
      ((a.applicationKept = .established ∧ a.otherRecordsInOrder = .established) ∧
       (a.thesisRequired = .negated ∨ a.thesisKept = .established) ∧
       (a.workRequired = .negated ∨ a.workKept = .established)) := by
  simp only [archiveGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem practice_record_only :
    let a : ArchiveRecord :=
      ⟨.established, .established, .negated, .negated, .established, .established, .established⟩
    archiveGap.expected a = .negated ∧
    archiveGap.expected { a with workKept := .negated } = .established ∧
    archiveGap.expected { a with thesisRequired := .undetermined } = .undetermined := by decide

@[legal_model] structure DepositRecord where
  grantingUnit : FactStatus
  doctoralThesis : FactStatus
  dueForDeposit : FactStatus
  nationalLibrary : FactStatus
  relevantLibraries : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def depositGap : LegalModel (DepositRecord → FactStatus) :=
  ⟨{ source := depositClause.reading.source
     methods := [.literal]
     conclusion := "博士学位论文应交存时，国家图书馆和有关专业图书馆两端须同时满足。"
     scopeNote := "核实同一论文的两端交存。是否已到应交存阶段须结合保密要求核实，不从涉密直接推知豁免或公开。"
     externalFacts := ["学位授予单位身份、是否博士学位论文、经适用保密规定等核实当前是否应交存。",
       "本次交存中国家图书馆、有关专业图书馆两端分别是否已按要求交存该论文。"] },
    fun d => (d.grantingUnit.and (d.doctoralThesis.and d.dueForDeposit)).and
      (d.nationalLibrary.and d.relevantLibraries).not⟩

theorem deposit_gap_iff (d : DepositRecord) :
    depositGap.expected d = .established ↔
      (d.grantingUnit = .established ∧ d.doctoralThesis = .established ∧
       d.dueForDeposit = .established) ∧
      (d.nationalLibrary = .negated ∨ d.relevantLibraries = .negated) := by
  simp only [depositGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem deposit_gap_excluded (d : DepositRecord) :
    depositGap.expected d = .negated ↔
      (d.grantingUnit = .negated ∨ d.doctoralThesis = .negated ∨ d.dueForDeposit = .negated) ∨
      (d.nationalLibrary = .established ∧ d.relevantLibraries = .established) := by
  simp only [depositGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem custody_and_deposit :
    let d : DepositRecord := ⟨.established, .established, .established, .established, .negated⟩
    archiveGap.expected
      ⟨.established, .established, .established, .established, .negated, .negated, .established⟩ =
      .negated ∧
    depositGap.expected d = .established ∧
    depositGap.expected { d with nationalLibrary := .negated, relevantLibraries := .established } =
      .established ∧
    depositGap.expected { d with doctoralThesis := .negated } = .negated ∧
    depositGap.expected { d with dueForDeposit := .undetermined } = .undetermined := by decide

@[legal_model] structure ClassifiedRecord where
  grantingUnit : FactStatus
  classifiedThesis : FactStatus
  classifiedWork : FactStatus
  classifiedProcess : FactStatus
  reinforced : FactStatus
  conformsToRules : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def secrecyGap : LegalModel (ClassifiedRecord → FactStatus) :=
  ⟨{ source := secrecyClause.reading.source
     methods := [.literal]
     conclusion := "论文、实践成果或者学位授予过程有涉密事项时，对相应事项须按规定加强保密管理。"
     scopeNote := "逐一核对被审事项。论文不涉密不足以排除实践成果或授予过程单独涉密。"
     externalFacts := ["学位授予单位身份，论文、实践成果、学位授予过程分别是否涉密。",
       "对所核涉密事项是否加强管理、是否符合适用的保密法律、行政法规和国家有关保密规定。"] },
    fun c => (c.grantingUnit.and (c.classifiedThesis.or
      (c.classifiedWork.or c.classifiedProcess))).and (c.reinforced.and c.conformsToRules).not⟩

theorem secrecy_gap_iff (c : ClassifiedRecord) :
    secrecyGap.expected c = .established ↔
      (c.grantingUnit = .established ∧ (c.classifiedThesis = .established ∨
       c.classifiedWork = .established ∨ c.classifiedProcess = .established)) ∧
      (c.reinforced = .negated ∨ c.conformsToRules = .negated) := by
  simp only [secrecyGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem secrecy_gap_excluded (c : ClassifiedRecord) :
    secrecyGap.expected c = .negated ↔
      (c.grantingUnit = .negated ∨ (c.classifiedThesis = .negated ∧
       c.classifiedWork = .negated ∧ c.classifiedProcess = .negated)) ∨
      (c.reinforced = .established ∧ c.conformsToRules = .established) := by
  simp only [secrecyGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem process_alone_classified :
    let c : ClassifiedRecord :=
      ⟨.established, .negated, .negated, .established, .negated, .established⟩
    secrecyGap.expected c = .established ∧
    secrecyGap.expected { c with classifiedProcess := .undetermined } = .undetermined ∧
    secrecyGap.expected { c with reinforced := .established } = .negated ∧
    secrecyGap.expected { c with reinforced := .established, conformsToRules := .negated } =
      .established := by decide

theorem degree_record_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_079", "2024-04-26", ArticleId.ordinary n, p⟩
    [grantClause.reading, filingClause.reading, archiveClause.reading,
     depositClause.reading, secrecyClause.reading].map (·.source.provision) =
      [ref 29 "1", ref 29 "1", ref 30 "1", ref 30 "1", ref 30 "2"] := rfl

end CnLaw.Semantics.Administrative.Degree.ReportingAndArchives
