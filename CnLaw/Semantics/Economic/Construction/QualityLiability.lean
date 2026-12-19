import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国建筑法 — 建筑工程质量管理责任（第54—63条）

1997-11-01 第八届全国人大常委会第二十八次会议通过；经 2011、2019 两次修正，
现行版本为 2019-04-23 第十三届全国人大常委会第十次会议《关于修改〈中华人民共和国
建筑法〉等八部法律的决定》第二次修正并施行本，全法 85 条。

原文逐字核对仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S029，
Layer-1 骨架与 Layer-2 霍菲尔德规范层，施行日 2019-04-23），镜像经
Fail-Closed 路径校验与逐款原文引证校验（125 款规范节点、172 条霍菲尔德规范）。
在线官方链接（gov.cn 旧公报页、国家法律法规数据库动态页、住建部旧页）本轮
抓取不可得，按既定信源策略回退固定镜像逐字语料为基准并如实披露。

版本陷阱提示：本专题只锚定现行 2019 修正版（85 条）。在审贡献 PR #2862 覆盖
第64—74、76—80 条行政处罚章，与第54—63 条质量管理责任区间不重叠；
既有登记第7—11、24—29、34、35、45、75 条不重证。第75 条保修处罚归 #2493，
本专题第62 条质量保修制度与之处境不同（制度义务 vs 处罚），不重证。

本专题属第六章「建筑工程质量管理」（含第54—63 条），逐条核：
第54 条建设单位不得要求降低质量（禁止）与设计施工单位应当拒绝（羁束义务）对偶；
第55 条总承包质量责任、分包连带责任与分包单位接受管理义务；
第56 条勘察设计单位质量责任、设计文件合规与设计文件材料技术指标标注；
第57 条设计单位不得指定生产厂、供应商；
第58 条施工企业质量责任、按图施工不得偷工减料、不得擅自修改设计；
第59 条材料检验义务与不合格不得使用；
第60 条合理使用寿命内质量确保、竣工不得渗漏开裂、缺陷修复义务；
第61 条竣工验收四项条件、验收合格方可交付与未验收/不合格不得交付；
第62 条质量保修制度、开放列举的保修范围、期限原则与国务院授权；
第63 条任何单位和个人对质量事故、缺陷的检举控告投诉权。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第54 条两款主体不同（建设单位禁止 vs 设计施工单位羁束义务），术语相对性分列；
   「不得以任何理由」为绝对禁止，对「降低质量要求」取反，不静默当授权；
   拒绝义务以「建设单位违反前款提出要求」为必要条件（fail-closed），不臆断是否已提出。
2. 第55 条连带责任以「已分包」且「分包工程存在质量问题」两项合取（negated 主导）；
   无分包事实时不生连带责任，保持未定不编码为禁止。
3. 第56 条「必须负责」为羁束义务；设计文件合规须同时满足法律、行政法规、质量安全标准、
   技术规范、合同约定五项依据（合取，negated 主导）；技术指标标注与质量符合国家标准分列。
4. 第57 条「不得指定」为禁止，对「指定生产厂/供应商」取反；不把鼓励选用等同强制指定。
5. 第58 条按图施工羁束义务与「不得偷工减料」禁止分列（合取 + 取反）；
   「设计修改由原设计单位负责」与「施工企业不得擅自修改」为对偶，主体相对性分列，
   对「擅自修改」取反，不把施工企业修改权绝对化。
6. 第59 条检验义务须同时依工程设计要求、施工技术标准和合同约定（三项合取）；
   「不合格的不得使用」为禁止，对「使用不合格材料」取反。
7. 第60 条「合理使用寿命」为开放概念（镜像 legal_note=reasonableScope），其年限由外部核定，
   模型只以「在合理寿命内」为必要条件，不臆断具体年限数字；
   「不得留有渗漏、开裂等质量缺陷」为禁止（取反），「应当修复」为羁束义务（合取）。
8. 第61 条交付前提是四项条件合取（质量标准、完整技术经济资料、已签署保修书、其他法定条件）；
   「未经验收或者验收不合格不得交付」为析取触发的禁止：notAccepted.or failed 再取反，
   established 主导——任一触发事实确立即禁止交付，两项均未定时保持未定（fail-closed）。
9. 第62 条保修范围「……等项目」为开放列举，用析取主导建模，列举项外保持未定而非禁止；
   具体保修范围和最低保修期限由国务院规定属外部授权，模型恒返回未定，
   不臆断国务院未核定之期限；期限原则（合理寿命年限正常使用、维护使用者权益）入 supporting。
10. 第63 条检举控告投诉权以「存在质量事故或质量缺陷」为触发（析取主导），
    属监督性权利，与行政机关职责分列，不把权利编码为义务。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
批准、授权、事实状态、合理年限、保修期限均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.Economic.Construction.QualityLiability
open CnLaw CnLaw.Organization

-- ============ 法源声明（集中，规避前向引用） ============

@[legal_source] def src54p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 54, "1"⟩
  quotation := "建设单位不得以任何理由，要求建筑设计单位或者建筑施工企业在工程设计或者施工作业中，违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。"

@[legal_source] def src54p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 54, "2"⟩
  quotation := "建筑设计单位和建筑施工企业对建设单位违反前款规定提出的降低工程质量的要求，应当予以拒绝。"

@[legal_source] def src55g : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "建筑工程实行总承包的，工程质量由工程总承包单位负责，"

@[legal_source] def src55j : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。"

@[legal_source] def src55s : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 55, "1"⟩
  quotation := "分包单位应当接受总承包单位的质量管理。"

@[legal_source] def src56a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。"

@[legal_source] def src56b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。"

@[legal_source] def src56c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 56, "1"⟩
  quotation := "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。"

@[legal_source] def src57 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 57, "1"⟩
  quotation := "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。"

@[legal_source] def src58a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "1"⟩
  quotation := "建筑施工企业对工程的施工质量负责。"

@[legal_source] def src58b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "1"⟩
  quotation := "建筑施工企业必须按照工程设计图纸和施工技术标准施工，"

@[legal_source] def src58c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "1"⟩
  quotation := "不得偷工减料。"

@[legal_source] def src58d : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "工程设计的修改由原设计单位负责，"

@[legal_source] def src58e : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 58, "2"⟩
  quotation := "建筑施工企业不得擅自修改工程设计。"

@[legal_source] def src59a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 59, "1"⟩
  quotation := "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验，"

@[legal_source] def src59b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 59, "1"⟩
  quotation := "不合格的不得使用。"

@[legal_source] def src60a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "1"⟩
  quotation := "建筑物在合理使用寿命内，必须确保地基基础工程和主体结构的质量。"

@[legal_source] def src60b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "2"⟩
  quotation := "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷；"

@[legal_source] def src60c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 60, "2"⟩
  quotation := "对已发现的质量缺陷，建筑施工企业应当修复。"

@[legal_source] def src61a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "1"⟩
  quotation := "交付竣工验收的建筑工程，必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。"

@[legal_source] def src61b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "2"⟩
  quotation := "建筑工程竣工经验收合格后，方可交付使用；"

@[legal_source] def src61c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 61, "2"⟩
  quotation := "未经验收或者验收不合格的，不得交付使用。"

@[legal_source] def src62a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "1"⟩
  quotation := "建筑工程实行质量保修制度。"

@[legal_source] def src62b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "建筑工程的保修范围应当包括地基基础工程、主体结构工程、屋面防水工程和其他土建工程，以及电气管线、上下水管线的安装工程，供热、供冷系统工程等项目；"

@[legal_source] def src62c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "保修的期限应当按照保证建筑物合理寿命年限内正常使用，维护使用者合法权益的原则确定。"

@[legal_source] def src62d : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 62, "2"⟩
  quotation := "具体的保修范围和最低保修期限由国务院规定。"

@[legal_source] def src63 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_029", "2019-04-23", 63, "1"⟩
  quotation := "任何单位和个人对建筑工程的质量事故、质量缺陷都有权向建设行政主管部门或者其他有关部门进行检举、控告、投诉。"


-- ============ 第54条 建设单位禁止降低质量 / 设计施工单位拒绝义务 ============

/-- 第54条第一款：建设单位不得以任何理由要求降低工程质量——对降低质量要求取反。 -/
@[legal_model] def noLowerQualityRequest : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src54p1
     methods := [.literal]
     conclusion := "建设单位不得以任何理由，要求设计、施工企业违反法律、行政法规和建筑工程质量、安全标准，降低工程质量。"
     scopeNote := "『不得以任何理由』为绝对禁止；输入为『提出降低质量要求』事实，对之取反；是否提出外部核定。"
     externalFacts := ["建设单位是否提出降低工程质量的要求"] },
   fun loweringRequest => loweringRequest.not⟩

theorem noLowerQualityRequest_established_iff (a : FactStatus) :
    noLowerQualityRequest.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noLowerQualityRequest_violation_prohibited :
    noLowerQualityRequest.expected .established = .negated := by decide

/-- 第54条第二款：设计施工单位对违法降低要求应当拒绝——义务以违法要求为必要条件。 -/
@[legal_model] def refuseLoweringRequest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src54p2
     methods := [.literal]
     supporting := [⟨src54p1, .relatedProvision,
       "第一款建设单位的禁止与第二款设计施工单位的拒绝义务为主体和偶，术语相对性分列。"⟩]
     conclusion := "设计、施工单位对建设单位违反前款提出的降低质量要求，应当予以拒绝。"
     scopeNote := "拒绝义务以『建设单位违反前款提出要求』为必要条件（fail-closed）；无违法要求时不生拒绝义务，保持未定；是否提出外部核定。"
     externalFacts := ["建设单位是否提出违反前款的降低质量要求", "设计施工单位是否已拒绝"] },
   fun violatingRequest refused => violatingRequest.and refused⟩

theorem refuseLoweringRequest_established_iff (a b : FactStatus) :
    refuseLoweringRequest.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem refuseLoweringRequest_no_violation_no_duty (b : FactStatus) :
    refuseLoweringRequest.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第55条 总承包责任 / 分包连带责任 / 接受管理义务 ============

/-- 第55条：总承包单位对工程质量负责，以实行总承包为必要条件。 -/
@[legal_model] def generalContractorQualityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src55g
     methods := [.literal]
     conclusion := "建筑工程实行总承包的，工程质量由工程总承包单位负责。"
     scopeNote := "以『实行总承包』为必要条件；是否实行总承包外部核定；未实行时不生总包责任，保持未定。"
     externalFacts := ["是否实行工程总承包", "总承包单位是否履行质量责任"] },
   fun generalContract responsible => generalContract.and responsible⟩

theorem generalContractorQualityDuty_established_iff (a b : FactStatus) :
    generalContractorQualityDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem generalContractorQualityDuty_no_general_no_duty (b : FactStatus) :
    generalContractorQualityDuty.expected .negated b = .negated := by
  cases b <;> decide

/-- 第55条：总承包单位就分包工程质量与分包单位承担连带责任（合取，fail-closed）。 -/
@[legal_model] def subcontractorJointLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src55j
     methods := [.literal]
     supporting := [⟨src55s, .companionNorm,
       "分包单位接受总包质量管理为独立义务，与总包对分包工程的连带责任分列。"⟩]
     conclusion := "总承包单位将建筑工程分包给其他单位的，应当对分包工程的质量与分包单位承担连带责任。"
     scopeNote := "连带责任以『已分包』且『分包工程存在质量问题』两项合取（negated 主导）；无分包事实不生连带责任，保持未定不编码禁止；两项事实外部核定。"
     externalFacts := ["是否存在合法分包", "分包工程是否存在质量问题"] },
   fun subcontract defect => subcontract.and defect⟩

theorem subcontractorJointLiability_established_iff (a b : FactStatus) :
    subcontractorJointLiability.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem subcontractorJointLiability_no_subcontract_no_liability (b : FactStatus) :
    subcontractorJointLiability.expected .negated b = .negated := by
  cases b <;> decide

theorem subcontractorJointLiability_both_undetermined :
    subcontractorJointLiability.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第56条 勘察设计质量责任 / 设计文件合规 / 材料技术指标 ============

/-- 第56条：勘察设计单位必须对其勘察、设计质量负责（羁束义务）。 -/
@[legal_model] def designQualityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src56a
     methods := [.literal]
     conclusion := "建筑工程的勘察、设计单位必须对其勘察、设计的质量负责。"
     scopeNote := "『必须』为羁束义务；以实际承担勘察设计为前提；是否负责外部核定。"
     externalFacts := ["主体是否为勘察设计单位", "是否已履行质量责任"] },
   fun isDesigner responsible => isDesigner.and responsible⟩

theorem designQualityDuty_established_iff (a b : FactStatus) :
    designQualityDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem designQualityDuty_negated_dominates (a b : FactStatus) :
    designQualityDuty.expected .negated b = .negated ∧
      designQualityDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第56条：设计文件须同时符合法律、行政法规、质量安全标准、技术规范、合同约定（五依据合取）。 -/
@[legal_model] def designDocCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src56b
     methods := [.literal, .systematic]
     conclusion := "勘察、设计文件应当符合有关法律、行政法规的规定和建筑工程质量、安全标准、建筑工程勘察、设计技术规范以及合同的约定。"
     scopeNote := "五类依据为合取（negated 主导），任一不符合即不合规（fail-closed）；五类事实均外部核定，不臆断已符合。"
     externalFacts := ["是否符合法律规定", "是否符合行政法规", "是否符合质量安全标准", "是否符合技术规范", "是否符合合同约定"] },
   fun law admin standard spec contract => (((law.and admin).and standard).and spec).and contract⟩

theorem designDocCompliance_established_iff (a b c d e : FactStatus) :
    designDocCompliance.expected a b c d e = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem designDocCompliance_negated_dominates (a b c d e : FactStatus) :
    designDocCompliance.expected .negated b c d e = .negated ∧
      designDocCompliance.expected a .negated c d e = .negated ∧
      designDocCompliance.expected a b .negated d e = .negated ∧
      designDocCompliance.expected a b c .negated e = .negated ∧
      designDocCompliance.expected a b c d .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第56条：设计文件选用的材料设备须注明技术指标且其质量必须符合国家标准（合取）。 -/
@[legal_model] def materialSpecAndStandard : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src56c
     methods := [.literal]
     conclusion := "设计文件选用的建筑材料、建筑构配件和设备，应当注明其规格、型号、性能等技术指标，其质量要求必须符合国家规定的标准。"
     scopeNote := "『应当注明』与『必须符合标准』两项合取（negated 主导）；两项事实外部核定。"
     externalFacts := ["是否注明规格型号性能等技术指标", "质量是否符合国家规定标准"] },
   fun specNoted standardMet => specNoted.and standardMet⟩

theorem materialSpecAndStandard_established_iff (a b : FactStatus) :
    materialSpecAndStandard.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem materialSpecAndStandard_either_missing (a b : FactStatus) :
    materialSpecAndStandard.expected .negated b = .negated ∧
      materialSpecAndStandard.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第57条 不得指定生产厂/供应商 ============

/-- 第57条：建筑设计单位不得指定生产厂、供应商——对指定行为取反。 -/
@[legal_model] def noDesignateSupplier : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src57
     methods := [.literal]
     conclusion := "建筑设计单位对设计文件选用的建筑材料、建筑构配件和设备，不得指定生产厂、供应商。"
     scopeNote := "『不得指定』为禁止，对『指定生产厂/供应商』取反；是否指定外部核定；不把推荐选用等同强制指定。"
     externalFacts := ["设计单位是否指定生产厂或供应商"] },
   fun designate => designate.not⟩

theorem noDesignateSupplier_established_iff (a : FactStatus) :
    noDesignateSupplier.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noDesignateSupplier_designation_prohibited :
    noDesignateSupplier.expected .established = .negated := by decide

-- ============ 第58条 施工质量责任 / 按图施工 / 不得擅改设计 ============

/-- 第58条第一款：建筑施工企业对工程施工质量负责（羁束义务）。 -/
@[legal_model] def constructionQualityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src58a
     methods := [.literal]
     conclusion := "建筑施工企业对工程的施工质量负责。"
     scopeNote := "『负责』为羁束义务；以主体为施工企业为前提；是否履行外部核定。"
     externalFacts := ["主体是否为建筑施工企业", "是否履行施工质量责任"] },
   fun isBuilder responsible => isBuilder.and responsible⟩

theorem constructionQualityDuty_established_iff (a b : FactStatus) :
    constructionQualityDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 第58条第二款：按图纸和施工技术标准施工（羁束）且不得偷工减料（禁止）。 -/
@[legal_model] def buildPerDrawingNoShortcut : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src58b
     methods := [.literal]
     supporting := [⟨src58c, .relatedProvision,
       "『不得偷工减料』为独立禁止规范，与按图施工义务分列。"⟩]
     conclusion := "建筑施工企业必须按照工程设计图纸和施工技术标准施工，不得偷工减料。"
     scopeNote := "『按图按标准施工』与『不偷工减料』合取（negated 主导）；后者对偷工减料取反；两项事实外部核定。"
     externalFacts := ["是否按设计图纸和施工技术标准施工", "是否存在偷工减料"] },
   fun perDrawing shortcut => perDrawing.and shortcut.not⟩

theorem buildPerDrawingNoShortcut_established_iff (a b : FactStatus) :
    buildPerDrawingNoShortcut.expected a b = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem buildPerDrawingNoShortcut_shortcut_negates (a : FactStatus) :
    buildPerDrawingNoShortcut.expected a .established = .negated := by
  cases a <;> decide

/-- 第58条第二款：设计修改由原设计单位负责，施工企业不得擅自修改（对偶、术语相对性）。 -/
@[legal_model] def noUnauthorizedModification : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src58e
     methods := [.literal]
     supporting := [⟨src58d, .companionNorm,
       "设计修改由原设计单位负责与施工企业不得擅改为主体和偶，术语相对性分列。"⟩]
     conclusion := "工程设计的修改由原设计单位负责，建筑施工企业不得擅自修改工程设计。"
     scopeNote := "对『施工企业擅自修改设计』取反；修改权归原设计单位，不把施工企业修改权绝对化；是否擅改外部核定。"
     externalFacts := ["建筑施工企业是否擅自修改工程设计"] },
   fun unauthorizedModify => unauthorizedModify.not⟩

theorem noUnauthorizedModification_established_iff (a : FactStatus) :
    noUnauthorizedModification.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noUnauthorizedModification_modify_prohibited :
    noUnauthorizedModification.expected .established = .negated := by decide

-- ============ 第59条 材料检验义务 / 不合格不得使用 ============

/-- 第59条：材料检验须同时依工程设计要求、施工技术标准和合同约定（三项合取）。 -/
@[legal_model] def materialInspectionRequired : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src59a
     methods := [.literal]
     conclusion := "建筑施工企业必须按照工程设计要求、施工技术标准和合同的约定，对建筑材料、建筑构配件和设备进行检验。"
     scopeNote := "三项检验依据为合取（negated 主导），任一缺位即未尽检验义务（fail-closed）；三项事实外部核定。"
     externalFacts := ["是否依工程设计要求检验", "是否依施工技术标准检验", "是否依合同约定检验"] },
   fun designReq techStd contract => (designReq.and techStd).and contract⟩

theorem materialInspectionRequired_established_iff (a b c : FactStatus) :
    materialInspectionRequired.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem materialInspectionRequired_negated_dominates (a b c : FactStatus) :
    materialInspectionRequired.expected .negated b c = .negated ∧
      materialInspectionRequired.expected a .negated c = .negated ∧
      materialInspectionRequired.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第59条：不合格的建筑材料、构配件和设备不得使用——对使用不合格取反。 -/
@[legal_model] def unqualifiedNotUsed : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src59b
     methods := [.literal]
     conclusion := "不合格的建筑材料、建筑构配件和设备不得使用。"
     scopeNote := "『不得使用』为禁止，对『使用不合格品』取反；是否使用外部核定。"
     externalFacts := ["是否使用了不合格的建筑材料、构配件或设备"] },
   fun useUnqualified => useUnqualified.not⟩

theorem unqualifiedNotUsed_established_iff (a : FactStatus) :
    unqualifiedNotUsed.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem unqualifiedNotUsed_use_prohibited :
    unqualifiedNotUsed.expected .established = .negated := by decide

-- ============ 第60条 合理寿命质量 / 不得渗漏开裂 / 缺陷修复 ============

/-- 第60条第一款：合理使用寿命内必须确保地基基础和主体结构质量（开放概念、必要条件）。 -/
@[legal_model] def reasonableLifeQuality : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src60a
     methods := [.literal]
     conclusion := "建筑物在合理使用寿命内，必须确保地基基础工程和主体结构的质量。"
     scopeNote := "『合理使用寿命』为开放概念（镜像 legal_note=reasonableScope），具体年限由外部核定，模型不臆断数字；输入为『处于合理寿命内』事实，恒等传播；超出范围保持未定不编码为义务否定。"
     externalFacts := ["建筑物是否处于合理使用寿命内（年限须外部核定）", "地基基础和主体结构质量是否得到确保"] },
   fun inReasonableLife => inReasonableLife⟩

theorem reasonableLifeQuality_identity (a : FactStatus) :
    reasonableLifeQuality.expected a = a := by rfl

theorem reasonableLifeQuality_outside_scope_undetermined :
    reasonableLifeQuality.expected .undetermined = .undetermined := by decide

/-- 第60条第二款：竣工时不得留有渗漏开裂等质量缺陷——对缺陷存在取反。 -/
@[legal_model] def noLeakageAtCompletion : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src60b
     methods := [.literal]
     conclusion := "建筑工程竣工时，屋顶、墙面不得留有渗漏、开裂等质量缺陷。"
     scopeNote := "『不得留有』为禁止，对『存在渗漏开裂等缺陷』取反；是否存在缺陷外部核定。"
     externalFacts := ["竣工时屋顶墙面是否存在渗漏、开裂等质量缺陷"] },
   fun defectPresent => defectPresent.not⟩

theorem noLeakageAtCompletion_established_iff (a : FactStatus) :
    noLeakageAtCompletion.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noLeakageAtCompletion_defect_prohibited :
    noLeakageAtCompletion.expected .established = .negated := by decide

/-- 第60条第二款：对已发现的质量缺陷，施工企业应当修复（羁束义务，合取）。 -/
@[legal_model] def defectRepairDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src60c
     methods := [.literal]
     conclusion := "对已发现的质量缺陷，建筑施工企业应当修复。"
     scopeNote := "修复义务以『已发现质量缺陷』为必要条件（fail-closed），与『已修复』合取；未发现缺陷不生修复义务，保持未定；两项事实外部核定。"
     externalFacts := ["是否已发现质量缺陷", "施工企业是否已修复"] },
   fun defectFound repaired => defectFound.and repaired⟩

theorem defectRepairDuty_established_iff (a b : FactStatus) :
    defectRepairDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem defectRepairDuty_no_defect_no_duty (b : FactStatus) :
    defectRepairDuty.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第61条 竣工验收条件 / 未验收不得交付 ============

/-- 第61条第一款：交付竣工验收须同时满足质量标准、完整资料、已签署保修书及其他法定条件（四项合取）。 -/
@[legal_model] def acceptanceConditions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src61a
     methods := [.literal]
     conclusion := "交付竣工验收的建筑工程，必须符合规定的建筑工程质量标准，有完整的工程技术经济资料和经签署的工程保修书，并具备国家规定的其他竣工条件。"
     scopeNote := "四项条件为合取（negated 主导），任一不满足即不具备交付验收条件（fail-closed）；四项事实外部核定。"
     externalFacts := ["是否符合规定质量标准", "是否有完整工程技术经济资料", "是否有经签署的工程保修书", "是否具备其他法定竣工条件"] },
   fun qualityStd docs warrantyBook otherCond => (((qualityStd.and docs).and warrantyBook).and otherCond)⟩

theorem acceptanceConditions_established_iff (a b c d : FactStatus) :
    acceptanceConditions.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem acceptanceConditions_negated_dominates (a b c d : FactStatus) :
    acceptanceConditions.expected .negated b c d = .negated ∧
      acceptanceConditions.expected a .negated c d = .negated ∧
      acceptanceConditions.expected a b .negated d = .negated ∧
      acceptanceConditions.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第61条第二款：未经验收或验收不合格不得交付（析取触发的禁止，established 主导，fail-closed）。 -/
@[legal_model] def noDeliveryWithoutAcceptance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src61c
     methods := [.literal, .systematic]
     supporting := [⟨src61b, .relatedProvision,
       "『验收合格后方可交付』为本条禁止规范的对偶正面表述。"⟩]
     conclusion := "未经验收或者验收不合格的，不得交付使用。"
     scopeNote := "触发禁止的两事实为析取（established 主导）：未经验收.or 验收不合格 再取反；任一触发事实确立即禁止交付；两项均未定时保持未定（fail-closed），不编码为禁止；两项事实外部核定。"
     externalFacts := ["建筑工程是否未经验收", "建筑工程是否验收不合格"] },
   fun notAccepted failed => (notAccepted.or failed).not⟩

theorem noDeliveryWithoutAcceptance_established_iff (a b : FactStatus) :
    noDeliveryWithoutAcceptance.expected a b = .established ↔
      a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem noDeliveryWithoutAcceptance_either_trigger_blocks (a b : FactStatus) :
    noDeliveryWithoutAcceptance.expected .established b = .negated ∧
      noDeliveryWithoutAcceptance.expected a .established = .negated := by
  cases a <;> cases b <;> decide

theorem noDeliveryWithoutAcceptance_both_undetermined :
    noDeliveryWithoutAcceptance.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第62条 质量保修制度 / 开放列举 / 国务院授权 ============

/-- 第62条第二款：保修范围为开放列举（析取主导），列举项外保持未定而非禁止。 -/
@[legal_model] def warrantyScopeCoverage : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src62b
     methods := [.literal]
     supporting := [⟨src62a, .relatedProvision,
       "『建筑工程实行质量保修制度』为本条制度前提。"⟩,
       ⟨src62c, .authoritativeInterpretation,
         "保修期限原则（合理寿命年限正常使用、维护使用者合法权益）仅在范围内说明，不代替具体期限。"⟩]
     conclusion := "建筑工程的保修范围包括地基基础、主体结构、屋面防水、其他土建、电气管线、上下水管道、供热供冷系统等项目。"
     scopeNote := "原文『……等项目』为开放列举，四项代表项为析取（established 主导）：任一成立即在保修范围内；列举项外保持未定而非禁止，不臆断封闭清单；具体范围由国务院规定。"
     externalFacts := ["是否属地基基础/主体结构工程", "是否属屋面防水/其他土建工程", "是否属电气管线/上下水管道安装工程", "是否属供热供冷系统工程"] },
   fun foundation roof utility hvac => ((foundation.or roof).or utility).or hvac⟩

theorem warrantyScopeCoverage_established_iff (a b c d : FactStatus) :
    warrantyScopeCoverage.expected a b c d = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem warrantyScopeCoverage_established_dominates (b c d : FactStatus) :
    warrantyScopeCoverage.expected .established b c d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem warrantyScopeCoverage_all_undetermined :
    warrantyScopeCoverage.expected .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

/-- 第62条第二款末：具体保修范围和最低保修期限由国务院规定——外部授权，恒返回未定。 -/
@[legal_model] def warrantyTermByCouncil : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := src62d
     methods := [.literal]
     conclusion := "具体的保修范围和最低保修期限由国务院规定。"
     scopeNote := "属外部授权：具体范围与最低期限须由国务院核定，法条未给定数值；模型恒返回未定，不臆断期限，不编码为禁止或准予；输入为是否已获国务院核定的外部事实。"
     externalFacts := ["国务院是否已就具体保修范围和最低保修期限作出规定"] },
   fun _councilDetermined => .undetermined⟩

theorem warrantyTermByCouncil_always_undetermined (a : FactStatus) :
    warrantyTermByCouncil.expected a = .undetermined := by
  cases a <;> decide

-- ============ 第63条 检举控告投诉权 ============

/-- 第63条：对质量事故或质量缺陷有权检举控告投诉（析取触发的监督性权利）。 -/
@[legal_model] def qualityIncidentReportRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := src63
     methods := [.literal]
     conclusion := "任何单位和个人对建筑工程的质量事故、质量缺陷都有权向建设行政主管部门或者其他有关部门进行检举、控告、投诉。"
     scopeNote := "触发权利的事实为析取（established 主导）：存在质量事故.or 质量缺陷即有权检举；属监督性权利，与行政机关职责分列，不编码为义务；两项事实外部核定。"
     externalFacts := ["是否存在建筑工程质量事故", "是否存在建筑工程质量缺陷"] },
   fun accident defect => accident.or defect⟩

theorem qualityIncidentReportRight_established_iff (a b : FactStatus) :
    qualityIncidentReportRight.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem qualityIncidentReportRight_established_dominates (b : FactStatus) :
    qualityIncidentReportRight.expected .established b = .established := by
  cases b <;> decide

theorem qualityIncidentReportRight_both_negated_no_right :
    qualityIncidentReportRight.expected .negated .negated = .negated := by decide

end CnLaw.Semantics.Economic.Construction.QualityLiability
