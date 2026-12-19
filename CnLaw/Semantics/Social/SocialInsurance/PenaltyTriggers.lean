import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社会保险法》第84、85、87、88、89、90、91、92、93、94条 · 法律责任触发、罚款幅度与处置分流

2010年10月28日通过，2018年12月29日修正施行文本
（版本键2018-12-29），全法共98条。原文逐字核对仓库
固定镜像的逐条规范层（CnLawNational.N.Social.S020）。

本专题只核十条：第84条不办理登记的责令改正与两项
罚款；第85条拒不出具证明的转致处理；第87、88条
骗取基金支出与待遇的退回、罚款及解除协议、吊销
资格分流；第89条经办机构列举行为的改正、赔偿与
处分；第90条擅自更改基数、费率的追缴、退还与处分；
第91条隐匿、转移、侵占、挪用基金或者违规投资运营
的追回、没收与处分；第92条泄露信息的处分与赔偿；
第93条国家工作人员失职处分；第94条刑事责任。
既有登记仅第41条，不重证；第86条未按时足额缴费
已有既有模块建模，不在本专题内；第95至97条参加
保险与被征地农民安排、第98条施行不在本专题内，
施行条款不另写本地日期比较。

第89条引文在仓库固定镜像中止于冒号，列举行为不在
镜像规范层中逐项展开，故以「有列举行为之一」为单一
外部事实入参、不编码列举穷尽、不编造镜像外文字，
在范围说明中写明。罚款金额以人民币分整数计，区间
含本数；倍数罚款的基数非正或罚款为负保留未定、
不落入否定分支、也不污染无关触发结论。

并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 84, "1"⟩, "用人单位不办理社会保险登记的，由社会保险行政部门责令限期改正；逾期不改正的，对用人单位处应缴社会保险费数额一倍以上三倍以下的罚款，对其直接负责的主管人员和其他直接责任人员处五百元以上三千元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "用人单位不办理社会保险登记时触发责令限期改正；逾期不改正时另触发对用人单位与对直接负责的主管人员和其他直接责任人员的罚款。"
     scopeNote := "只核第84条责令限期改正、用人单位罚款、责任人员罚款三项，依次为第一至第三项结论；两项罚款金额区间合规另由 article84FineEmployer 与 article84FinePersonnel 核对，期限长度与改正认定不在本结论内。"
     externalFacts := ["用人单位是否不办理社会保险登记", "是否逾期不改正"] },
   fun noRegistration overdueNotCorrected => ⟨noRegistration, (noRegistration.and overdueNotCorrected), (noRegistration.and overdueNotCorrected)⟩⟩

theorem article84_established :
    (article84.expected .established .established).firstTrigger = .established ∧
      (article84.expected .established .established).secondTrigger = .established ∧
      (article84.expected .established .established).thirdTrigger = .established := by
  decide

theorem article84_gates :
    (article84.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article84.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article84.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article84.expected .negated .negated).firstTrigger = .negated ∧
      (article84.expected .negated .negated).secondTrigger = .negated ∧
      (article84.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article84_characterization (noRegistration : FactStatus) (overdueNotCorrected : FactStatus) :
    ((article84.expected noRegistration overdueNotCorrected).firstTrigger = .established ↔ noRegistration = .established) ∧
      ((article84.expected noRegistration overdueNotCorrected).secondTrigger = .established ↔ (noRegistration = .established ∧ overdueNotCorrected = .established)) ∧
      ((article84.expected noRegistration overdueNotCorrected).thirdTrigger = .established ↔ (noRegistration = .established ∧ overdueNotCorrected = .established)) := by
  simp [article84, factStatus_and_established_iff]

@[legal_model] def article84FineEmployer :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 84, "1"⟩, "对用人单位处应缴社会保险费数额一倍以上三倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在应缴社会保险费数额一倍以上三倍以下时，幅度合规确立；恰达一倍与三倍均在内。"
     scopeNote := "只核第84条用人单位罚款区间的金额合规；应缴数额与拟定罚款以人民币分整数入参，应缴数额非正或罚款为负保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["应缴社会保险费数额（人民币分）", "拟定罚款金额（人民币分）"] },
   fun baseCents fineCents => if baseCents ≤ 0 ∨ fineCents < 0 then .undetermined else if 1 * baseCents ≤ fineCents ∧ fineCents ≤ 3 * baseCents then .established else .negated⟩

theorem article84FineEmployer_established :
    article84FineEmployer.expected 10000 10000 = .established ∧
      article84FineEmployer.expected 10000 30000 = .established := by
  decide

theorem article84FineEmployer_gates :
    article84FineEmployer.expected 0 10000 = .undetermined ∧
      article84FineEmployer.expected (-1) 10000 = .undetermined ∧
      article84FineEmployer.expected 10000 (-1) = .undetermined ∧
      article84FineEmployer.expected 10000 9999 = .negated ∧
      article84FineEmployer.expected 10000 30001 = .negated := by
  decide

theorem article84FineEmployer_characterization (baseCents fineCents : Int)
    (hbase : 0 < baseCents) (hfine : 0 ≤ fineCents) :
    (article84FineEmployer.expected baseCents fineCents = .established ↔
      1 * baseCents ≤ fineCents ∧ fineCents ≤ 3 * baseCents) := by
  have h : ¬ (baseCents ≤ 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 1 * baseCents ≤ fineCents ∧ fineCents ≤ 3 * baseCents <;> simp [article84FineEmployer, h, h1]

@[legal_model] def article84FinePersonnel :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 84, "1"⟩, "对其直接负责的主管人员和其他直接责任人员处五百元以上三千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五百元以上三千元以下时，幅度合规确立；恰达五百元与三千元均在内。"
     scopeNote := "只核第84条责任人员罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，责任人员认定与是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 50000 ≤ fineCents ∧ fineCents ≤ 300000 then .established else .negated⟩

theorem article84FinePersonnel_established :
    article84FinePersonnel.expected 50000 = .established ∧
      article84FinePersonnel.expected 300000 = .established := by
  decide

theorem article84FinePersonnel_gates :
    article84FinePersonnel.expected (-1) = .undetermined ∧
      article84FinePersonnel.expected 0 = .negated ∧
      article84FinePersonnel.expected 49999 = .negated ∧
      article84FinePersonnel.expected 300001 = .negated := by
  decide

theorem article84FinePersonnel_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article84FinePersonnel.expected fineCents = .established ↔ 50000 ≤ fineCents ∧ fineCents ≤ 300000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 50000 ≤ fineCents ∧ fineCents ≤ 300000 <;> simp [article84FinePersonnel, h, h1]

@[legal_model] def article85 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 85, "1"⟩, "用人单位拒不出具终止或者解除劳动关系证明的，依照《中华人民共和国劳动合同法》的规定处理。"⟩
     methods := [.literal]
     conclusion := "用人单位拒不出具终止劳动关系证明或者解除劳动关系证明任一确立时，触发依照劳动合同法规定处理。"
     scopeNote := "只核第85条转致处理触发；终止与解除两类证明逐项独立入参、任一确立即触发，劳动合同法下的具体处理内容不在本结论内。"
     externalFacts := ["用人单位是否拒不出具终止劳动关系证明", "用人单位是否拒不出具解除劳动关系证明"] },
   fun refuseTerminationProof refuseDissolutionProof => (refuseTerminationProof.or refuseDissolutionProof)⟩

theorem article85_established :
    article85.expected .established .established = .established := by
  decide

theorem article85_gates :
    article85.expected .undetermined .undetermined = .undetermined ∧
      article85.expected .negated .negated = .negated := by
  decide

theorem article85_characterization (refuseTerminationProof : FactStatus) (refuseDissolutionProof : FactStatus) :
    (article85.expected refuseTerminationProof refuseDissolutionProof = .established ↔ (refuseTerminationProof = .established ∨ refuseDissolutionProof = .established)) := by
  simp [article85, factStatus_or_established_iff]

@[legal_model] def article87 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 87, "1"⟩, "社会保险经办机构以及医疗机构、药品经营单位等社会保险服务机构以欺诈、伪造证明材料或者其他手段骗取社会保险基金支出的，由社会保险行政部门责令退回骗取的社会保险金，处骗取金额二倍以上五倍以下的罚款；属于社会保险服务机构的，解除服务协议；直接负责的主管人员和其他直接责任人员有执业资格的，依法吊销其执业资格。"⟩
     methods := [.literal]
     conclusion := "法定主体以欺诈、伪造证明材料或者其他手段任一骗取社会保险基金支出时，触发责令退回与罚款；属于社会保险服务机构时另触发解除服务协议，责任人员有执业资格时另触发依法吊销执业资格。"
     scopeNote := "只核第87条责令退回、罚款、解除服务协议、吊销执业资格四项，依次为第一至第四项结论；欺诈、伪造证明材料、其他手段逐项独立入参，罚款金额区间合规另由 article87Fine 核对，主体类别与资格认定不在本结论内。"
     externalFacts := ["是否为社会保险经办机构或者医疗机构、药品经营单位等社会保险服务机构", "是否以欺诈手段骗取社会保险基金支出", "是否以伪造证明材料手段骗取社会保险基金支出", "是否以其他手段骗取社会保险基金支出", "是否属于社会保险服务机构", "直接负责的主管人员和其他直接责任人员是否有执业资格"] },
   fun statutorySubject fraud forgedMaterials otherMeans isServiceInstitution hasQualification => ⟨(statutorySubject.and ((fraud.or forgedMaterials).or otherMeans)), (statutorySubject.and ((fraud.or forgedMaterials).or otherMeans)), ((statutorySubject.and ((fraud.or forgedMaterials).or otherMeans)).and isServiceInstitution), ((statutorySubject.and ((fraud.or forgedMaterials).or otherMeans)).and hasQualification)⟩⟩

theorem article87_established :
    (article87.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article87.expected .established .established .established .established .established .established).secondTrigger = .established ∧
      (article87.expected .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article87.expected .established .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article87_gates :
    (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article87.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article87.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article87.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article87.expected .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article87.expected .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article87_characterization (statutorySubject : FactStatus) (fraud : FactStatus) (forgedMaterials : FactStatus) (otherMeans : FactStatus) (isServiceInstitution : FactStatus) (hasQualification : FactStatus) :
    ((article87.expected statutorySubject fraud forgedMaterials otherMeans isServiceInstitution hasQualification).firstTrigger = .established ↔ (statutorySubject = .established ∧ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established))) ∧
      ((article87.expected statutorySubject fraud forgedMaterials otherMeans isServiceInstitution hasQualification).secondTrigger = .established ↔ (statutorySubject = .established ∧ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established))) ∧
      ((article87.expected statutorySubject fraud forgedMaterials otherMeans isServiceInstitution hasQualification).thirdTrigger = .established ↔ (statutorySubject = .established ∧ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established) ∧ isServiceInstitution = .established)) ∧
      ((article87.expected statutorySubject fraud forgedMaterials otherMeans isServiceInstitution hasQualification).fourthTrigger = .established ↔ (statutorySubject = .established ∧ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established) ∧ hasQualification = .established)) := by
  simp [article87, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article87Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 87, "1"⟩, "处骗取金额二倍以上五倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在骗取金额二倍以上五倍以下时，幅度合规确立；恰达二倍与五倍均在内。"
     scopeNote := "只核第87条罚款区间的金额合规；骗取金额与拟定罚款以人民币分整数入参，骗取金额非正或罚款为负保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["骗取金额（人民币分）", "拟定罚款金额（人民币分）"] },
   fun baseCents fineCents => if baseCents ≤ 0 ∨ fineCents < 0 then .undetermined else if 2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents then .established else .negated⟩

theorem article87Fine_established :
    article87Fine.expected 10000 20000 = .established ∧
      article87Fine.expected 10000 50000 = .established := by
  decide

theorem article87Fine_gates :
    article87Fine.expected 0 10000 = .undetermined ∧
      article87Fine.expected (-1) 10000 = .undetermined ∧
      article87Fine.expected 10000 (-1) = .undetermined ∧
      article87Fine.expected 10000 19999 = .negated ∧
      article87Fine.expected 10000 50001 = .negated := by
  decide

theorem article87Fine_characterization (baseCents fineCents : Int)
    (hbase : 0 < baseCents) (hfine : 0 ≤ fineCents) :
    (article87Fine.expected baseCents fineCents = .established ↔
      2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents) := by
  have h : ¬ (baseCents ≤ 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents <;> simp [article87Fine, h, h1]

@[legal_model] def article88 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 88, "1"⟩, "以欺诈、伪造证明材料或者其他手段骗取社会保险待遇的，由社会保险行政部门责令退回骗取的社会保险金，处骗取金额二倍以上五倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "以欺诈、伪造证明材料或者其他手段任一骗取社会保险待遇时，触发责令退回骗取的社会保险金与罚款。"
     scopeNote := "只核第88条责令退回与罚款两项，依次为第一、第二项结论；三种手段逐项独立入参，罚款金额区间合规另由 article88Fine 核对，待遇骗取认定不在本结论内。"
     externalFacts := ["是否以欺诈手段骗取社会保险待遇", "是否以伪造证明材料手段骗取社会保险待遇", "是否以其他手段骗取社会保险待遇"] },
   fun fraud forgedMaterials otherMeans => ⟨((fraud.or forgedMaterials).or otherMeans), ((fraud.or forgedMaterials).or otherMeans)⟩⟩

theorem article88_established :
    (article88.expected .established .established .established).firstTrigger = .established ∧
      (article88.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article88_gates :
    (article88.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article88.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article88.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article88.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article88_characterization (fraud : FactStatus) (forgedMaterials : FactStatus) (otherMeans : FactStatus) :
    ((article88.expected fraud forgedMaterials otherMeans).firstTrigger = .established ↔ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established)) ∧
      ((article88.expected fraud forgedMaterials otherMeans).secondTrigger = .established ↔ (fraud = .established ∨ forgedMaterials = .established ∨ otherMeans = .established)) := by
  simp [article88, factStatus_or_established_iff, or_assoc]

@[legal_model] def article88Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 88, "1"⟩, "处骗取金额二倍以上五倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在骗取金额二倍以上五倍以下时，幅度合规确立；恰达二倍与五倍均在内。"
     scopeNote := "只核第88条罚款区间的金额合规；骗取金额与拟定罚款以人民币分整数入参，骗取金额非正或罚款为负保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["骗取金额（人民币分）", "拟定罚款金额（人民币分）"] },
   fun baseCents fineCents => if baseCents ≤ 0 ∨ fineCents < 0 then .undetermined else if 2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents then .established else .negated⟩

theorem article88Fine_established :
    article88Fine.expected 10000 20000 = .established ∧
      article88Fine.expected 10000 50000 = .established := by
  decide

theorem article88Fine_gates :
    article88Fine.expected 0 10000 = .undetermined ∧
      article88Fine.expected (-1) 10000 = .undetermined ∧
      article88Fine.expected 10000 (-1) = .undetermined ∧
      article88Fine.expected 10000 19999 = .negated ∧
      article88Fine.expected 10000 50001 = .negated := by
  decide

theorem article88Fine_characterization (baseCents fineCents : Int)
    (hbase : 0 < baseCents) (hfine : 0 ≤ fineCents) :
    (article88Fine.expected baseCents fineCents = .established ↔
      2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents) := by
  have h : ¬ (baseCents ≤ 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 2 * baseCents ≤ fineCents ∧ fineCents ≤ 5 * baseCents <;> simp [article88Fine, h, h1]

@[legal_model] def article89 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 89, "1"⟩, "社会保险经办机构及其工作人员有下列行为之一的，由社会保险行政部门责令改正；给社会保险基金、用人单位或者个人造成损失的，依法承担赔偿责任；对直接负责的主管人员和其他直接责任人员依法给予处分："⟩
     methods := [.literal]
     conclusion := "社会保险经办机构及其工作人员有列举行为之一时，触发责令改正与对责任人员的处分；造成损失时另触发依法承担赔偿责任。"
     scopeNote := "只核第89条责令改正、赔偿责任、处分三项，依次为第一至第三项结论；仓库固定镜像本条引文止于冒号，列举行为不在镜像规范层中逐项展开，故以「有列举行为之一」为单一外部事实入参、不编码列举穷尽、不编造镜像外文字，损失数额与处分档次不在本结论内。"
     externalFacts := ["社会保险经办机构及其工作人员是否有本条列举行为之一", "是否给社会保险基金、用人单位或者个人造成损失"] },
   fun listedBehavior lossCaused => ⟨listedBehavior, (listedBehavior.and lossCaused), listedBehavior⟩⟩

theorem article89_established :
    (article89.expected .established .established).firstTrigger = .established ∧
      (article89.expected .established .established).secondTrigger = .established ∧
      (article89.expected .established .established).thirdTrigger = .established := by
  decide

theorem article89_gates :
    (article89.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article89.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article89.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article89.expected .negated .negated).firstTrigger = .negated ∧
      (article89.expected .negated .negated).secondTrigger = .negated ∧
      (article89.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article89_characterization (listedBehavior : FactStatus) (lossCaused : FactStatus) :
    ((article89.expected listedBehavior lossCaused).firstTrigger = .established ↔ listedBehavior = .established) ∧
      ((article89.expected listedBehavior lossCaused).secondTrigger = .established ↔ (listedBehavior = .established ∧ lossCaused = .established)) ∧
      ((article89.expected listedBehavior lossCaused).thirdTrigger = .established ↔ listedBehavior = .established) := by
  simp [article89, factStatus_and_established_iff]

@[legal_model] def article90 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 90, "1"⟩, "社会保险费征收机构擅自更改社会保险费缴费基数、费率，导致少收或者多收社会保险费的，由有关行政部门责令其追缴应当缴纳的社会保险费或者退还不应当缴纳的社会保险费；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "社会保险费征收机构擅自更改缴费基数或者费率并导致少收时触发追缴，导致多收时触发退还；任一方向确立时另触发对责任人员的处分。"
     scopeNote := "只核第90条追缴、退还、处分三项，依次为第一至第三项结论；更改基数与更改费率、少收与多收逐项独立入参，追缴或者退还数额不在本结论内。"
     externalFacts := ["社会保险费征收机构是否擅自更改社会保险费缴费基数", "社会保险费征收机构是否擅自更改社会保险费费率", "是否导致少收社会保险费", "是否导致多收社会保险费"] },
   fun changeBase changeRate underCollected overCollected => ⟨((changeBase.or changeRate).and underCollected), ((changeBase.or changeRate).and overCollected), ((changeBase.or changeRate).and (underCollected.or overCollected))⟩⟩

theorem article90_established :
    (article90.expected .established .established .established .established).firstTrigger = .established ∧
      (article90.expected .established .established .established .established).secondTrigger = .established ∧
      (article90.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article90_gates :
    (article90.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article90.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article90.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article90.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article90.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article90.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article90_characterization (changeBase : FactStatus) (changeRate : FactStatus) (underCollected : FactStatus) (overCollected : FactStatus) :
    ((article90.expected changeBase changeRate underCollected overCollected).firstTrigger = .established ↔ ((changeBase = .established ∨ changeRate = .established) ∧ underCollected = .established)) ∧
      ((article90.expected changeBase changeRate underCollected overCollected).secondTrigger = .established ↔ ((changeBase = .established ∨ changeRate = .established) ∧ overCollected = .established)) ∧
      ((article90.expected changeBase changeRate underCollected overCollected).thirdTrigger = .established ↔ ((changeBase = .established ∨ changeRate = .established) ∧ (underCollected = .established ∨ overCollected = .established))) := by
  simp [article90, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article91 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 91, "1"⟩, "违反本法规定，隐匿、转移、侵占、挪用社会保险基金或者违规投资运营的，由社会保险行政部门、财政部门、审计机关责令追回；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "隐匿、转移、侵占、挪用社会保险基金或者违规投资运营任一确立时，触发责令追回与对责任人员的处分；有违法所得时另触发没收违法所得。"
     scopeNote := "只核第91条责令追回、没收违法所得、处分三项，依次为第一至第三项结论；五类行为逐项独立入参，追回与没收数额、处分档次不在本结论内。"
     externalFacts := ["是否违反本法规定隐匿社会保险基金", "是否违反本法规定转移社会保险基金", "是否违反本法规定侵占社会保险基金", "是否违反本法规定挪用社会保险基金", "是否违反本法规定违规投资运营", "是否有违法所得"] },
   fun conceal transfer occupy embezzle irregularInvestment illegalGains => ⟨((((conceal.or transfer).or occupy).or embezzle).or irregularInvestment), (((((conceal.or transfer).or occupy).or embezzle).or irregularInvestment).and illegalGains), ((((conceal.or transfer).or occupy).or embezzle).or irregularInvestment)⟩⟩

theorem article91_established :
    (article91.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article91.expected .established .established .established .established .established .established).secondTrigger = .established ∧
      (article91.expected .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article91_gates :
    (article91.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article91.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article91.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article91.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article91.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article91.expected .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article91_characterization (conceal : FactStatus) (transfer : FactStatus) (occupy : FactStatus) (embezzle : FactStatus) (irregularInvestment : FactStatus) (illegalGains : FactStatus) :
    ((article91.expected conceal transfer occupy embezzle irregularInvestment illegalGains).firstTrigger = .established ↔ (conceal = .established ∨ transfer = .established ∨ occupy = .established ∨ embezzle = .established ∨ irregularInvestment = .established)) ∧
      ((article91.expected conceal transfer occupy embezzle irregularInvestment illegalGains).secondTrigger = .established ↔ ((conceal = .established ∨ transfer = .established ∨ occupy = .established ∨ embezzle = .established ∨ irregularInvestment = .established) ∧ illegalGains = .established)) ∧
      ((article91.expected conceal transfer occupy embezzle irregularInvestment illegalGains).thirdTrigger = .established ↔ (conceal = .established ∨ transfer = .established ∨ occupy = .established ∨ embezzle = .established ∨ irregularInvestment = .established)) := by
  simp [article91, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article92 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 92, "1"⟩, "社会保险行政部门和其他有关行政部门、社会保险经办机构、社会保险费征收机构及其工作人员泄露用人单位和个人信息的，对直接负责的主管人员和其他直接责任人员依法给予处分；给用人单位或者个人造成损失的，应当承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "法定主体泄露用人单位信息或者个人信息任一确立时，触发对责任人员的处分；造成损失时另触发赔偿责任。"
     scopeNote := "只核第92条处分与赔偿责任两项，依次为第一、第二项结论；五类主体与两类信息逐项独立入参，损失数额与处分档次不在本结论内。"
     externalFacts := ["是否为社会保险行政部门", "是否为其他有关行政部门", "是否为社会保险经办机构", "是否为社会保险费征收机构", "是否为上述部门、机构的工作人员", "是否泄露用人单位信息", "是否泄露个人信息", "是否给用人单位或者个人造成损失"] },
   fun adminDept otherDept agency collectionAgency staff leakEmployerInfo leakPersonalInfo lossCaused => ⟨(((((adminDept.or otherDept).or agency).or collectionAgency).or staff).and (leakEmployerInfo.or leakPersonalInfo)), ((((((adminDept.or otherDept).or agency).or collectionAgency).or staff).and (leakEmployerInfo.or leakPersonalInfo)).and lossCaused)⟩⟩

theorem article92_established :
    (article92.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article92.expected .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article92_gates :
    (article92.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article92.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article92.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article92.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article92_characterization (adminDept : FactStatus) (otherDept : FactStatus) (agency : FactStatus) (collectionAgency : FactStatus) (staff : FactStatus) (leakEmployerInfo : FactStatus) (leakPersonalInfo : FactStatus) (lossCaused : FactStatus) :
    ((article92.expected adminDept otherDept agency collectionAgency staff leakEmployerInfo leakPersonalInfo lossCaused).firstTrigger = .established ↔ ((adminDept = .established ∨ otherDept = .established ∨ agency = .established ∨ collectionAgency = .established ∨ staff = .established) ∧ (leakEmployerInfo = .established ∨ leakPersonalInfo = .established))) ∧
      ((article92.expected adminDept otherDept agency collectionAgency staff leakEmployerInfo leakPersonalInfo lossCaused).secondTrigger = .established ↔ (((adminDept = .established ∨ otherDept = .established ∨ agency = .established ∨ collectionAgency = .established ∨ staff = .established) ∧ (leakEmployerInfo = .established ∨ leakPersonalInfo = .established)) ∧ lossCaused = .established)) := by
  simp [article92, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article93 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 93, "1"⟩, "国家工作人员在社会保险管理、监督工作中滥用职权、玩忽职守、徇私舞弊的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "国家工作人员在社会保险管理、监督工作中滥用职权、玩忽职守、徇私舞弊任一确立时，触发依法给予处分。"
     scopeNote := "只核第93条处分触发；主体、工作场合与三类行为分别入参，三类行为逐项独立，处分档次不在本结论内。"
     externalFacts := ["是否为国家工作人员", "是否在社会保险管理、监督工作中", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊"] },
   fun stateWorker inWork abusePower neglectDuty favoritism => ((stateWorker.and inWork).and ((abusePower.or neglectDuty).or favoritism))⟩

theorem article93_established :
    article93.expected .established .established .established .established .established = .established := by
  decide

theorem article93_gates :
    article93.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article93.expected .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article93_characterization (stateWorker : FactStatus) (inWork : FactStatus) (abusePower : FactStatus) (neglectDuty : FactStatus) (favoritism : FactStatus) :
    (article93.expected stateWorker inWork abusePower neglectDuty favoritism = .established ↔ (stateWorker = .established ∧ inWork = .established ∧ (abusePower = .established ∨ neglectDuty = .established ∨ favoritism = .established))) := by
  simp [article93, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article94 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_020", "2018-12-29", 94, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定且构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第94条刑事责任触发两项合取；罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violation constitutesCrime => (violation.and constitutesCrime)⟩

theorem article94_established :
    article94.expected .established .established = .established := by
  decide

theorem article94_gates :
    article94.expected .undetermined .undetermined = .undetermined ∧
      article94.expected .negated .negated = .negated := by
  decide

theorem article94_characterization (violation : FactStatus) (constitutesCrime : FactStatus) :
    (article94.expected violation constitutesCrime = .established ↔ (violation = .established ∧ constitutesCrime = .established)) := by
  simp [article94, factStatus_and_established_iff]

end CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers
