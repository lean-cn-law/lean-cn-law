import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《促进科技成果转化法》第47至51条：弄虚作假、欺骗、侵占成果与违反保密义务的法律责任

本文件逐条核对 2015-10-01 修正的《中华人民共和国促进科技成果转化法》第47、48、49、50、51条。

- 第47条：在科技成果转化活动中弄虚作假、骗取奖励荣誉或非法利益的行政、民事与刑事责任；
- 第48条第1款：科技服务机构及其从业人员虚假信息或串通欺骗当事人的责令、吊照、民事与刑事责任；
- 第48条第2款：泄露国家秘密或者当事人商业秘密的转致责任；
- 第49条：科学技术行政部门等及其工作人员滥用职权、玩忽职守、徇私舞弊的处分与刑事责任；
- 第50条：以唆使窃取、利诱胁迫等手段侵占他人科技成果的民事赔偿、可处罚款与刑事责任；
- 第51条：职工未经允许泄露技术秘密、擅自转让职务科技成果，以及离职离休退休后违反协议从事相同转化活动致损的赔偿与刑事责任。

各模型以 `FactStatus` 三态表示事实要件（已确认、已否定、未定），用强 Kleene ∧/∨ 合成。
附条件要件（如“造成经济损失”“情节严重”“构成犯罪”）为未定时，相应附随后果保持未定。
-/

namespace CnLaw.Semantics.TechnologyTransfer.Liability

open CnLaw CnLaw.Organization

/-! ## 第47条 弄虚作假骗取奖励荣誉或非法利益 -/

/-- 第47条的三条责任通道：责令改正与处罚、民事赔偿、刑事责任。 -/
@[legal_model] structure FraudGainLiability where
  /-- 责令改正、取消奖励和荣誉称号、没收违法所得并处罚款 -/
  rectification : FactStatus
  /-- 给他人造成经济损失时的民事赔偿责任 -/
  civilDamages : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def fraudGain :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FraudGainLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 47, "1"⟩,
       "违反本法规定，在科技成果转化活动中弄虚作假，采取欺骗手段，骗取奖励和荣誉称号、诈骗钱财、非法牟利的，由政府有关部门依照管理职责责令改正，取消该奖励和荣誉称号，没收违法所得，并处以罚款。给他人造成经济损失的，依法承担民事赔偿责任。构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "在科技成果转化活动中弄虚作假并骗取奖励荣誉、诈骗钱财或非法牟利的，触发责令改正、取消奖励和荣誉称号、没收违法所得并处罚款；给他人造成经济损失的另担民事赔偿；构成犯罪的另担刑事责任。"
     scopeNote := "只核第47条责令改正与处罚、民事赔偿、刑事责任三条通道的触发要件，不核定罚款或赔偿数额、罪名与作出决定的机关。"
     externalFacts := [
       "在科技成果转化活动中弄虚作假、采取欺骗手段的事实",
       "骗取奖励和荣誉称号、诈骗钱财或者非法牟利的事实",
       "给他人造成经济损失的事实",
       "是否构成犯罪"
     ] },
   fun deceive gain loss crime =>
     let conduct := deceive.and gain
     { rectification := conduct
       civilDamages := conduct.and loss
       criminalLiability := conduct.and crime }⟩

theorem fraud_gain_rectification_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).rectification = .established ↔
      deceive = .established ∧ gain = .established := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_rectification_negated_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).rectification = .negated ↔
      deceive = .negated ∨ gain = .negated := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_rectification_undetermined_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).rectification = .undetermined ↔
      deceive ≠ .negated ∧ gain ≠ .negated ∧
        (deceive = .undetermined ∨ gain = .undetermined) := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_civil_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).civilDamages = .established ↔
      deceive = .established ∧ gain = .established ∧ loss = .established := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_civil_negated_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).civilDamages = .negated ↔
      deceive = .negated ∨ gain = .negated ∨ loss = .negated := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_civil_undetermined_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).civilDamages = .undetermined ↔
      deceive ≠ .negated ∧ gain ≠ .negated ∧ loss ≠ .negated ∧
        (deceive = .undetermined ∨ gain = .undetermined ∨ loss = .undetermined) := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_criminal_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).criminalLiability = .established ↔
      deceive = .established ∧ gain = .established ∧ crime = .established := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_criminal_negated_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).criminalLiability = .negated ↔
      deceive = .negated ∨ gain = .negated ∨ crime = .negated := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_criminal_undetermined_iff (deceive gain loss crime : FactStatus) :
    (fraudGain.expected deceive gain loss crime).criminalLiability = .undetermined ↔
      deceive ≠ .negated ∧ gain ≠ .negated ∧ crime ≠ .negated ∧
        (deceive = .undetermined ∨ gain = .undetermined ∨ crime = .undetermined) := by
  cases deceive <;> cases gain <;> cases loss <;> cases crime <;> decide

theorem fraud_gain_rectification_boundaries :
    (fraudGain.expected .established .established .established .established).rectification = .established ∧
    (fraudGain.expected .established .established .negated .negated).rectification = .established ∧
    (fraudGain.expected .established .undetermined .established .established).rectification = .undetermined ∧
    (fraudGain.expected .negated .established .established .established).rectification = .negated := by
  decide

theorem fraud_gain_civil_boundaries :
    (fraudGain.expected .established .established .established .negated).civilDamages = .established ∧
    (fraudGain.expected .established .established .negated .established).civilDamages = .negated ∧
    (fraudGain.expected .established .established .undetermined .established).civilDamages = .undetermined ∧
    (fraudGain.expected .undetermined .established .established .established).civilDamages = .undetermined := by
  decide

theorem fraud_gain_criminal_boundaries :
    (fraudGain.expected .established .established .negated .established).criminalLiability = .established ∧
    (fraudGain.expected .established .established .established .negated).criminalLiability = .negated ∧
    (fraudGain.expected .established .established .established .undetermined).criminalLiability = .undetermined ∧
    (fraudGain.expected .undetermined .established .established .established).criminalLiability = .undetermined := by
  decide

/-! ## 第48条第1款 科技服务机构及其从业人员欺骗当事人 -/

/-- 第48条第1款的四条后果：责令改正并没收罚款、吊销营业执照、民事赔偿、刑事责任。 -/
@[legal_model] structure ServiceDeceitLiability where
  /-- 责令改正、没收违法所得并处罚款 -/
  rectification : FactStatus
  /-- 情节严重的吊销营业执照 -/
  licenseRevocation : FactStatus
  /-- 给他人造成经济损失时的民事赔偿责任 -/
  civilDamages : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def serviceDeceit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      ServiceDeceitLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 48, "1"⟩,
       "科技服务机构及其从业人员违反本法规定，故意提供虚假的信息、实验结果或者评估意见等欺骗当事人，或者与当事人一方串通欺骗另一方当事人的，由政府有关部门依照管理职责责令改正，没收违法所得，并处以罚款；情节严重的，由工商行政管理部门依法吊销营业执照。给他人造成经济损失的，依法承担民事赔偿责任；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "故意提供虚假信息等欺骗当事人，或者与一方串通欺骗另一方当事人的，触发责令改正、没收违法所得并处罚款；情节严重的另由工商行政管理部门吊销营业执照；给他人造成经济损失的另担民事赔偿；构成犯罪的另担刑事责任。"
     scopeNote := "只核第48条第1款责令改正与处罚、吊销营业执照、民事赔偿、刑事责任四条通道的触发要件，不判断“情节严重”的门槛、罚款数额与罪名。两种欺骗行为任一成立即构成行为要件。"
     externalFacts := [
       "科技服务机构或其从业人员故意提供虚假的信息、实验结果或评估意见等欺骗当事人的事实",
       "与当事人一方串通欺骗另一方当事人的事实",
       "情节是否严重",
       "给他人造成经济损失的事实",
       "是否构成犯罪"
     ] },
   fun falseInfo collusion serious loss crime =>
     let conduct := falseInfo.or collusion
     { rectification := conduct
       licenseRevocation := conduct.and serious
       civilDamages := conduct.and loss
       criminalLiability := conduct.and crime }⟩

theorem service_deceit_rectification_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).rectification = .established ↔
      falseInfo = .established ∨ collusion = .established := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_rectification_negated_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).rectification = .negated ↔
      falseInfo = .negated ∧ collusion = .negated := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_rectification_undetermined_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).rectification = .undetermined ↔
      falseInfo ≠ .established ∧ collusion ≠ .established ∧
        (falseInfo = .undetermined ∨ collusion = .undetermined) := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_revocation_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).licenseRevocation = .established ↔
      (falseInfo = .established ∨ collusion = .established) ∧ serious = .established := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_revocation_negated_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).licenseRevocation = .negated ↔
      (falseInfo = .negated ∧ collusion = .negated) ∨ serious = .negated := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_revocation_undetermined_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).licenseRevocation = .undetermined ↔
      ¬(falseInfo = .negated ∧ collusion = .negated) ∧ serious ≠ .negated ∧
        ((falseInfo ≠ .established ∧ collusion ≠ .established ∧
            (falseInfo = .undetermined ∨ collusion = .undetermined)) ∨
          serious = .undetermined) := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_civil_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).civilDamages = .established ↔
      (falseInfo = .established ∨ collusion = .established) ∧ loss = .established := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_civil_negated_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).civilDamages = .negated ↔
      (falseInfo = .negated ∧ collusion = .negated) ∨ loss = .negated := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_civil_undetermined_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).civilDamages = .undetermined ↔
      ¬(falseInfo = .negated ∧ collusion = .negated) ∧ loss ≠ .negated ∧
        ((falseInfo ≠ .established ∧ collusion ≠ .established ∧
            (falseInfo = .undetermined ∨ collusion = .undetermined)) ∨
          loss = .undetermined) := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_criminal_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).criminalLiability = .established ↔
      (falseInfo = .established ∨ collusion = .established) ∧ crime = .established := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_criminal_negated_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).criminalLiability = .negated ↔
      (falseInfo = .negated ∧ collusion = .negated) ∨ crime = .negated := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_criminal_undetermined_iff (falseInfo collusion serious loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion serious loss crime).criminalLiability = .undetermined ↔
      ¬(falseInfo = .negated ∧ collusion = .negated) ∧ crime ≠ .negated ∧
        ((falseInfo ≠ .established ∧ collusion ≠ .established ∧
            (falseInfo = .undetermined ∨ collusion = .undetermined)) ∨
          crime = .undetermined) := by
  cases falseInfo <;> cases collusion <;> cases serious <;> cases loss <;> cases crime <;> decide

theorem service_deceit_revocation_requires_serious (falseInfo collusion loss crime : FactStatus) :
    (serviceDeceit.expected falseInfo collusion .negated loss crime).licenseRevocation = .negated := by
  cases falseInfo <;> cases collusion <;> cases loss <;> cases crime <;> decide

theorem service_deceit_boundaries :
    (serviceDeceit.expected .established .negated .established .established .established).rectification = .established ∧
    (serviceDeceit.expected .negated .negated .established .established .established).rectification = .negated ∧
    (serviceDeceit.expected .established .negated .established .established .established).licenseRevocation = .established ∧
    (serviceDeceit.expected .established .negated .negated .established .established).licenseRevocation = .negated ∧
    (serviceDeceit.expected .established .negated .established .established .negated).civilDamages = .established ∧
    (serviceDeceit.expected .established .negated .established .established .negated).criminalLiability = .negated := by
  decide

theorem service_deceit_unknown_boundaries :
    (serviceDeceit.expected .undetermined .negated .established .established .established).rectification = .undetermined ∧
    (serviceDeceit.expected .undetermined .negated .established .established .established).licenseRevocation = .undetermined ∧
    (serviceDeceit.expected .established .negated .undetermined .established .established).licenseRevocation = .undetermined ∧
    (serviceDeceit.expected .established .negated .established .undetermined .established).civilDamages = .undetermined ∧
    (serviceDeceit.expected .established .negated .established .established .undetermined).criminalLiability = .undetermined := by
  decide

/-! ## 第48条第2款 泄露国家秘密或商业秘密的转致责任 -/

@[legal_model] def serviceSecretLeak : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 48, "2"⟩,
       "科技中介服务机构及其从业人员违反本法规定泄露国家秘密或者当事人的商业秘密的，依照有关法律、行政法规的规定承担相应的法律责任。"⟩
     methods := [.literal, .systematic]
     conclusion := "泄露国家秘密或者当事人商业秘密的，触发依照有关法律、行政法规承担相应法律责任的转致要件；具体责任种类由该等法律、行政法规确定。"
     scopeNote := "只核第48条第2款转致条款的触发（泄露国家秘密或当事人商业秘密），不判断具体责任种类、数额以及所转致的法律、行政法规的构成要件；后者须另行核对。"
     externalFacts := [
       "科技中介服务机构或其从业人员泄露国家秘密的事实",
       "泄露当事人商业秘密的事实"
     ] },
   fun stateSecret commercialSecret => stateSecret.or commercialSecret⟩

theorem service_secret_leak_iff (stateSecret commercialSecret : FactStatus) :
    (serviceSecretLeak.expected stateSecret commercialSecret) = .established ↔
      stateSecret = .established ∨ commercialSecret = .established := by
  cases stateSecret <;> cases commercialSecret <;> decide

theorem service_secret_leak_negated_iff (stateSecret commercialSecret : FactStatus) :
    (serviceSecretLeak.expected stateSecret commercialSecret) = .negated ↔
      stateSecret = .negated ∧ commercialSecret = .negated := by
  cases stateSecret <;> cases commercialSecret <;> decide

theorem service_secret_leak_undetermined_iff (stateSecret commercialSecret : FactStatus) :
    (serviceSecretLeak.expected stateSecret commercialSecret) = .undetermined ↔
      stateSecret ≠ .established ∧ commercialSecret ≠ .established ∧
        (stateSecret = .undetermined ∨ commercialSecret = .undetermined) := by
  cases stateSecret <;> cases commercialSecret <;> decide

theorem service_secret_leak_boundaries :
    (serviceSecretLeak.expected .established .negated) = .established ∧
    (serviceSecretLeak.expected .negated .negated) = .negated ∧
    (serviceSecretLeak.expected .negated .established) = .established ∧
    (serviceSecretLeak.expected .undetermined .negated) = .undetermined := by
  decide

/-! ## 第49条 科学技术行政部门等滥用职权、玩忽职守、徇私舞弊 -/

/-- 第49条的两条后果：处分、刑事责任。 -/
@[legal_model] structure SupervisionLiability where
  /-- 由任免机关或者监察机关给予处分 -/
  discipline : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def supervisionAbuse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SupervisionLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 49, "1"⟩,
       "科学技术行政部门和其他有关部门及其工作人员在科技成果转化中滥用职权、玩忽职守、徇私舞弊的，由任免机关或者监察机关对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "在科技成果转化中滥用职权、玩忽职守或者徇私舞弊的，由任免机关或监察机关对直接负责的主管人员和其他直接责任人员给予处分；构成犯罪的另担刑事责任。三种失职行为任一成立即触发处分。"
     scopeNote := "只核第49条处分与刑事责任两条通道的触发，不判断处分种类、幅度与罪名；处分对象限于直接负责的主管人员和其他直接责任人员。"
     externalFacts := [
       "在科技成果转化中滥用职权的事实",
       "在科技成果转化中玩忽职守的事实",
       "在科技成果转化中徇私舞弊的事实",
       "是否构成犯罪"
     ] },
   fun abuse neglect favoritism crime =>
     let conduct := (abuse.or neglect).or favoritism
     { discipline := conduct
       criminalLiability := conduct.and crime }⟩

theorem supervision_discipline_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).discipline = .established ↔
      abuse = .established ∨ neglect = .established ∨ favoritism = .established := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_discipline_negated_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).discipline = .negated ↔
      abuse = .negated ∧ neglect = .negated ∧ favoritism = .negated := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_discipline_undetermined_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).discipline = .undetermined ↔
      abuse ≠ .established ∧ neglect ≠ .established ∧ favoritism ≠ .established ∧
        (abuse = .undetermined ∨ neglect = .undetermined ∨ favoritism = .undetermined) := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_each_ground_sufficient (neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected .established neglect favoritism crime).discipline = .established ∧
    (supervisionAbuse.expected neglect .established favoritism crime).discipline = .established ∧
    (supervisionAbuse.expected neglect favoritism .established crime).discipline = .established := by
  cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_criminal_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).criminalLiability = .established ↔
      (abuse = .established ∨ neglect = .established ∨ favoritism = .established) ∧
        crime = .established := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_criminal_negated_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).criminalLiability = .negated ↔
      (abuse = .negated ∧ neglect = .negated ∧ favoritism = .negated) ∨ crime = .negated := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_criminal_undetermined_iff (abuse neglect favoritism crime : FactStatus) :
    (supervisionAbuse.expected abuse neglect favoritism crime).criminalLiability = .undetermined ↔
      ¬(abuse = .negated ∧ neglect = .negated ∧ favoritism = .negated) ∧ crime ≠ .negated ∧
        ((abuse ≠ .established ∧ neglect ≠ .established ∧ favoritism ≠ .established ∧
            (abuse = .undetermined ∨ neglect = .undetermined ∨ favoritism = .undetermined)) ∨
          crime = .undetermined) := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> decide

theorem supervision_boundaries :
    (supervisionAbuse.expected .established .negated .negated .negated).discipline = .established ∧
    (supervisionAbuse.expected .negated .negated .negated .established).discipline = .negated ∧
    (supervisionAbuse.expected .undetermined .negated .negated .established).discipline = .undetermined ∧
    (supervisionAbuse.expected .established .negated .negated .negated).criminalLiability = .negated ∧
    (supervisionAbuse.expected .established .negated .negated .established).criminalLiability = .established ∧
    (supervisionAbuse.expected .undetermined .negated .negated .established).criminalLiability = .undetermined := by
  decide

/-! ## 第50条 以唆使窃取、利诱胁迫等手段侵占他人科技成果 -/

/-- 第50条的三条后果：民事赔偿、可处罚款、刑事责任。 -/
@[legal_model] structure EncroachmentLiability where
  /-- 依法承担的民事赔偿责任 -/
  civilDamages : FactStatus
  /-- “可以处以罚款”的可罚要件（成立不等于必须罚款） -/
  fineAvailable : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def encroachment :
    LegalModel (FactStatus → FactStatus → FactStatus → EncroachmentLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 50, "1"⟩,
       "违反本法规定，以唆使窃取、利诱胁迫等手段侵占他人的科技成果，侵犯他人合法权益的，依法承担民事赔偿责任，可以处以罚款；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "以唆使窃取、利诱胁迫等手段侵占他人科技成果并侵犯他人合法权益的，依法承担民事赔偿责任，可以处以罚款；构成犯罪的另担刑事责任。"
     scopeNote := "只核第50条民事赔偿、可处罚款、刑事责任三条通道的触发要件，不判断赔偿数额、罚款数额与罪名。罚款条文明定“可以”，fineAvailable 成立只表示罚款要件具备，不表示必须罚款；手段仅明列唆使窃取与利诱胁迫，其他手段是否属于“等”所涵盖须另行认定，未认定时手段要件为未定。"
     externalFacts := [
       "以唆使窃取、利诱胁迫等手段（其他手段是否属于“等”所涵盖须另行认定）",
       "侵占他人科技成果并侵犯他人合法权益的事实",
       "是否构成犯罪"
     ] },
   fun means encroach crime =>
     let conduct := means.and encroach
     { civilDamages := conduct
       fineAvailable := conduct
       criminalLiability := conduct.and crime }⟩

theorem encroachment_liability_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).civilDamages = .established ↔
      means = .established ∧ encroach = .established := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_liability_negated_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).civilDamages = .negated ↔
      means = .negated ∨ encroach = .negated := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_liability_undetermined_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).civilDamages = .undetermined ↔
      means ≠ .negated ∧ encroach ≠ .negated ∧
        (means = .undetermined ∨ encroach = .undetermined) := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_fine_available_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).fineAvailable = .established ↔
      means = .established ∧ encroach = .established := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_fine_available_negated_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).fineAvailable = .negated ↔
      means = .negated ∨ encroach = .negated := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_fine_available_undetermined_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).fineAvailable = .undetermined ↔
      means ≠ .negated ∧ encroach ≠ .negated ∧
        (means = .undetermined ∨ encroach = .undetermined) := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_criminal_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).criminalLiability = .established ↔
      means = .established ∧ encroach = .established ∧ crime = .established := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_criminal_negated_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).criminalLiability = .negated ↔
      means = .negated ∨ encroach = .negated ∨ crime = .negated := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_criminal_undetermined_iff (means encroach crime : FactStatus) :
    (encroachment.expected means encroach crime).criminalLiability = .undetermined ↔
      means ≠ .negated ∧ encroach ≠ .negated ∧ crime ≠ .negated ∧
        (means = .undetermined ∨ encroach = .undetermined ∨ crime = .undetermined) := by
  cases means <;> cases encroach <;> cases crime <;> decide

theorem encroachment_boundaries :
    (encroachment.expected .established .established .negated).civilDamages = .established ∧
    (encroachment.expected .negated .established .established).civilDamages = .negated ∧
    (encroachment.expected .established .established .established).fineAvailable = .established ∧
    (encroachment.expected .established .established .negated).criminalLiability = .negated ∧
    (encroachment.expected .established .established .established).criminalLiability = .established := by
  decide

theorem encroachment_unknown_boundaries :
    (encroachment.expected .undetermined .established .established).civilDamages = .undetermined ∧
    (encroachment.expected .established .established .undetermined).criminalLiability = .undetermined ∧
    (encroachment.expected .negated .established .established).civilDamages = .negated := by
  decide

/-! ## 第51条 职工泄密、擅自转让职务科技成果与离职后竞业违约 -/

/-- 第51条的两条后果：民事赔偿、刑事责任。 -/
@[legal_model] structure EmployeeBreachLiability where
  /-- 给本单位造成经济损失时的民事赔偿责任 -/
  civilDamages : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def employeeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      EmployeeBreachLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 51, "1"⟩,
       "违反本法规定，职工未经单位允许，泄露本单位的技术秘密，或者擅自转让、变相转让职务科技成果的，参加科技成果转化的有关人员违反与本单位的协议，在离职、离休、退休后约定的期限内从事与原单位相同的科技成果转化活动，给本单位造成经济损失的，依法承担民事赔偿责任；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "职工未经允许泄露本单位技术秘密，或者擅自转让、变相转让职务科技成果的，以及参加科技成果转化的有关人员违反协议在离职、离休、退休后约定期限内从事与原单位相同的科技成果转化活动的，给本单位造成经济损失的依法承担民事赔偿责任；构成犯罪的应当依法承担刑事责任。三种行为任一成立且符合相应要件即触发。"
     scopeNote := "只核第51条民事赔偿与刑事责任两条通道的触发要件，不判断“约定的期限”长度、“与原单位相同的科技成果转化活动”的同一性，以及泄密是否同时构成侵犯商业秘密。经济损失以“本单位”（即职工原单位）为对照。"
     externalFacts := [
       "职工未经本单位允许泄露本单位技术秘密的事实",
       "职工擅自转让、变相转让职务科技成果的事实",
       "参加科技成果转化的有关人员违反与本单位协议，在离职、离休、退休后约定期限内从事与原单位相同的科技成果转化活动的事实",
       "给本单位造成经济损失的事实",
       "是否构成犯罪"
     ] },
   fun leakSecret unauthorizedTransfer postDeparture loss crime =>
     let conduct := (leakSecret.or unauthorizedTransfer).or postDeparture
     { civilDamages := conduct.and loss
       criminalLiability := conduct.and crime }⟩

theorem employee_breach_civil_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).civilDamages = .established ↔
      (leakSecret = .established ∨ unauthorizedTransfer = .established ∨
        postDeparture = .established) ∧ loss = .established := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_civil_negated_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).civilDamages = .negated ↔
      (leakSecret = .negated ∧ unauthorizedTransfer = .negated ∧ postDeparture = .negated) ∨
        loss = .negated := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_civil_undetermined_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).civilDamages = .undetermined ↔
      ((leakSecret ≠ .established ∧ unauthorizedTransfer ≠ .established ∧ postDeparture ≠ .established ∧
          ¬(leakSecret = .negated ∧ unauthorizedTransfer = .negated ∧ postDeparture = .negated)) ∧
        loss ≠ .negated) ∨
      (¬(leakSecret = .negated ∧ unauthorizedTransfer = .negated ∧ postDeparture = .negated) ∧
        loss = .undetermined) := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_civil_requires_loss (leakSecret unauthorizedTransfer postDeparture crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture .negated crime).civilDamages = .negated := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases crime <;> decide

theorem employee_breach_criminal_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).criminalLiability = .established ↔
      (leakSecret = .established ∨ unauthorizedTransfer = .established ∨
        postDeparture = .established) ∧ crime = .established := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_criminal_negated_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).criminalLiability = .negated ↔
      (leakSecret = .negated ∧ unauthorizedTransfer = .negated ∧ postDeparture = .negated) ∨
        crime = .negated := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_criminal_undetermined_iff (leakSecret unauthorizedTransfer postDeparture loss crime : FactStatus) :
    (employeeBreach.expected leakSecret unauthorizedTransfer postDeparture loss crime).criminalLiability = .undetermined ↔
      ¬(leakSecret = .negated ∧ unauthorizedTransfer = .negated ∧ postDeparture = .negated) ∧
        crime ≠ .negated ∧
        ((leakSecret ≠ .established ∧ unauthorizedTransfer ≠ .established ∧ postDeparture ≠ .established ∧
            (leakSecret = .undetermined ∨ unauthorizedTransfer = .undetermined ∨
              postDeparture = .undetermined)) ∨
          crime = .undetermined) := by
  cases leakSecret <;> cases unauthorizedTransfer <;> cases postDeparture <;> cases loss <;> cases crime <;> decide

theorem employee_breach_boundaries :
    (employeeBreach.expected .established .negated .negated .established .negated).civilDamages = .established ∧
    (employeeBreach.expected .established .negated .negated .negated .negated).civilDamages = .negated ∧
    (employeeBreach.expected .negated .negated .negated .established .established).civilDamages = .negated ∧
    (employeeBreach.expected .negated .negated .established .established .established).civilDamages = .established ∧
    (employeeBreach.expected .established .negated .negated .established .established).criminalLiability = .established ∧
    (employeeBreach.expected .established .negated .negated .established .negated).criminalLiability = .negated := by
  decide

theorem employee_breach_unknown_boundaries :
    (employeeBreach.expected .established .negated .negated .undetermined .established).civilDamages = .undetermined ∧
    (employeeBreach.expected .undetermined .negated .negated .established .established).civilDamages = .undetermined ∧
    (employeeBreach.expected .established .negated .negated .established .undetermined).criminalLiability = .undetermined ∧
    (employeeBreach.expected .negated .negated .undetermined .established .established).civilDamages = .undetermined := by
  decide

end CnLaw.Semantics.TechnologyTransfer.Liability
