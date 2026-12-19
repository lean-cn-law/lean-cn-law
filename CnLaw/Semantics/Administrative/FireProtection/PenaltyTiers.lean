import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国消防法》第58、59、61、62、63、64、
# 66、67、68、69条 · 罚则档次与处罚触发

2021年4月29日第二次修正并施行，全法共74条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S034）。

本专题只核十条：第58条第1款列举行为三万元以上
三十万元以下罚款、第2款承诺不符逾期不整改或者
整改后仍达不到要求撤销许可、第3款验收后未备案
五千元以下罚款；第59条列举行为一万元以上十万元
以下罚款；第61条易燃易爆危险品场所与居住场所
同楼或者未保持安全距离、其他物品场所同楼不符合
消防技术标准五千元以上五万元以下罚款；第62条
四类行为转致治安管理处罚法处罚；第63条两类行为
警告或者五百元以下罚款、情节严重五日以下拘留；
第64条六类行为尚不构成犯罪十日以上十五日以下
拘留可以并处五百元以下罚款、情节较轻警告或者
五百元以下罚款；第66条电器产品、燃气用具等不
符合消防技术标准和管理规定逾期不改正一千元以上
五千元以下罚款；第67条单位违反第十六、十七、
十八条、第二十一条第二款逾期不改正的处分或者
警告触发；第68条人员密集场所火灾时现场工作人员
不履行疏散义务情节严重尚不构成犯罪五日以上十日
以下拘留；第69条消防技术服务机构两档机构与
责任人员罚款、停止执业或者吊销资格与吊销营业执照
并终身市场禁入触发，及出具失实文件赔偿触发。

既有登记第60条与第65条不重证，故本专题不含
第60、65条。第58条第1款与第59条列举各项在
镜像规范层未逐项给出原文，外部事实按骨架登记的
四项逐项独立入参并标明项次，待法学复核补齐各项
原文后细化；其余列举行为以完整限定语为外部事实。

金额约定：罚款区间界限均以整数分计，拘留区间
以日计，档次含本数；「五千元以下」「五百元以下」
下限为零，表示条文未设最低罚款额，不表示必然处
零元罚款；「五日以下拘留」下限为零同理。警告与
罚款、拘留之间的选择及「可以并处」的裁量不在
结论内，区间只核条文给出的罚款或者拘留上限档。
情节严重、情节较轻、尚不构成犯罪、逾期不改正
改变档次或者触发时，未定使结果无确定值，不以
普通档冒充。并列触发情形各有独立三态入参，已
确立分支不被其他分支未定污染。区间无结果只表示
本条触发未成立或者尚不能确定，不编码为零罚款
或者零日拘留。责令改正、停止施工、停产停业、
没收违法所得等非金额后果不在本专题结论内；
撤销许可、转致处罚、处分或者警告、停止执业、
吊销与市场禁入、赔偿只核触发结论，不建模为
必然执行。
-/

namespace CnLaw.Semantics.Administrative.FireProtection.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floorCents : Nat
  ceilingCents : Nat
  deriving DecidableEq, Repr

/-- 拘留区间：下限与上限，均以日计，含本数。 -/
@[legal_model] structure DetentionRange where
  floorDays : Nat
  ceilingDays : Nat
  deriving DecidableEq, Repr

/-- 罚款与拘留并列的结果；无结果表示该项处罚
在本条下未成立或者尚不能确定。 -/
@[legal_model] structure FineDetentionResult where
  fine : Option FineRange
  detention : Option DetentionRange
  deriving DecidableEq, Repr

/-- 消防技术服务机构的机构罚款、责任人员罚款与
停止执业或者吊销资格、吊销营业执照并终身市场
禁入两项触发结论。 -/
@[legal_model] structure InstitutionFineResult where
  institutionFine : Option FineRange
  personFine : Option FineRange
  stopPractice : FactStatus
  licenseBan : FactStatus
  deriving DecidableEq, Repr

/-- 出具失实文件的赔偿触发与停止执业、吊销、
终身市场禁入触发结论。 -/
@[legal_model] structure CompensationResult where
  compensation : FactStatus
  stopAndBan : FactStatus
  deriving DecidableEq, Repr

/-! ## 第58条第1款：列举行为三万至三十万元罚款 -/

@[legal_model] def article58Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 58, "1"⟩,
        "违反本法规定，有下列行为之一的，由住房和城乡建设主管部门、消防救援机构按照各自职权责令停止施工、停止使用或者停产停业，并处三万元以上三十万元以下罚款："⟩
     methods := [.literal]
     conclusion := "第58条第1款列举四项行为任一确立时，罚款为三万元以上三十万元以下。"
     scopeNote := "只核第58条第1款罚款区间；责令停止施工、停止使用或者停产停业不在本结论内；列举四项在镜像规范层未逐项给出原文，外部事实逐项独立入参并标明项次，待法学复核补齐各项原文后细化。"
     externalFacts := ["是否属于第58条第1款列举四项行为中的第一项",
       "是否属于第58条第1款列举四项行为中的第二项",
       "是否属于第58条第1款列举四项行为中的第三项",
       "是否属于第58条第1款列举四项行为中的第四项"] },
   fun c1 c2 c3 c4 =>
     match (((c1.or c2).or c3).or c4) with
     | .established => some ⟨3000000, 30000000⟩
     | _ => none⟩

theorem article58Paragraph1_each_conduct_independent :
    article58Paragraph1.expected .established .undetermined .undetermined .undetermined =
        some ⟨3000000, 30000000⟩ ∧
      article58Paragraph1.expected .undetermined .established .undetermined .undetermined =
        some ⟨3000000, 30000000⟩ ∧
      article58Paragraph1.expected .undetermined .undetermined .established .undetermined =
        some ⟨3000000, 30000000⟩ ∧
      article58Paragraph1.expected .undetermined .undetermined .undetermined .established =
        some ⟨3000000, 30000000⟩:= by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article58Paragraph1_gates :
    article58Paragraph1.expected .negated .negated .negated .negated = none ∧
      article58Paragraph1.expected .undetermined .negated .negated .negated = none := by
  exact ⟨rfl, rfl⟩

theorem article58Paragraph1_range_characterization
    (c1 c2 c3 c4 : FactStatus) (range : FineRange) :
    article58Paragraph1.expected c1 c2 c3 c4 = some range ↔
      (((c1.or c2).or c3).or c4) = .established ∧ range = ⟨3000000, 30000000⟩ := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp [article58Paragraph1, FactStatus.or, eq_comm]

theorem article58Paragraph1_ceiling_ten_times_floor :
    article58Paragraph1.expected .established .negated .negated .negated =
        some ⟨3000000, 30000000⟩ ∧ (30000000 : Nat) = 10 * 3000000 := by
  exact ⟨rfl, rfl⟩

/-! ## 第58条第2款：承诺不符逾期不整改撤销许可 -/

@[legal_model] def article58Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 58, "2"⟩,
        "核查发现公众聚集场所使用、营业情况与承诺内容不符，经责令限期改正，逾期不整改或者整改后仍达不到要求的，依法撤销相应许可。"⟩
     methods := [.literal]
     conclusion := "核查发现公众聚集场所使用、营业情况与承诺内容不符，且逾期不整改或者整改后仍达不到要求任一确立时，依法撤销相应许可的触发成立。"
     scopeNote := "只核第58条第2款撤销许可触发；责令限期改正的程序不在本结论内；承诺不符未定或者两类整改结果均未定时触发未定，不以撤销冒充。"
     externalFacts := ["核查是否发现公众聚集场所使用、营业情况与承诺内容不符",
       "经责令限期改正后是否逾期不整改",
       "经责令限期改正后是否整改后仍达不到要求"] },
   fun mismatch overdue stillFail => mismatch.and (overdue.or stillFail)⟩

theorem article58Paragraph2_each_remediation_independent :
    article58Paragraph2.expected .established .established .undetermined =
        .established ∧
      article58Paragraph2.expected .established .undetermined .established =
        .established := by
  exact ⟨rfl, rfl⟩

theorem article58Paragraph2_gates :
    article58Paragraph2.expected .negated .established .established =
        .negated ∧
      article58Paragraph2.expected .established .negated .negated =
        .negated ∧
      article58Paragraph2.expected .undetermined .established .negated =
        .undetermined ∧
      article58Paragraph2.expected .established .undetermined .negated =
        .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article58Paragraph2_established_iff
    (mismatch overdue stillFail : FactStatus) :
    article58Paragraph2.expected mismatch overdue stillFail =
        .established ↔
      mismatch = .established ∧
        (overdue = .established ∨ stillFail = .established) := by
  cases mismatch <;> cases overdue <;> cases stillFail <;> decide +revert

theorem article58Paragraph2_negated_iff
    (mismatch overdue stillFail : FactStatus) :
    article58Paragraph2.expected mismatch overdue stillFail = .negated ↔
      mismatch = .negated ∨
        (overdue = .negated ∧ stillFail = .negated) := by
  cases mismatch <;> cases overdue <;> cases stillFail <;> decide +revert

/-! ## 第58条第3款：验收后未备案五千元以下罚款 -/

@[legal_model] def article58Paragraph3 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 58, "3"⟩,
        "建设单位未依照本法规定在验收后报住房和城乡建设主管部门备案的，由住房和城乡建设主管部门责令改正，处五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "建设单位未依照本法规定在验收后报住房和城乡建设主管部门备案确立时，罚款为五千元以下。"
     scopeNote := "只核第58条第3款罚款区间；责令改正不在本结论内；下限为零表示条文未设最低罚款额；未备案被否定或者未定时区间无结果，不编码为零罚款。"
     externalFacts := ["建设单位是否未依照本法规定在验收后报住房和城乡建设主管部门备案"] },
   fun c1 =>
     match c1 with
     | .established => some ⟨0, 500000⟩
     | _ => none⟩

theorem article58Paragraph3_each_conduct_independent :
    article58Paragraph3.expected .established =
        some ⟨0, 500000⟩:= by
  exact rfl

theorem article58Paragraph3_gates :
    article58Paragraph3.expected .negated = none ∧
      article58Paragraph3.expected .undetermined = none := by
  exact ⟨rfl, rfl⟩

theorem article58Paragraph3_range_characterization
    (c1 : FactStatus) (range : FineRange) :
    article58Paragraph3.expected c1 = some range ↔
      c1 = .established ∧ range = ⟨0, 500000⟩ := by
  cases c1 <;> simp [article58Paragraph3, eq_comm]

theorem article58Paragraph3_below_paragraph1_floor :
    article58Paragraph3.expected .established = some ⟨0, 500000⟩ ∧
      (500000 : Nat) < 3000000 := by
  exact ⟨rfl, by decide⟩

/-! ## 第59条：列举行为一万至十万元罚款 -/

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 59, "1"⟩,
        "违反本法规定，有下列行为之一的，由住房和城乡建设主管部门责令改正或者停止施工，并处一万元以上十万元以下罚款："⟩
     methods := [.literal]
     conclusion := "第59条列举四项行为任一确立时，罚款为一万元以上十万元以下。"
     scopeNote := "只核第59条罚款区间；责令改正或者停止施工不在本结论内；列举四项在镜像规范层未逐项给出原文，外部事实逐项独立入参并标明项次，待法学复核补齐各项原文后细化。"
     externalFacts := ["是否属于第59条列举四项行为中的第一项",
       "是否属于第59条列举四项行为中的第二项",
       "是否属于第59条列举四项行为中的第三项",
       "是否属于第59条列举四项行为中的第四项"] },
   fun c1 c2 c3 c4 =>
     match (((c1.or c2).or c3).or c4) with
     | .established => some ⟨1000000, 10000000⟩
     | _ => none⟩

theorem article59_each_conduct_independent :
    article59.expected .established .undetermined .undetermined .undetermined =
        some ⟨1000000, 10000000⟩ ∧
      article59.expected .undetermined .established .undetermined .undetermined =
        some ⟨1000000, 10000000⟩ ∧
      article59.expected .undetermined .undetermined .established .undetermined =
        some ⟨1000000, 10000000⟩ ∧
      article59.expected .undetermined .undetermined .undetermined .established =
        some ⟨1000000, 10000000⟩:= by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article59_gates :
    article59.expected .negated .negated .negated .negated = none ∧
      article59.expected .undetermined .negated .negated .negated = none := by
  exact ⟨rfl, rfl⟩

theorem article59_range_characterization
    (c1 c2 c3 c4 : FactStatus) (range : FineRange) :
    article59.expected c1 c2 c3 c4 = some range ↔
      (((c1.or c2).or c3).or c4) = .established ∧ range = ⟨1000000, 10000000⟩ := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp [article59, FactStatus.or, eq_comm]

theorem article59_nested_in_article58Paragraph1 :
    article59.expected .established .negated .negated .negated =
        some ⟨1000000, 10000000⟩ ∧ (1000000 : Nat) < 3000000 ∧
      (10000000 : Nat) < 30000000 := by
  exact ⟨rfl, by decide, by decide⟩

/-! ## 第61条：危险品场所与居住场所同楼或者未保持安全距离 -/

@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 61, "1"⟩,
        "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离的，责令停产停业，并处五千元以上五万元以下罚款。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_034", "2021-04-29", 61, "2"⟩,
         "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内，不符合消防技术标准的，依照前款规定处罚。"⟩,
       .relatedProvision, "其他物品场所同楼不符合消防技术标准时依照前款同档处罚。"⟩]
     conclusion := "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内、未与居住场所保持安全距离，或者生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内不符合消防技术标准，任一确立时罚款为五千元以上五万元以下。"
     scopeNote := "只核第61条罚款区间；责令停产停业不在本结论内；第2款其他物品场所依照前款规定处罚，与第1款同档；三类情形均被否定或者一类未定其余被否定时区间无结果。"
     externalFacts := ["生产、储存、经营易燃易爆危险品的场所是否与居住场所设置在同一建筑物内",
       "生产、储存、经营易燃易爆危险品的场所是否未与居住场所保持安全距离",
       "生产、储存、经营其他物品的场所是否与居住场所设置在同一建筑物内且不符合消防技术标准"] },
   fun c1 c2 c3 =>
     match ((c1.or c2).or c3) with
     | .established => some ⟨500000, 5000000⟩
     | _ => none⟩

theorem article61_each_conduct_independent :
    article61.expected .established .undetermined .undetermined =
        some ⟨500000, 5000000⟩ ∧
      article61.expected .undetermined .established .undetermined =
        some ⟨500000, 5000000⟩ ∧
      article61.expected .undetermined .undetermined .established =
        some ⟨500000, 5000000⟩:= by
  exact ⟨rfl, rfl, rfl⟩

theorem article61_gates :
    article61.expected .negated .negated .negated = none ∧
      article61.expected .undetermined .negated .negated = none := by
  exact ⟨rfl, rfl⟩

theorem article61_range_characterization
    (c1 c2 c3 : FactStatus) (range : FineRange) :
    article61.expected c1 c2 c3 = some range ↔
      ((c1.or c2).or c3) = .established ∧ range = ⟨500000, 5000000⟩ := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp [article61, FactStatus.or, eq_comm]

theorem article61_ceiling_ten_times_floor :
    article61.expected .established .negated .negated =
        some ⟨500000, 5000000⟩ ∧ (5000000 : Nat) = 10 * 500000 := by
  exact ⟨rfl, rfl⟩

/-! ## 第62条：四类行为转致治安管理处罚法 -/

@[legal_model] def article62 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 62, "1"⟩,
        "有下列行为之一的，依照《中华人民共和国治安管理处罚法》的规定处罚："⟩
     methods := [.literal]
     conclusion := "违反有关消防技术标准和管理规定生产、储存、运输、销售、使用、销毁易燃易爆危险品，非法携带易燃易爆危险品进入公共场所或者乘坐公共交通工具，阻碍消防车、消防艇执行任务，或者阻碍消防救援机构的工作人员依法执行职务，任一确立时转致治安管理处罚法处罚的触发成立。"
     scopeNote := "只核第62条转致处罚触发，不建模治安管理处罚法的具体处罚；四类行为均被否定时触发不成立，一类未定其余被否定时触发未定。"
     externalFacts := ["是否违反有关消防技术标准和管理规定生产、储存、运输、销售、使用、销毁易燃易爆危险品",
       "是否非法携带易燃易爆危险品进入公共场所或者乘坐公共交通工具",
       "是否阻碍消防车、消防艇执行任务",
       "是否阻碍消防救援机构的工作人员依法执行职务"] },
   fun c1 c2 c3 c4 => ((c1.or c2).or c3).or c4⟩

theorem article62_each_conduct_independent :
    article62.expected .established .undetermined .undetermined
        .undetermined = .established ∧
      article62.expected .undetermined .established .undetermined
        .undetermined = .established ∧
      article62.expected .undetermined .undetermined .established
        .undetermined = .established ∧
      article62.expected .undetermined .undetermined .undetermined
        .established = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article62_gates :
    article62.expected .negated .negated .negated .negated = .negated ∧
      article62.expected .undetermined .negated .negated .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

theorem article62_established_iff (c1 c2 c3 c4 : FactStatus) :
    article62.expected c1 c2 c3 c4 = .established ↔
      c1 = .established ∨ c2 = .established ∨ c3 = .established ∨
        c4 = .established := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide +revert

theorem article62_negated_iff (c1 c2 c3 c4 : FactStatus) :
    article62.expected c1 c2 c3 c4 = .negated ↔
      c1 = .negated ∧ c2 = .negated ∧ c3 = .negated ∧ c4 = .negated := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide +revert

/-! ## 第63条：警告或者五百元以下罚款，情节严重拘留 -/

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineDetentionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 63, "1"⟩,
        "违反本法规定，有下列行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以下拘留："⟩
     methods := [.literal]
     conclusion := "违反消防安全规定进入生产、储存易燃易爆危险品场所，或者违反规定使用明火作业或者在具有火灾、爆炸危险的场所吸烟、使用明火，任一确立时普通档罚款五百元以下，情节严重档五日以下拘留。"
     scopeNote := "只核第63条罚款与拘留区间；警告与罚款之间的选择不在本结论内；情节严重未定时两项均无结果，不以普通档冒充；下限为零表示条文未设最低额或者最短拘留。"
     externalFacts := ["是否违反消防安全规定进入生产、储存易燃易爆危险品场所",
       "是否违反规定使用明火作业或者在具有火灾、爆炸危险的场所吸烟、使用明火",
       "是否情节严重"] },
   fun c1 c2 serious =>
     match c1.or c2, serious with
     | .established, .negated => ⟨some ⟨0, 50000⟩, none⟩
     | .established, .established => ⟨none, some ⟨0, 5⟩⟩
     | _, _ => ⟨none, none⟩⟩

theorem article63_each_conduct_independent :
    article63.expected .established .undetermined .negated =
        ⟨some ⟨0, 50000⟩, none⟩ ∧
      article63.expected .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, none⟩ ∧
      article63.expected .established .undetermined .established =
        ⟨none, some ⟨0, 5⟩⟩ ∧
      article63.expected .undetermined .established .established =
        ⟨none, some ⟨0, 5⟩⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article63_gates :
    article63.expected .established .negated .undetermined =
        ⟨none, none⟩ ∧
      article63.expected .negated .negated .negated = ⟨none, none⟩ ∧
      article63.expected .negated .negated .established = ⟨none, none⟩ ∧
      article63.expected .undetermined .negated .negated = ⟨none, none⟩ ∧
      article63.expected .undetermined .negated .established =
        ⟨none, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article63_fine_characterization (c1 c2 serious : FactStatus)
    (range : FineRange) :
    (article63.expected c1 c2 serious).fine = some range ↔
      (c1 = .established ∨ c2 = .established) ∧ serious = .negated ∧
        range = ⟨0, 50000⟩ := by
  cases c1 <;> cases c2 <;> cases serious <;> simp [article63, FactStatus.or, eq_comm]

theorem article63_detention_characterization (c1 c2 serious : FactStatus)
    (range : DetentionRange) :
    (article63.expected c1 c2 serious).detention = some range ↔
      (c1 = .established ∨ c2 = .established) ∧
        serious = .established ∧ range = ⟨0, 5⟩ := by
  cases c1 <;> cases c2 <;> cases serious <;> simp [article63, FactStatus.or, eq_comm]

/-! ## 第64条：十至十五日拘留可以并处罚款，情节较轻从轻 -/

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineDetentionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 64, "1"⟩,
        "违反本法规定，有下列行为之一，尚不构成犯罪的，处十日以上十五日以下拘留，可以并处五百元以下罚款；情节较轻的，处警告或者五百元以下罚款："⟩
     methods := [.literal]
     conclusion := "第64条列举六类行为任一确立且尚不构成犯罪时，普通档拘留十日以上十五日以下并可并处五百元以下罚款，情节较轻档罚款五百元以下且无拘留区间。"
     scopeNote := "只核第64条罚款与拘留区间；警告与罚款的选择及可以并处的裁量不在本结论内，罚款区间只核上限档；尚不构成犯罪被否定或者未定时两项均无结果，表示本条不适用或者尚不能确定，不编码为无处罚；情节较轻未定时两项均无结果。"
     externalFacts := ["是否指使或者强令他人违反消防安全规定，冒险作业",
       "是否过失引起火灾",
       "是否在火灾发生后阻拦报警，或者负有报告职责的人员不及时报警",
       "是否扰乱火灾现场秩序，或者拒不执行火灾现场指挥员指挥，影响灭火救援",
       "是否故意破坏或者伪造火灾现场",
       "是否擅自拆封或者使用被消防救援机构查封的场所、部位",
       "是否尚不构成犯罪",
       "是否情节较轻"] },
   fun c1 c2 c3 c4 c5 c6 notCrime lighter =>
     match (((((c1.or c2).or c3).or c4).or c5).or c6), notCrime, lighter with
     | .established, .established, .negated =>
         ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩
     | .established, .established, .established =>
         ⟨some ⟨0, 50000⟩, none⟩
     | _, _, _ => ⟨none, none⟩⟩

theorem article64_each_conduct_independent :
    article64.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ ∧
      article64.expected .undetermined .established .undetermined .undetermined .undetermined .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ ∧
      article64.expected .undetermined .undetermined .established .undetermined .undetermined .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ ∧
      article64.expected .undetermined .undetermined .undetermined .established .undetermined .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ ∧
      article64.expected .undetermined .undetermined .undetermined .undetermined .established .undetermined .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ ∧
      article64.expected .undetermined .undetermined .undetermined .undetermined .undetermined .established .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩:= by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem article64_lighter_tier :
    article64.expected .established .negated .negated .negated .negated
        .negated .established .established = ⟨some ⟨0, 50000⟩, none⟩ ∧
      article64.expected .established .negated .negated .negated .negated
        .negated .established .negated =
        ⟨some ⟨0, 50000⟩, some ⟨10, 15⟩⟩ := by
  exact ⟨rfl, rfl⟩

theorem article64_gates :
    article64.expected .established .negated .negated .negated .negated
        .negated .negated .negated = ⟨none, none⟩ ∧
      article64.expected .established .negated .negated .negated .negated
        .negated .undetermined .negated = ⟨none, none⟩ ∧
      article64.expected .established .negated .negated .negated .negated
        .negated .established .undetermined = ⟨none, none⟩ ∧
      article64.expected .negated .negated .negated .negated .negated
        .negated .established .negated = ⟨none, none⟩ ∧
      article64.expected .undetermined .negated .negated .negated .negated
        .negated .established .negated = ⟨none, none⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article64_detention_characterization
    (c1 c2 c3 c4 c5 c6 notCrime lighter : FactStatus)
    (range : DetentionRange) :
    (article64.expected c1 c2 c3 c4 c5 c6 notCrime lighter).detention =
        some range ↔
      (((((c1.or c2).or c3).or c4).or c5).or c6) = .established ∧
        notCrime = .established ∧ lighter = .negated ∧
        range = ⟨10, 15⟩ := by
  cases notCrime <;> cases lighter <;>
    cases h : (((((c1.or c2).or c3).or c4).or c5).or c6) <;>
    simp [article64, h, eq_comm]

/-! ## 第66条：电器燃气不符合标准逾期不改正罚款 -/

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 66, "1"⟩,
        "电器产品、燃气用具的安装、使用及其线路、管路的设计、敷设、维护保养、检测不符合消防技术标准和管理规定的，责令限期改正；逾期不改正的，责令停止使用，可以并处一千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "电器产品、燃气用具的安装、使用及其线路、管路的设计、敷设、维护保养、检测不符合消防技术标准和管理规定且逾期不改正时，罚款为一千元以上五千元以下。"
     scopeNote := "只核第66条罚款区间；责令限期改正、责令停止使用及可以并处的裁量不在本结论内；未逾期不改正或者逾期未定时区间无结果，不以罚款档冒充。"
     externalFacts := ["电器产品、燃气用具的安装、使用及其线路、管路的设计、敷设、维护保养、检测是否不符合消防技术标准和管理规定",
       "经责令限期改正后是否逾期不改正"] },
   fun noncompliant overdue =>
     match noncompliant, overdue with
     | .established, .established => some ⟨100000, 500000⟩
     | _, _ => none⟩

theorem article66_established :
    article66.expected .established .established =
      some ⟨100000, 500000⟩ := rfl

theorem article66_gates :
    article66.expected .established .negated = none ∧
      article66.expected .established .undetermined = none ∧
      article66.expected .negated .established = none ∧
      article66.expected .undetermined .established = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article66_range_characterization
    (noncompliant overdue : FactStatus) (range : FineRange) :
    article66.expected noncompliant overdue = some range ↔
      noncompliant = .established ∧ overdue = .established ∧
        range = ⟨100000, 500000⟩ := by
  cases noncompliant <;> cases overdue <;> simp [article66, eq_comm]

theorem article66_ceiling_is_article58Paragraph3_ceiling :
    (article66.expected .established .established).map
        FineRange.ceilingCents = some 500000 ∧
      (article58Paragraph3.expected .established).map
        FineRange.ceilingCents = some 500000 ∧
      (500000 : Nat) = 5 * 100000 := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 第67条：单位违反列举条款逾期不改正处分或者警告 -/

@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 67, "1"⟩,
        "机关、团体、企业、事业等单位违反本法第十六条、第十七条、第十八条、第二十一条第二款规定的，责令限期改正；逾期不改正的，对其直接负责的主管人员和其他直接责任人员依法给予处分或者给予警告处罚。"⟩
     methods := [.literal]
     conclusion := "机关、团体、企业、事业等单位违反第十六条、第十七条、第十八条或者第二十一条第二款任一确立且逾期不改正时，对其直接负责的主管人员和其他直接责任人员依法给予处分或者给予警告处罚的触发成立。"
     scopeNote := "只核第67条处分或者警告触发；责令限期改正及处分与警告之间的选择不在本结论内；四项被违反条款逐项独立入参；逾期未定时触发未定。"
     externalFacts := ["机关、团体、企业、事业等单位是否违反本法第十六条规定",
       "机关、团体、企业、事业等单位是否违反本法第十七条规定",
       "机关、团体、企业、事业等单位是否违反本法第十八条规定",
       "机关、团体、企业、事业等单位是否违反本法第二十一条第二款规定",
       "经责令限期改正后是否逾期不改正"] },
   fun c1 c2 c3 c4 overdue => (((c1.or c2).or c3).or c4).and overdue⟩

theorem article67_each_provision_independent :
    article67.expected .established .undetermined .undetermined
        .undetermined .established = .established ∧
      article67.expected .undetermined .established .undetermined
        .undetermined .established = .established ∧
      article67.expected .undetermined .undetermined .established
        .undetermined .established = .established ∧
      article67.expected .undetermined .undetermined .undetermined
        .established .established = .established := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article67_gates :
    article67.expected .established .negated .negated .negated .negated =
        .negated ∧
      article67.expected .established .negated .negated .negated
        .undetermined = .undetermined ∧
      article67.expected .negated .negated .negated .negated .established =
        .negated ∧
      article67.expected .undetermined .negated .negated .negated
        .established = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article67_established_iff (c1 c2 c3 c4 overdue : FactStatus) :
    article67.expected c1 c2 c3 c4 overdue = .established ↔
      (c1 = .established ∨ c2 = .established ∨ c3 = .established ∨
        c4 = .established) ∧ overdue = .established := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases overdue <;>
    decide

theorem article67_negated_iff (c1 c2 c3 c4 overdue : FactStatus) :
    article67.expected c1 c2 c3 c4 overdue = .negated ↔
      (c1 = .negated ∧ c2 = .negated ∧ c3 = .negated ∧
        c4 = .negated) ∨ overdue = .negated := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases overdue <;>
    decide

/-! ## 第68条：火灾时不履行疏散义务五至十日拘留 -/

@[legal_model] def article68 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option DetentionRange) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 68, "1"⟩,
        "人员密集场所发生火灾，该场所的现场工作人员不履行组织、引导在场人员疏散的义务，情节严重，尚不构成犯罪的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "人员密集场所发生火灾、该场所的现场工作人员不履行组织、引导在场人员疏散的义务、情节严重且尚不构成犯罪时，拘留为五日以上十日以下。"
     scopeNote := "只核第68条拘留区间；四项前提任一被否定时区间无结果，任一未定且其余确立时区间无结果，不以拘留档冒充；尚不构成犯罪被否定表示本条不适用，不编码为无处罚。"
     externalFacts := ["人员密集场所是否发生火灾",
       "该场所的现场工作人员是否不履行组织、引导在场人员疏散的义务",
       "是否情节严重",
       "是否尚不构成犯罪"] },
   fun fire failure serious notCrime =>
     match fire, failure, serious, notCrime with
     | .established, .established, .established, .established =>
         some ⟨5, 10⟩
     | _, _, _, _ => none⟩

theorem article68_established :
    article68.expected .established .established .established
        .established = some ⟨5, 10⟩ := rfl

theorem article68_gates :
    article68.expected .negated .established .established .established =
        none ∧
      article68.expected .established .negated .established .established =
        none ∧
      article68.expected .established .established .negated .established =
        none ∧
      article68.expected .established .established .established .negated =
        none ∧
      article68.expected .established .established .undetermined
        .established = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article68_range_characterization
    (fire failure serious notCrime : FactStatus)
    (range : DetentionRange) :
    article68.expected fire failure serious notCrime = some range ↔
      fire = .established ∧ failure = .established ∧
        serious = .established ∧ notCrime = .established ∧
        range = ⟨5, 10⟩ := by
  cases fire <;> cases failure <;> cases serious <;> cases notCrime <;>
    simp [article68, eq_comm]

theorem article68_within_article64_detention :
    article68.expected .established .established .established
        .established = some ⟨5, 10⟩ ∧ (5 : Nat) < 10 ∧ (10 : Nat) < 15 := by
  exact ⟨rfl, by decide, by decide⟩

/-! ## 第69条第1款：消防技术服务机构两档罚款与资格后果 -/

@[legal_model] def article69Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → InstitutionFineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 69, "1"⟩,
        "消防设施维护保养检测、消防安全评估等消防技术服务机构，不具备从业条件从事消防技术服务活动或者出具虚假文件的，由消防救援机构责令改正，处五万元以上十万元以下罚款，并对直接负责的主管人员和其他直接责任人员处一万元以上五万元以下罚款；不按照国家标准、行业标准开展消防技术服务活动的，责令改正，处五万元以下罚款，并对直接负责的主管人员和其它直接责任人员处一万元以下罚款；"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_034", "2021-04-29", 69, "1"⟩,
         "情节严重的，依法责令停止执业或者吊销相应资格；造成重大损失的，由相关部门吊销营业执照，并对有关责任人员采取终身市场禁入措施"⟩,
       .relatedProvision, "情节严重与造成重大损失的资格后果在本款后段规定。"⟩]
     conclusion := "消防设施维护保养检测、消防安全评估等消防技术服务机构不具备从业条件从事消防技术服务活动或者出具虚假文件时机构罚款五万元以上十万元以下、责任人员罚款一万元以上五万元以下；不按照国家标准、行业标准开展消防技术服务活动时机构罚款五万元以下、责任人员罚款一万元以下；任一行为确立且情节严重时停止执业或者吊销相应资格触发成立，造成重大损失时吊销营业执照并终身市场禁入触发成立。"
     scopeNote := "只核第69条第1款两档罚款与两项资格后果触发；责令改正、没收违法所得、赔偿责任不在本结论内；两类行为同时确立或者一类确立另一类未定时罚款档次不能确定、区间无结果，待法学复核竞合口径；情节严重或者重大损失未定时相应触发未定。"
     externalFacts := ["消防设施维护保养检测、消防安全评估等消防技术服务机构是否不具备从业条件从事消防技术服务活动",
       "消防设施维护保养检测、消防安全评估等消防技术服务机构是否出具虚假文件",
       "消防设施维护保养检测、消防安全评估等消防技术服务机构是否不按照国家标准、行业标准开展消防技术服务活动",
       "是否情节严重",
       "是否造成重大损失"] },
   fun unqualified falseDoc nonstandard serious majorLoss =>
     let grave := unqualified.or falseDoc
     let anyConduct := grave.or nonstandard
     match grave, nonstandard with
     | .established, .negated =>
         ⟨some ⟨5000000, 10000000⟩, some ⟨1000000, 5000000⟩,
           anyConduct.and serious, anyConduct.and majorLoss⟩
     | .negated, .established =>
         ⟨some ⟨0, 5000000⟩, some ⟨0, 1000000⟩,
           anyConduct.and serious, anyConduct.and majorLoss⟩
     | _, _ =>
         ⟨none, none, anyConduct.and serious,
           anyConduct.and majorLoss⟩⟩

theorem article69Paragraph1_grave_tier :
    article69Paragraph1.expected .established .undetermined .negated
        .negated .negated =
        ⟨some ⟨5000000, 10000000⟩, some ⟨1000000, 5000000⟩,
          .negated, .negated⟩ ∧
      article69Paragraph1.expected .undetermined .established .negated
        .negated .negated =
        ⟨some ⟨5000000, 10000000⟩, some ⟨1000000, 5000000⟩,
          .negated, .negated⟩ := by
  exact ⟨rfl, rfl⟩

theorem article69Paragraph1_nonstandard_tier_and_triggers :
    article69Paragraph1.expected .negated .negated .established
        .established .established =
        ⟨some ⟨0, 5000000⟩, some ⟨0, 1000000⟩,
          .established, .established⟩ ∧
      article69Paragraph1.expected .established .negated .negated
        .undetermined .undetermined =
        ⟨some ⟨5000000, 10000000⟩, some ⟨1000000, 5000000⟩,
          .undetermined, .undetermined⟩ := by
  exact ⟨rfl, rfl⟩

theorem article69Paragraph1_gates :
    (article69Paragraph1.expected .established .negated .established
        .negated .negated).institutionFine = none ∧
      (article69Paragraph1.expected .established .negated .undetermined
        .negated .negated).institutionFine = none ∧
      (article69Paragraph1.expected .negated .negated .negated
        .established .established).stopPractice = .negated ∧
      (article69Paragraph1.expected .undetermined .negated .negated
        .established .negated).stopPractice = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article69Paragraph1_tiers_meet :
    (article69Paragraph1.expected .negated .negated .established
        .negated .negated).institutionFine = some ⟨0, 5000000⟩ ∧
      (article69Paragraph1.expected .established .negated .negated
        .negated .negated).institutionFine =
        some ⟨5000000, 10000000⟩ ∧
      (article69Paragraph1.expected .negated .negated .established
        .negated .negated).personFine = some ⟨0, 1000000⟩ ∧
      (article69Paragraph1.expected .established .negated .negated
        .negated .negated).personFine = some ⟨1000000, 5000000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第69条第2款：出具失实文件赔偿与资格后果 -/

@[legal_model] def article69Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → CompensationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_04_034", "2021-04-29", 69, "2"⟩,
        "前款规定的机构出具失实文件，给他人造成损失的，依法承担赔偿责任；造成重大损失的，由消防救援机构依法责令停止执业或者吊销相应资格，由相关部门吊销营业执照，并对有关责任人员采取终身市场禁入措施。"⟩
     methods := [.literal]
     conclusion := "前款规定的机构出具失实文件且给他人造成损失时依法承担赔偿责任的触发成立；出具失实文件且造成重大损失时停止执业或者吊销相应资格、吊销营业执照并终身市场禁入的触发成立。"
     scopeNote := "只核第69条第2款赔偿与资格后果触发，不建模赔偿金额；重大损失未定时资格后果触发未定，损失未定时赔偿触发未定。"
     externalFacts := ["前款规定的机构是否出具失实文件",
       "是否给他人造成损失",
       "是否造成重大损失"] },
   fun inaccurate loss majorLoss =>
     ⟨inaccurate.and loss, inaccurate.and majorLoss⟩⟩

theorem article69Paragraph2_established :
    article69Paragraph2.expected .established .established .established =
        ⟨.established, .established⟩ ∧
      article69Paragraph2.expected .established .established .negated =
        ⟨.established, .negated⟩ := by
  exact ⟨rfl, rfl⟩

theorem article69Paragraph2_gates :
    article69Paragraph2.expected .negated .established .established =
        ⟨.negated, .negated⟩ ∧
      article69Paragraph2.expected .established .negated .negated =
        ⟨.negated, .negated⟩ ∧
      article69Paragraph2.expected .undetermined .established .established =
        ⟨.undetermined, .undetermined⟩ ∧
      article69Paragraph2.expected .established .undetermined .undetermined =
        ⟨.undetermined, .undetermined⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem article69Paragraph2_compensation_iff
    (inaccurate loss majorLoss : FactStatus) :
    (article69Paragraph2.expected inaccurate loss majorLoss).compensation =
        .established ↔
      inaccurate = .established ∧ loss = .established := by
  cases inaccurate <;> cases loss <;> cases majorLoss <;> decide +revert

theorem article69Paragraph2_stop_and_ban_iff
    (inaccurate loss majorLoss : FactStatus) :
    (article69Paragraph2.expected inaccurate loss majorLoss).stopAndBan =
        .established ↔
      inaccurate = .established ∧ majorLoss = .established := by
  cases inaccurate <;> cases loss <;> cases majorLoss <;> decide +revert

end CnLaw.Semantics.Administrative.FireProtection.PenaltyTiers
