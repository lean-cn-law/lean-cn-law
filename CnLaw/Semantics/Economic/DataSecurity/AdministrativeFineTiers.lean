import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 数据安全法行政罚款分档与双罚制

《中华人民共和国数据安全法》（2021-06-10 通过，2021-09-01 施行）第 45、46、48 条。
按违法情形逐档给出组织罚款与直接责任人员罚款的法定区间，金额单位为元。
一般档与加重档在 50 万元、100 万元、200 万元等端点发生含本数读法下的重叠；
「以上」「以下」是否含本数，以及外部情节是否成立，均不得由模型自行推定。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.AdministrativeFineTiers

open CnLaw CnLaw.Organization

/-- 第 45 条第 1 款前段：不履行第 27、29、30 条义务的一般档组织罚款区间。 -/
@[legal_model] def art45BaseOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 45 "1"
       "开展数据处理活动的组织、个人不履行本法第二十七条、第二十九条、第三十条规定的数据安全保护义务的，由有关主管部门责令改正，给予警告，可以并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；"
     methods := [.literal, .systematic]
     conclusion := "五万元以上五十万元以下，可以并处；与直接责任人员一万元以上十万元以下并存。"
     scopeNote := "「可以并处」属裁量授权，并非必罚；一般档上限与加重档下限同为五十万元。"
     assumptions := ["金额单位为元，区间以法定上下限表示，实际数额由有权机关裁量。"]
     externalFacts := ["是否已责令改正、是否拒不改正或者造成大量数据泄露等严重后果。"] },
   (50000, 500000)⟩

/-- 第 45 条第 1 款后段：拒不改正或造成大量数据泄露等严重后果的加重档组织罚款区间。 -/
@[legal_model] def art45AggravatedOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 45 "1"
       "拒不改正或者造成大量数据泄露等严重后果的，处五十万元以上二百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "五十万元以上二百万元以下；并可以责令暂停相关业务、停业整顿、吊销许可或营业执照。"
     scopeNote := "构成要件为拒不改正或者造成大量数据泄露等严重后果，属外部核定事实。"
     externalFacts := ["是否已责令改正且拒不改正、是否造成大量数据泄露等严重后果。"] },
   (500000, 2000000)⟩

/-- 第 45 条第 2 款：违反国家核心数据管理制度并危害国家主权、安全和发展利益的组织罚款区间。 -/
@[legal_model] def art45CoreOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 45 "2"
       "违反国家核心数据管理制度，危害国家主权、安全和发展利益的，由有关主管部门处二百万元以上一千万元以下罚款，并根据情况责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "二百万元以上一千万元以下；本款未单列直接责任人员罚款。"
     scopeNote := "与第 45 条第 1 款系不同违法行为，不得把两款区间当作同一行为的连续递进档。"
     externalFacts := ["是否违反国家核心数据管理制度并危害国家主权、安全和发展利益；是否构成犯罪。"] },
   (2000000, 10000000)⟩

/-- 第 46 条前段：违反第 31 条向境外提供重要数据的一般档组织罚款区间。 -/
@[legal_model] def art46BaseOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 46 "1"
       "违反本法第三十一条规定，向境外提供重要数据的，由有关主管部门责令改正，给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；"
     methods := [.literal, .systematic]
     conclusion := "十万元以上一百万元以下，可以并处；责任人员一万元以上十万元以下，可以处。"
     scopeNote := "重要数据范围须依国家数据分类分级保护制度另行核定，不在本模型内推定。" },
   (100000, 1000000)⟩

/-- 第 46 条后段：情节严重的加重档组织罚款区间。 -/
@[legal_model] def art46SeriousOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 46 "1"
       "情节严重的，处一百万元以上一千万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "一百万元以上一千万元以下；责任人员十万元以上一百万元以下。"
     scopeNote := "情节严重的认定属外部核定事实；一般档上限与加重档下限同为一百万元。" },
   (1000000, 10000000)⟩

/-- 第 48 条第 1 款：拒不配合数据调取的组织罚款区间，「并处」为羁束义务。 -/
@[legal_model] def art48RefusalOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 48 "1"
       "违反本法第三十五条规定，拒不配合数据调取的，由有关主管部门责令改正，给予警告，并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "五万元以上五十万元以下，并处；责任人员一万元以上十万元以下，处。"
     scopeNote := "与第 45 条「可以并处」不同，本款为「并处」，罚款无裁量免除空间。" },
   (50000, 500000)⟩

/-- 第 48 条第 2 款前段：未经批准向外国司法或者执法机构提供数据的一般档组织罚款区间。 -/
@[legal_model] def art48ForeignBaseOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 48 "2"
       "违反本法第三十六条规定，未经主管机关批准向外国司法或者执法机构提供数据的，由有关主管部门给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；"
     methods := [.literal, .systematic]
     conclusion := "十万元以上一百万元以下，可以并处；责任人员一万元以上十万元以下，可以处。"
     scopeNote := "是否经主管机关批准属外部核定事实，未批准不当然等于造成严重后果。" },
   (100000, 1000000)⟩

/-- 第 48 条第 2 款后段：造成严重后果的加重档组织罚款区间。 -/
@[legal_model] def art48ForeignSeriousOrg : LegalModel (Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-09-01"⟩ 48 "2"
       "造成严重后果的，处一百万元以上五百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上五十万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "一百万元以上五百万元以下；责任人员五万元以上五十万元以下。"
     scopeNote := "一般档上限与加重档下限同为一百万元。" },
   (1000000, 5000000)⟩

/-- 区间包含判定。inclusive 为 true 时两端均含本数，为 false 时上限不含本数。
「以上」「以下」的等号读法未在法条中逐字明示，故两读法并列，不自行择一。 -/
@[legal_model] def withinBand : LegalModel (Bool → Nat → Nat × Nat → Bool) :=
  ⟨{ art45BaseOrg.reading with
     conclusion := "含本数读法判为下限≤金额≤上限；严格上限读法判为下限≤金额<上限。"
     scopeNote := "同一金额在不同读法下可能落入相邻两档或仅落入一档，须按有权依据核定等号归属。" },
   fun inclusive x (lo, hi) => decide (lo ≤ x ∧ (if inclusive then x ≤ hi else x < hi))⟩

theorem withinBand_iff (inclusive : Bool) (x lo hi : Nat) :
    withinBand.expected inclusive x (lo, hi) = true ↔
      lo ≤ x ∧ (if inclusive then x ≤ hi else x < hi) := by
  simp [withinBand]

/-- 第 45 条一般档上限与加重档下限同为五十万元：含本数读法下两档重叠，严格上限读法下仅加重档包含。 -/
theorem art45_fifty_wan_boundary :
    withinBand.expected true 500000 art45BaseOrg.expected = true ∧
    withinBand.expected true 500000 art45AggravatedOrg.expected = true ∧
    withinBand.expected false 500000 art45BaseOrg.expected = false ∧
    withinBand.expected false 500000 art45AggravatedOrg.expected = true := by
  decide

/-- 第 45 条加重档上限与第 45 条第 2 款下限同为二百万元，但两款构成要件不同，不得混算为同一行为递进。 -/
theorem art45_two_million_boundary :
    withinBand.expected true 2000000 art45AggravatedOrg.expected = true ∧
    withinBand.expected true 2000000 art45CoreOrg.expected = true ∧
    withinBand.expected false 2000000 art45AggravatedOrg.expected = false ∧
    withinBand.expected false 2000000 art45CoreOrg.expected = true := by
  decide

/-- 第 46 条一般档上限与加重档下限同为一百万元，含本数与严格上限读法分歧。 -/
theorem art46_one_million_boundary :
    withinBand.expected true 1000000 art46BaseOrg.expected = true ∧
    withinBand.expected true 1000000 art46SeriousOrg.expected = true ∧
    withinBand.expected false 1000000 art46BaseOrg.expected = false ∧
    withinBand.expected false 1000000 art46SeriousOrg.expected = true := by
  decide

/-- 第 48 条第 2 款一般档上限与加重档下限同为一百万元，含本数与严格上限读法分歧。 -/
theorem art48_one_million_boundary :
    withinBand.expected true 1000000 art48ForeignBaseOrg.expected = true ∧
    withinBand.expected true 1000000 art48ForeignSeriousOrg.expected = true ∧
    withinBand.expected false 1000000 art48ForeignBaseOrg.expected = false ∧
    withinBand.expected false 1000000 art48ForeignSeriousOrg.expected = true := by
  decide

/-- 各档区间均非空且组织罚款上限不超过一千万元；关键端点数值锁定。 -/
theorem bands_nonempty_and_capped :
    art45BaseOrg.expected.1 < art45BaseOrg.expected.2 ∧
    art45AggravatedOrg.expected.1 < art45AggravatedOrg.expected.2 ∧
    art45CoreOrg.expected.1 < art45CoreOrg.expected.2 ∧
    art46BaseOrg.expected.1 < art46BaseOrg.expected.2 ∧
    art46SeriousOrg.expected.1 < art46SeriousOrg.expected.2 ∧
    art48RefusalOrg.expected.1 < art48RefusalOrg.expected.2 ∧
    art48ForeignBaseOrg.expected.1 < art48ForeignBaseOrg.expected.2 ∧
    art48ForeignSeriousOrg.expected.1 < art48ForeignSeriousOrg.expected.2 ∧
    art45CoreOrg.expected.2 ≤ 10000000 ∧
    art45BaseOrg.expected = (50000, 500000) ∧
    art45CoreOrg.expected = (2000000, 10000000) ∧
    art48RefusalOrg.expected = (50000, 500000) := by
  decide

/-- 严格上限读法下，五十万元整不属于一般档而属于加重档；四万九千九百九十九元则只属于一般档。 -/
theorem boundary_examples :
    withinBand.expected false 500000 art45BaseOrg.expected = false ∧
    withinBand.expected false 500000 art45AggravatedOrg.expected = true ∧
    withinBand.expected false 499999 art45BaseOrg.expected = true ∧
    withinBand.expected false 499999 art45AggravatedOrg.expected = false ∧
    withinBand.expected true 49999 art45BaseOrg.expected = false ∧
    withinBand.expected true 50000 art45BaseOrg.expected = true := by
  decide

end CnLaw.Semantics.Economic.DataSecurity.AdministrativeFineTiers
