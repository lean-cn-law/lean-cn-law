import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.OrganizationIdentity
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 宪法中的具名中央机关身份（第57、85、93、124、129、132、135、137条）

本文件只统一原文指称的稳定组织身份。原有机关键值仍复用既有组织档案，不重复创建。条文规定的组织地位、具体职权、
程序和历史版别的适用仍由各专题分别解释。中文简称没有原文证据时不猜测。
-/
namespace CnLaw.Semantics.OrganizationAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution

/-! ## 第57条：全国人民代表大会 -/

@[legal_model] def npcIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 57) "1" "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"
     methods := [.literal]
     conclusion := "全国人民代表大会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, npcOrgId⟩

@[legal_model, legal_organization] def npcNames : IdentityNames npcIdentity :=
  ⟨["中华人民共和国全国人民代表大会","全国人民代表大会"], by decide, by decide, by decide, true⟩

/-! ## 第57条：全国人民代表大会常务委员会 -/

@[legal_model] def npcscIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 57) "1" "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"
     methods := [.literal]
     conclusion := "全国人民代表大会常务委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, npcscOrgId⟩

@[legal_model, legal_organization] def npcscNames : IdentityNames npcscIdentity :=
  ⟨["全国人民代表大会常务委员会"], by decide, by decide, by decide, false⟩

/-! ## 第85条：国务院 -/

@[legal_model] def stateCouncilIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 85) "1" "中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。"
     methods := [.literal]
     conclusion := "国务院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, stateCouncilOrgId⟩

@[legal_model, legal_organization] def stateCouncilNames : IdentityNames stateCouncilIdentity :=
  ⟨["中华人民共和国国务院","国务院","中央人民政府"], by decide, by decide, by decide, true⟩

/-! ## 第93条：中央军事委员会 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def centralMilitaryCommissionOrgId : OrgId := ⟨"cn-cmc"⟩

@[legal_model] def centralMilitaryCommissionIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 93) "1" "中华人民共和国中央军事委员会领导全国武装力量。"
     methods := [.literal]
     conclusion := "中央军事委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, centralMilitaryCommissionOrgId⟩

@[legal_model, legal_organization] def centralMilitaryCommissionNames : IdentityNames centralMilitaryCommissionIdentity :=
  ⟨["中华人民共和国中央军事委员会","中央军事委员会"], by decide, by decide, by decide, true⟩

/-! ## 第124条：国家监察委员会 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def nationalSupervisionCommissionOrgId : OrgId := ⟨"cn-nsc"⟩

@[legal_model] def nationalSupervisionCommissionIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 124) "1" "中华人民共和国设立国家监察委员会和地方各级监察委员会。"
     methods := [.literal]
     conclusion := "国家监察委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, nationalSupervisionCommissionOrgId⟩

@[legal_model, legal_organization] def nationalSupervisionCommissionNames : IdentityNames nationalSupervisionCommissionIdentity :=
  ⟨["国家监察委员会"], by decide, by decide, by decide, false⟩

/-! ## 第129条：最高人民法院 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def supremeCourtOrgId : OrgId := ⟨"cn-spc"⟩

@[legal_model] def supremeCourtIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 132) "1" "最高人民法院是最高审判机关。"
     methods := [.literal]
     conclusion := "最高人民法院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。"
     supporting := [⟨constitutionFamily.source .amended2018 (.ordinary 129) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。",.relatedProvision,"该机关的宪法设立依据。"⟩] }, supremeCourtOrgId⟩

@[legal_model, legal_organization] def supremeCourtNames : IdentityNames supremeCourtIdentity :=
  ⟨["最高人民法院"], by decide, by decide, by decide, true⟩

/-! ## 第135条：最高人民检察院 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def supremeProcuratorateOrgId : OrgId := ⟨"cn-spp"⟩

@[legal_model] def supremeProcuratorateIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 137) "1" "最高人民检察院是最高检察机关。"
     methods := [.literal]
     conclusion := "最高人民检察院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。"
     supporting := [⟨constitutionFamily.source .amended2018 (.ordinary 135) "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。",.relatedProvision,"该机关的宪法设立依据。"⟩] }, supremeProcuratorateOrgId⟩

@[legal_model, legal_organization] def supremeProcuratorateNames : IdentityNames supremeProcuratorateIdentity :=
  ⟨["最高人民检察院"], by decide, by decide, by decide, true⟩

/-! ## 第129、135条：地方审判、检察机关类别（不是一个具名机关） -/

@[legal_model] def localCourtType : OrgType := ⟨"prc.local_people_court"⟩

@[legal_model] def localCourtIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 129) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"
     methods := [.literal]
     conclusion := "地方各级人民法院为一类机关，而非全国某一具名法院。"
     scopeNote := "实际法院身份及级别需要个案证据。" }, localCourtType⟩

@[legal_model, legal_organization] def localCourtNames : IdentityNames localCourtIdentity :=
  ⟨["地方各级人民法院"], by decide, by decide, by decide, false⟩

@[legal_model] def localProcuratorateType : OrgType := ⟨"prc.local_people_procuratorate"⟩

@[legal_model] def localProcuratorateIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 135) "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。"
     methods := [.literal]
     conclusion := "地方各级人民检察院为一类机关，而非全国某一具名检察院。"
     scopeNote := "实际检察院身份及级别需要个案证据。" }, localProcuratorateType⟩

@[legal_model, legal_organization] def localProcuratorateNames : IdentityNames localProcuratorateIdentity :=
  ⟨["地方各级人民检察院"], by decide, by decide, by decide, false⟩

-- 同一机关的法定全称和原文明示别称相同，但相邻机关不因此相同。
example : stateCouncilNames.decode "中央人民政府" = some stateCouncilOrgId := by decide
example : npcNames.decode "全国人民代表大会常务委员会" = none := by decide
example : npcOrgId ≠ npcscOrgId := by decide
example : supremeCourtNames.decode "最高人民检察院" = none := by decide

end CnLaw.Semantics.OrganizationAuthority
