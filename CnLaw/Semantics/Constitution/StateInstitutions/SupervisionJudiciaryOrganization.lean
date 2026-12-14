import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 监察、审判、检察机关的组织关系（第125、126、132、133、137、138条）

区分监察机关领导关系、最高法院监督审判工作与最高检领导检察工作。
此处只形式化组织法明示的关系类型与事项，并不确认某个地区的具体机关已经存在
或享有特定个案的职权。实际机关使用已核实的 Organization.OrgRecord 与日期地域档案。
-/
namespace CnLaw.Semantics.Constitution.SupervisionJudiciaryOrganization

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第125、132、137条第二款：领导与监督的作用事项 -/

/-- 仅为三条明列的组织关系事项，不能由相似层级推断全部事务的权限。 -/
@[legal_model, legal_non_action] inductive Work where
  | supervisoryWork | trialWork | procuratorialWork
  deriving DecidableEq

@[legal_model] def relationWorks : LegalModel (List Work) :=
  ⟨{ source := constitutionFamily.source .amended2018 125 "2" "国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作。"
     methods := [.literal,.systematic]
     conclusion := "分别核对监察机关工作、审判工作、检察机关工作。"
     scopeNote := "只涉及各款规定的组织关系事项。"
     supporting := [⟨constitutionFamily.source .amended2018 132 "2" "最高人民法院监督地方各级人民法院和专门人民法院的审判工作，上级人民法院监督下级人民法院的审判工作。",.relatedProvision,"审判工作。 "⟩,
       ⟨constitutionFamily.source .amended2018 137 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作，上级人民检察院领导下级人民检察院的工作。",.relatedProvision,"检察机关工作。 "⟩] },
    [.supervisoryWork,.trialWork,.procuratorialWork]⟩

@[legal_model] def relationWorksMapping : LegalModel.EnumerationMapping relationWorks :=
  ⟨[("监察委员会的工作",[.supervisoryWork]),("审判工作",[.trialWork]),("人民检察院的工作",[.procuratorialWork])],
    by decide, by decide, by decide, by decide⟩

/-- 只判断明文中的国家级机关与法定类别的工作关系。
上级、下级地方机关是个案身份及层级事实，不能自动由类型同名推定。 -/
@[legal_model] def nationalRelation (principal : OrgId) (targetClass : OrgType) (work : Work) :
    Option OrgRelationKind :=
  match work with
  | .supervisoryWork =>
      if principal == nationalSupervisionCommissionOrgId && targetClass == localSupervisionType then
        some .superiorOf else none
  | .trialWork =>
      if principal == supremeCourtOrgId &&
        [localCourtType,specialCourtType,militaryCourtType].contains targetClass then
        some .supervises else none
  | .procuratorialWork =>
      if principal == supremeProcuratorateOrgId &&
        [localProcuratorateType,specialProcuratorateType,militaryProcuratorateType].contains targetClass then
        some .superiorOf else none

@[legal_model] def nationalRelationBinding : LegalModel (OrgId → OrgType → Work → Option OrgRelationKind) :=
  ⟨{ source := relationWorks.reading.source
     methods := [.literal,.systematic]
     conclusion := "国家监察委员会领导地方监察委员会工作；最高法院监督地方、专门法院审判工作；最高检领导地方、专门检察院工作。"
     scopeNote := "领导关系用 superiorOf、审判工作监督用 supervises 表示；其余未建模权限为 none。"
     supporting := relationWorks.reading.supporting }, nationalRelation⟩

/-! ## 第126、133、138条：国家级机关负责对象 -/

/-- 三条分别列举的两个国家级权力机关，复用同一机关身份。 -/
@[legal_model] def nationalAccountability : List OrgId := [npcOrgId,npcscOrgId]

@[legal_model] def supervisionAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 126 "1" "国家监察委员会对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级监察委员会对产生它的国家权力机关和上一级监察委员会负责。"
     methods := [.literal]
     conclusion := "国家监察委员会对全国人大及常委会负责。"
     scopeNote := "仅国家级名单；地方关系另核。负责不自动增加报告义务。" }, nationalAccountability⟩

@[legal_model] def supervisionAccountabilityMapping : LegalModel.EnumerationMapping supervisionAccountability :=
  ⟨[("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])],
    by decide, by decide, by decide, by decide⟩

@[legal_model] def courtAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 133 "1" "最高人民法院对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级人民法院对产生它的国家权力机关负责。"
     methods := [.literal]
     conclusion := "最高人民法院对全国人大及常委会负责。"
     scopeNote := "本条不据此推出地方人民法院对上级法院承担同种负责义务。" }, nationalAccountability⟩

@[legal_model] def courtAccountabilityMapping : LegalModel.EnumerationMapping courtAccountability :=
  ⟨[("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])],
    by decide, by decide, by decide, by decide⟩

@[legal_model] def procuratorateAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 138 "1" "最高人民检察院对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级人民检察院对产生它的国家权力机关和上级人民检察院负责。"
     methods := [.literal]
     conclusion := "最高人民检察院对全国人大及常委会负责。"
     scopeNote := "仅本条国家级机关的明列负责对象，个案负责机制另核。" }, nationalAccountability⟩

@[legal_model] def procuratorateAccountabilityMapping : LegalModel.EnumerationMapping procuratorateAccountability :=
  ⟨[("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])],
    by decide, by decide, by decide, by decide⟩

/-! ### 地方各级机关负责关系

实际产生它的权力机关和上级相应机关，必须依据具体层级和机关身份分别确认。
-/

@[legal_model, legal_non_action] inductive AccountabilityBasis where
  | creatingStatePowerOrgan | superiorSupervision | superiorProcuratorate
  deriving DecidableEq

@[legal_model] def localAccountability (category : OrgType) : List AccountabilityBasis :=
  if category == localSupervisionType then [.creatingStatePowerOrgan,.superiorSupervision]
  else if category == localCourtType then [.creatingStatePowerOrgan]
  else if category == localProcuratorateType then [.creatingStatePowerOrgan,.superiorProcuratorate]
  else []

@[legal_model] def localAccountabilityBinding : LegalModel (OrgType → List AccountabilityBasis) :=
  ⟨{ source := supervisionAccountability.reading.source
     methods := [.literal,.systematic]
     conclusion := "地方监察委员会、地方检察院还向各自上级机关负责；地方人民法院本条只列产生它的国家权力机关。"
     scopeNote := "其他机关的负责对象和具体身份待别的法源，空名单不表示不存在其他法律义务。"
     supporting := [⟨courtAccountability.reading.source,.relatedProvision,"地方人民法院。 "⟩,
       ⟨procuratorateAccountability.reading.source,.relatedProvision,"地方人民检察院。 "⟩] }, localAccountability⟩

@[legal_model] def localAccountabilityKinds : LegalModel (List AccountabilityBasis) :=
  ⟨localAccountabilityBinding.reading,[.creatingStatePowerOrgan,.superiorSupervision,.superiorProcuratorate]⟩

@[legal_model] def localAccountabilityKindsMapping : LegalModel.EnumerationMapping localAccountabilityKinds :=
  ⟨[("产生它的国家权力机关",[.creatingStatePowerOrgan]),("上一级监察委员会",[.superiorSupervision]),("上级人民检察院",[.superiorProcuratorate])],
    by decide, by decide, by decide, by decide⟩

example : nationalRelation supremeCourtOrgId localCourtType .trialWork = some .supervises := by decide
example : nationalRelation supremeCourtOrgId localCourtType .procuratorialWork = none := by decide
example : nationalRelation supremeProcuratorateOrgId localProcuratorateType .procuratorialWork = some .superiorOf := by decide
example : localAccountability localCourtType = [.creatingStatePowerOrgan] := by decide
example : localAccountability localSupervisionType = [.creatingStatePowerOrgan,.superiorSupervision] := by decide

end CnLaw.Semantics.Constitution.SupervisionJudiciaryOrganization
