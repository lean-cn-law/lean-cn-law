import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 居民委员会组织法、村民委员会组织法的下属委员会（2025年修订、修正）

两部法律均于2025年10月28日公布，2026年1月1日起施行，分别核定版别。
政府法院转载全文：
https://www.sdcourt.gov.cn/hzycfy/381728/381729/44518161/index.html
https://www.sdcourt.gov.cn/hzycfy/381728/381729/44531262/index.html
第9条逐字核对仓库固定镜像。宪法第111条的三个明列类型在两部法律中
继续使用；新增加的环境和物业管理、人居环境、老年人和妇女儿童工作等委员会
不能从宪法中的“等”单独推定。按需要设置和人口少的例外是各具体组织法的条件，
也不能反向认定2018年宪法施行当日已有2025年法的全部具体规定。
-/
namespace CnLaw.Semantics.GrassrootsAutonomy
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

inductive ResidentsEdition where | revised2025 deriving DecidableEq, Repr
inductive VillagersEdition where | amended2025 deriving DecidableEq, Repr

@[legal_edition_family] def residentsFamily : CnLaw.Edition.Family ResidentsEdition :=
  { instrument := "cn_02_016"
    registered := [(.revised2025, ⟨⟨"cn_02_016","2025-10-28"⟩,"中华人民共和国城市居民委员会组织法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

@[legal_edition_family] def villagersFamily : CnLaw.Edition.Family VillagersEdition :=
  { instrument := "cn_02_033"
    registered := [(.amended2025, ⟨⟨"cn_02_033","2025-10-28"⟩,"中华人民共和国村民委员会组织法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

/-! ## 第9条：补充明列的组织类别 -/

@[legal_model] def environmentPropertyType : OrgType := ⟨"prc.grassroots.environment_property"⟩
@[legal_model] def environmentPropertyClass : LegalModel OrgType :=
  ⟨{ source := residentsFamily.source .revised2025 9 "1" "居民委员会根据需要设人民调解、治安保卫、公共卫生、环境和物业管理、老年人和妇女儿童工作等委员会。"
     methods := [.literal]
     conclusion := "居民委员会可以根据需要设环境和物业管理委员会。"
     scopeNote := "只登记明列组织类别，不推断具体物业权责或实际成立。" }, environmentPropertyType⟩
@[legal_model, legal_organization] def environmentPropertyNames : IdentityNames environmentPropertyClass :=
  ⟨["环境和物业管理委员会"], by decide, by decide, by decide, false,
    [("环境和物业管理委员会",["环境和物业管理","委员会"])]⟩

@[legal_model] def elderlyWomenChildrenType : OrgType := ⟨"prc.grassroots.elderly_women_children"⟩
@[legal_model] def elderlyWomenChildrenClass : LegalModel OrgType :=
  ⟨{ source := residentsFamily.source .revised2025 9 "1" "居民委员会根据需要设人民调解、治安保卫、公共卫生、环境和物业管理、老年人和妇女儿童工作等委员会。"
     methods := [.literal]
     conclusion := "老年人和妇女儿童工作委员会是本条明列的组织类别。"
     scopeNote := "类别登记不证明某地域机构已经设立或取得全部专项权限。" }, elderlyWomenChildrenType⟩
@[legal_model, legal_organization] def elderlyWomenChildrenNames : IdentityNames elderlyWomenChildrenClass :=
  ⟨["老年人和妇女儿童工作委员会"], by decide, by decide, by decide, false,
    [("老年人和妇女儿童工作委员会",["老年人和妇女儿童工作","委员会"])]⟩

@[legal_model] def ruralEnvironmentType : OrgType := ⟨"prc.grassroots.rural_environment"⟩
@[legal_model] def ruralEnvironmentClass : LegalModel OrgType :=
  ⟨{ source := villagersFamily.source .amended2025 9 "1" "村民委员会根据需要设人民调解、治安保卫、公共卫生、人居环境、老年人和妇女儿童工作等委员会。村民委员会成员可以兼任下属委员会的成员。人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作。"
     methods := [.literal]
     conclusion := "村民委员会可以根据需要设人居环境委员会。"
     scopeNote := "与城市环境和物业管理委员会分别登记，不依名称相似推定同类权限。" }, ruralEnvironmentType⟩
@[legal_model, legal_organization] def ruralEnvironmentNames : IdentityNames ruralEnvironmentClass :=
  ⟨["人居环境委员会"], by decide, by decide, by decide, false,
    [("人居环境委员会",["人居环境","委员会"])]⟩

/-! ## 居民委员会组织法第9条第一款：完整设立清单 -/

@[legal_model] def residentsList : LegalModel (List GrassrootsDuty) :=
  ⟨environmentPropertyClass.reading,
   [.establish mediationCommitteeType,.establish securityCommitteeType,.establish healthCommitteeType,
    .establish environmentPropertyType,.establish elderlyWomenChildrenType,.otherCommittees]⟩

@[legal_model] def residentsMapping : LegalModel.EnumerationMapping residentsList :=
  ⟨[("人民调解",[.establish mediationCommitteeType]),("治安保卫",[.establish securityCommitteeType]),
    ("公共卫生",[.establish healthCommitteeType]),("环境和物业管理",[.establish environmentPropertyType]),
    ("老年人和妇女儿童工作",[.establish elderlyWomenChildrenType]),("等委员会",[.otherCommittees])],
    by decide, by decide, by decide, by decide⟩

@[norm_projection] def residentsProjection : LegalModel.EnumerationProjection residentsList :=
  { relation := .permission, paragraphRelations := [.permission], actor := "居民委员会"
    prerequisites := ["根据需要"]
    decode := (LegalModel.EnumerationSyntax.mk "根据需要设" "委员会" "、" "等" GrassrootsDuty.otherCommittees).decode residentsMapping.decode
    variants := [(fun t => t.replace "等委员会" "委员会",some false),
                 (fun t => t.replace "、环境和物业管理" "",some false),
                 (fun t => t.replace "环境和物业管理" "人居环境",none)]
    wrongActors := ["村民委员会"], auditModelOmissions := true }

/-! ## 村民委员会组织法第9条：区分设立、成员兼任与少人口例外 -/

@[legal_model, legal_non_action] inductive VillageProvision where
  | committee (kind : OrgType) | otherCommittees | concurrentMembers | omitAndAllocate
  deriving DecidableEq, Repr

@[legal_model] def villagersList : LegalModel (List VillageProvision) :=
  ⟨ruralEnvironmentClass.reading,
   [.committee mediationCommitteeType,.committee securityCommitteeType,.committee healthCommitteeType,
    .committee ruralEnvironmentType,.committee elderlyWomenChildrenType,.otherCommittees,.concurrentMembers,.omitAndAllocate]⟩

@[legal_model] def villagersMapping : LegalModel.EnumerationMapping villagersList :=
  ⟨[("人民调解",[.committee mediationCommitteeType]),("治安保卫",[.committee securityCommitteeType]),
    ("公共卫生",[.committee healthCommitteeType]),("人居环境",[.committee ruralEnvironmentType]),
    ("老年人和妇女儿童工作",[.committee elderlyWomenChildrenType]),("等委员会",[.otherCommittees]),
    ("村民委员会成员可以兼任下属委员会的成员",[.concurrentMembers]),
    ("人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作",[.omitAndAllocate])],
    by decide, by decide, by decide, by decide⟩

/-- 提取将三个句子整合为一个 what 字段，并缩略两处已审定的主体指称。
完整条件“根据需要”保留在 what，未结构化进 cond；该条件的结构覆盖仍是部分。
例外则须独立核对 exc，不从前句设立范围推断适用。 -/
@[legal_auxiliary "映射已审定的提取表达，未知分句不可忽略"]
def decodeVillageProvision (text : String) : Option (List VillageProvision) :=
  let form : LegalModel.EnumerationSyntax VillageProvision :=
    ⟨"根据需要设","委员会","、","等",.otherCommittees⟩
  LegalModel.decodeCoveredClauses "；" (fun clause =>
    if clause.startsWith form.leading then form.decode villagersMapping.decode clause
    else if clause == "成员可以兼任下属委员会的成员" then
      villagersMapping.decode "村民委员会成员可以兼任下属委员会的成员"
    else if clause == "人口少的村可以不设下属委员会，由成员分工负责有关工作" then
      villagersMapping.decode "人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作"
    else none) text

@[norm_projection] def villagersProjection : LegalModel.EnumerationProjection villagersList :=
  { relation := .permission, paragraphRelations := [.permission], actor := "村民委员会"
    prerequisites := []
    exceptions := ["人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作"]
    decode := decodeVillageProvision
    variants := [(fun t => t.replace "等委员会" "委员会",some false),
                 (fun t => t.replace "；成员可以兼任下属委员会的成员" "",some false)]
    wrongActors := ["居民委员会"], auditModelOmissions := true }

/-- 人口少及成员分工分别为外部事实；本条是可以不设下属委员会的特殊规定，
不是小村不得设委员会，也不是在缺乏分工时自动豁免职责。 -/
@[legal_model] def villageOmitPermission (small assignedWork : FactStatus) : FactStatus :=
  small.and assignedWork

@[legal_model] def villageOmitBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨villagersList.reading, villageOmitPermission⟩

example : villageOmitPermission .established .undetermined = .undetermined := by decide

end CnLaw.Semantics.GrassrootsAutonomy
