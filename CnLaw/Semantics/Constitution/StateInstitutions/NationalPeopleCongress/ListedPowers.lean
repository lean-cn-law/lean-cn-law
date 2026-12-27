import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大其他明列及开放职权（第62条第10—16项）

2018年文本：计划预算、改变或撤销不适当决定、区划及特别行政区、战争和平与其他职权。
开放职权的实际依据须外部核对，不由条文兜底自动产生权限。

## 明列职权和剩余事项
第62条第10、11项审查及批准计划、预算和执行报告；第12项改变或者撤销常委会不适当决定；
第13、14项批准省级单位建置及决定特别行政区设立制度，第15项决定战争和平问题。
行为与事项的对应关系为封闭明列，不把“其他职权”混入上述集合。
第16项的额外权力属于应由最高国家权力机关行使的其他职权，具体事项仍须有相应依据；空证据返回待定而非授权。
实际计划预算内容、决定不适当的认定、特别行政区制度及决议是否生效不由本模型作出。
-/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第10—15项：明列职权及行为对象 -/

open CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.CongressStatus (highest standing)
/- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。
对 actor、action、subject 联合匹配；仅对常委会决定这个对象行使改变或撤销权时才使用不适当事实，其它明列事项按各自行为判断。 -/

/-- A legacy vocabulary view of the already compiled clauses, preserving their
numbered group and source frame. The qualifier test uses the exact attachment's
head instead of another item's or predicate's condition. -/
@[legal_auxiliary "Project the explicit listed vocabulary from the native source frames"]
def listedItemRoutesFor
    (authority : NumberedAuthority NKind ObjectId SourcePayloadBinding ObjectId) :
    List (List (Action × Subject)) :=
  authority.governedRows.filterMap fun (_, clauses) =>
    let pairs := clauses.flatMap fun clause =>
      let actions := clause.actions.filterMap Action.ofObjectId
      (clause.targetIdentities.filterMap Subject.ofObjectId).flatMap fun target =>
        actions.map (·, target)
    -- The enumeration is of legal grants, not of their repeated source occurrences.
    if pairs.isEmpty then none else some pairs.eraseDups

@[legal_auxiliary "Read only the open scope from the native authority"]
def residualBasesFor
    (authority : NumberedAuthority NKind ObjectId SourcePayloadBinding ObjectId) :
    List ResidualPowerBasis :=
  authority.openRows.filterMap fun (_, basis, context) => do
    let bound := context.values.filterMap fun node => node.binding.bind (·.identity)
    guard ([highest.rank, highest.power, highest.category, authority.exercise].all bound.contains &&
      highest.frame.modality? == some .definition &&
      highest.frame.subjectBinding?.bind (·.referent) == some (.organization authority.actor))
    ResidualPowerBasis.ofObjectId basis

@[legal_auxiliary "The actual decision qualifier remains attached to its own source frame"]
def listedPowerFor
    (authority : NumberedAuthority NKind ObjectId SourcePayloadBinding ObjectId)
    (actor : OrgId) (action : Action) (subject : Subject) (impropriety : FactStatus) : FactStatus :=
  if actor != authority.actor || authority.mode != .power then .negated else
    let clauses := authority.governedRows.flatMap Prod.snd
    let matching := clauses.filter fun clause =>
      (clause.actions.filterMap Action.ofObjectId).contains action &&
      (clause.targetIdentities.filterMap Subject.ofObjectId).contains subject
    match matching with
    | [clause] =>
      if !clause.conditions.isEmpty || !clause.restrictions.isEmpty then .undetermined
      else if subject != .standingCommitteeDecision then .established
      else if clause.sourceFrames.any (fun frame =>
        frame.predicate.bind Action.ofObjectId == some action &&
          (frame.argumentAt? .obj).any fun target =>
            target.nominalFrames.any fun nominal =>
              Subject.ofObjectId nominal.head == some subject &&
                (nominal.attachments.any fun edge =>
                  edge.role == .nmod && edge.governed.source == nominal.headBinding.source &&
                    (match edge.facet with
                    | .bound modifier =>
                      (modifier.referent <|> modifier.value.map ObjectRef.object) == some standing.committee
                    | .predication _ => false)) &&
                (nominal.directQualifications.any fun edge =>
                  edge.role == .amod &&
                    edge.modifier.value == ⟨"cn.qualifier.inappropriate"⟩)) then impropriety
      else .undetermined
    | [] => .negated
    | _ => .undetermined

@[legal_model] def listedPower (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  listedPowerFor (StateInstitution.powers.modelInEdition ⟨.amended2018, by decide⟩).expected
    actor action subject impropriety

@[deprecated listedPower (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus := listedPower actor action subject impropriety


@[legal_model] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.10" "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"), methods := [.literal]
      conclusion := "计划预算审查批准、常委会不适当决定的改变撤销、行政区建置及特别行政区制度、战争和平决定分列。"
      scopeNote := "各项行为与对象分别核对；不适当为外部认定。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((listedPower))

/-! ## 正式条文树的各项职权对照 -/
@[legal_auxiliary "穷尽表示动作的有限输入集合，并非每项职权"]
def actionUniverse : List Action := [.examine,.approve,.change,.revoke,.decide]

@[legal_auxiliary "有限表示的完备性证明，不是法定结论"]
theorem actionUniverse_complete (a : Action) : a ∈ actionUniverse := by cases a <;> decide

/-! ## 第62条第16项：其他职权的依据 -/

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。
basis 是针对具体 matter 的外部依据评估；即使机关为人大，缺少依据仍不会从第16项自动产生具体权力。 -/
@[legal_model] def residualPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  let authority := (StateInstitution.powers.modelInEdition ⟨.amended2018, by decide⟩).expected
  (FactStatus.ofBool (actor == authority.actor && authority.mode == .power &&
    (residualBasesFor authority).contains .highestStatePowerOrganMatter)).and (other.assess .negated matter)

@[deprecated residualPower (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus := residualPower actor matter basis


@[legal_model] def residualPowerModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.16" "（十六）应当由最高国家权力机关行使的其他职权。"), methods := [.literal]
      conclusion := "全国人大行使应当由最高国家权力机关行使的其他职权。"
      scopeNote := "其他事项是否应属最高国家权力机关须有依据，缺证待定。" }
    (((fun actor matter basis => residualPower (Matter := _root_.Unit) actor matter basis)))

end CnLaw.Semantics.Constitution.ListedPowers
