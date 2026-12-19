import CnLaw.Kernel.LegalModel

/-!
# 法律对象、人员与性质

只提供通用类型；具体身份、成员资格、对象分类和法律性质须由调用模块解释并绑定法源。
-/

namespace CnLaw.OfficeHolding

/-- 人员的稳定身份标识。不是组织标识，也不预设自然人身份材料。保留既有公开名称。 -/
structure PersonId where
  key : String
  deriving DecidableEq, Repr

end CnLaw.OfficeHolding

namespace CnLaw.Objects

universe u v w

/-- 与既有任职接口共用同一个人员身份类型。 -/
abbrev PersonId := CnLaw.OfficeHolding.PersonId

/-- AI: A neutral object identity carries no classification premise. -/
structure ObjectId where
  key : String
  deriving DecidableEq, Repr

/-- 指定某个对象的分类和性质。分类不同于身份，性质的含义由调用方决定。 -/
structure ObjectProfile (Identity : Type u) (Classification : Type v) (Property : Type w) where
  subject : Identity
  classification : Classification
  properties : List Property

/-- 将一个有类型的性质指向它所修饰的对象，不自动推出事实或法律效果。 -/
structure PropertyAttribution (Identity : Type u) (Property : Type v) where
  subject : Identity
  property : Property
  deriving DecidableEq

/-- 同一对象的两项并列性质，保留原文顺序，不强加逻辑运算或优先顺位。 -/
structure PropertyCoordination (Identity : Type u) (Property : Type v)
    (Next : Type v := Property) where
  subject : Identity
  previous : Property
  next : Next
  deriving DecidableEq

/-- AI: Source-ordered additional fields may have different types. -/
def PropertyTail : List Type → Type
  | [] => Unit
  | first :: rest => first × PropertyTail rest

/-- AI: An ordered group of at least two properties of one subject.
This records coordination only; it does not choose AND, OR or another legal effect. -/
structure PropertyCoordinationGroup (Identity First Second : Type)
    (Rest : List Type := []) where
  subject : Identity
  first : First
  second : Second
  rest : PropertyTail Rest

/-- AI: An observed relation names the roles of participants without typing
those participants as persons, institutions, or legal categories. Those
classifications must be established separately. Properties concern the relation,
not any individual participant. -/
structure ObjectRelation (Role : Type u) (Identity : Type v)
    (Property : Type w) where
  participants : Role → Identity
  property : Property

/-- AI: Evaluate a temporal relation property at the supplied instant. -/
def ObjectRelation.validAt {Role : Type u} {Identity : Type v} {Instant : Type w}
    (relation : ObjectRelation Role Identity (Instant → Prop))
    (instant : Instant) : Prop :=
  relation.property instant

/-- AI: A relation can itself be an identified temporal object. The roles
link neutral identities; source-bound classifications and changing relation
properties are separate from the identity of each endpoint. -/
structure TemporalObjectRelation (Instant Role Identity RelationId Key Value Source : Type) where
  participants : Role → Identity
  history : CnLaw.LegalModel.TemporalObject Instant RelationId Key Value Source

/-- AI：一个可引用的行为事实。参与者按角色连接中立对象；缺少某个角色
不证明没有该参与者。动作保留自己的标识，由查询选用的解释按实际时点判读。
发生时间是集合式的谓词；既可只是一个时点，也可连续或间断，不必补齐首尾间的空白。 -/
structure Occurrence (Instant Role Identity EventId ActionId : Type) where
  id : EventId
  participants : Role → Option Identity
  action : ActionId
  occursAt : Instant → Prop

/-- AI：同一个事实可在不同的时点由不同的动作解释来判断，不改写行为记录。 -/
def Occurrence.matchesAt (event : Occurrence Instant Role Identity EventId ActionId)
    (interpret : Instant → ActionId → Action → Prop) (action : Action) (instant : Instant) : Prop :=
  event.occursAt instant ∧ interpret instant event.action action

/-- AI：真正的持续行为须覆盖区间内每个时点，不能只凭首尾两个记录。
半开区间是本函数的含义；其他时间边界可由条文选择自己的区间条件。 -/
def Occurrence.continuesOn [LE Instant] [LT Instant] (event : Occurrence Instant Role Identity EventId ActionId)
    (start stop : Instant) : Prop :=
  start < stop ∧ ∀ t, start ≤ t → t < stop → event.occursAt t

/-- AI：严格先后比较两个已知行为的全部发生时点；重叠不算严格先后。
如果只知道零星时点，还须核实发生范围，不能把未知部分假定为空。 -/
def Occurrence.strictlyBefore [LT Instant] (earlier later : Occurrence Instant Role Identity EventId ActionId) :
    Prop :=
  ∀ t₁ t₂, earlier.occursAt t₁ → later.occursAt t₂ → t₁ < t₂

/-- AI：同一序列可为禁令、嘉奖条件等所引用；它本身不规定任何后果。
逐步要求有发生事实，因此空序列或没有发生证据的步骤不能靠空真通过。 -/
def Occurrence.inSequence [LT Instant] (steps : List (Occurrence Instant Role Identity EventId ActionId)) :
    Prop :=
  steps ≠ [] ∧ (∀ event ∈ steps, ∃ t, event.occursAt t) ∧ steps.Pairwise Occurrence.strictlyBefore

end CnLaw.Objects
