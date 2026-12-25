import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Entity.Organization
import CnLaw.Kernel.Interpretation.Model

/-!
# 组织身份与原文名称

机关的稳定身份、原文表述及具体授权是不同对象。内核不登记任何机关名称；
专题在有版别的解释绑定旁声明名称映射。名称匹配不产生职权。
-/

namespace CnLaw.Organization

/-- 一项身份的法定名称及经解释确认的别称。允许多个名称指向同一身份，
不把别称当作独立机关。每个名称须在这次绑定的同版原文中有依据。 -/
structure IdentityNames {α : Type} (model : CnLaw.LegalModel α) where
  names : List String
  nonempty : !names.isEmpty = true
  distinct : names.Nodup
  termsPresent : names.all (fun name => !(name == "")) = true
  /-- 主法源明示该机关为规范主体，而不只是被列举或设立的对象。
  这一语义标记可驱动主体名称对照，不自动声明整个规范已一致。 -/
  sourceSubject : Bool := false
  /-- 原文以并列省略方式共用名称的一部分时，显式登记完整名称及原文片段。
  片段证据只验证书写依据，不由内核猜测语法、身份或权限。 -/
  composedNames : List (String × List String) := []

/-- 原文可核验性与名称解码分开，核验层对真实固定原文另行确认。 -/
def IdentityNames.sourceTermsPresent {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) : Bool :=
  let quotations := model.quotation :: (model.supporting.filter fun source =>
    source.provision.law == model.provision.law &&
    source.provision.edition == model.provision.edition).map (·.quotation)
  mapping.names.all fun name =>
    !(name == "") && quotations.any fun quote =>
      quote.contains name || mapping.composedNames.any fun (full, parts) =>
        full == name && parts.length > 1 && String.join parts == name &&
          parts.all (fun part => !(part == "") && quote.contains part)

/-- 文本覆盖审阅既保留明示名称，也保留经登记的并列省略组成片段。
这些词项可能来自同版辅助法源；核验端不得把它们默认为主引文中的覆盖。 -/
def IdentityNames.textTerms {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) : List String :=
  (mapping.names ++ mapping.composedNames.flatMap Prod.snd).eraseDups

/-- 仅做显式名称解码；没有映射的名称保持未知，不猜测同名机构的权限。 -/
def IdentityNames.decode {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) (name : String) : Option α :=
  if mapping.names.contains name then some model.expected else none

/-- 具体专题以有限表示类型表达法律角色时，从其既有原文映射引用共同机关。
这一关联复用同一模型和原文，不新增平行名称表；未识别或非机关角色返回 none。 -/
structure OrganizationReferences {α : Type} {model : CnLaw.LegalModel (List α)}
    (mapping : CnLaw.LegalModel.EnumerationMapping model) where
  referent : α → Option CnLaw.Organization.OrgRef

/-- 同一具名机构名称在不同历史或地域法源下确实指不同机关时，
必须独立绑定该区别的法律依据与解释，不由字符串匹配自动合并。 -/
structure IdentityDistinction (model : CnLaw.LegalModel (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId)) where
  different : model.expected.1 ≠ model.expected.2

end CnLaw.Organization

namespace CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Objects (ObjectId)

/-- Stable category key, with source-bound meanings that can vary over time. -/
abbrev OrganizationCategory := TemporalConcept OrgType

/-- Positive or negative classification of the same organization at a time. -/
abbrev OrganizationCategoryRecord (Instant : Type) :=
  TemporalFactRelation Instant ObjectId OrgType Bool CnLaw.LawSource.SourceText

/-- A criterion is not a category label. Its source must explicitly use the selected meaning. -/
structure OrganizationCategoryCriterion (Instant : Type) (category : OrgType) (meaning : ConceptReading) where
  model : LegalModel (Instant → ObjectId → Prop)
  basis : model.reading.source = meaning.source ∨
    ∃ support ∈ model.reading.supporting, support.source = meaning.source

/-- The facts and criterion are evaluated at the actual instant; the legal calendar
    is used only to check the sources. This does not adjudicate which reading to adopt. -/
def satisfiesCategoryAt (organization : ObjectId)
    (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (validity : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (instant : Instant) : Prop :=
  let day := clock.legalDay instant
  choice.reading ∈ category.meaningAt validity day ∧
    sourceInForce validity day choice.classification.model.reading.source = true ∧
    choice.classification.model.expected instant organization

/-- Directly recorded and interpretive classifications both require an active source.
     A missing record or unresolved contradictory values does not mean non-membership. -/
def categoryStatusAt (organization : ObjectId)
    (records : List (OrganizationCategoryRecord Instant))
    (sourceValid : CnLaw.LawSource.SourceText → Instant → Bool)
    (category : OrgType) (instant : Instant) : FactStatus :=
  let found := Facts.verifiedAt records sourceValid organization category instant
  match found.any (·.value), found.any (fun entry => !entry.value) with
  | true, false => .established
  | false, true => .negated
  | _, _ => .undetermined

/-- AI: Read a positive organization category attributed in a source-bound model.
Missing or out-of-force evidence remains undetermined. -/
def recordedCategoryAt (organization : ObjectId)
    (category : OrganizationCategory) (period : PropertyPeriod Instant)
    (sourceValid : CnLaw.LawSource.SourceText → Instant → Bool) (instant : Instant) : FactStatus :=
  categoryStatusAt organization
    (category.readings.map fun reading => ⟨organization, category.id, true, period, .recorded reading.source⟩)
    sourceValid category.id instant

/-- AI: Read the attributed category using the caller's instant and the article's
registered source windows. Missing or conflicting evidence is never a negative judgment. -/
def establishesClauseCategoryAt
    (assertion : Assertion) (subject : Assertion → ObjectId)
    (field : ClauseField Assertion OrgType) (category : OrganizationCategory)
    (validity : Assertion → CnLaw.TemporalValidity.ProvisionWindow)
    (readings : List ConceptReading)
    (sourceWindow : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (organization : ObjectId)
    (instant : Instant) : Prop :=
  let period := fun a =>
    (⟨fun t => (validity a).statusAtInstant clock t = .inForce⟩ : PropertyPeriod Instant)
  let current := sourceEvidenceAt sourceWindow clock
  let stated := subject assertion
  organization = stated ∧
    (Facts.recordedClausePropertyAt organization field instant
      (fun t => if recordedCategoryAt stated category (period assertion) current t = .established
        then some assertion else none)
      (fun a => subject a) period readings current).isSome = true

example (org : ObjectId) (category : OrgType) (source : CnLaw.LawSource.SourceText) :
    let clock := fun (_ : CnLaw.LawSource.SourceText) (_ : Nat × Nat) => true
    let morning : OrganizationCategoryRecord (Nat × Nat) :=
      ⟨org, category, true, ⟨fun t => t.2 == 9⟩, .recorded source⟩
    let noon : OrganizationCategoryRecord (Nat × Nat) :=
      ⟨org, category, false, ⟨fun t => t.2 == 12⟩, .recorded source⟩
    categoryStatusAt org [morning, noon] clock category (1, 9) = .established ∧
    categoryStatusAt org [morning, noon] clock category (1, 12) = .negated ∧
    categoryStatusAt org [morning, noon] clock category (1, 13) = .undetermined ∧
    categoryStatusAt org [morning] (fun _ _ => false) category (1, 9) = .undetermined ∧
    categoryStatusAt org [morning, {morning with value := false}] clock category (1, 9) = .undetermined :=
  by
    simp [categoryStatusAt, Facts.verifiedAt,
      TemporalFactRelation.entriesAt, PropertyBasis.isApplicable]

example (org : ObjectId) (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (instant : Instant) :
    ¬ satisfiesCategoryAt org category choice clock (fun _ => none) instant := by
  simp [satisfiesCategoryAt, sourceInForce]

example (org : ObjectId) (category : OrganizationCategory)
    (choice : SelectedReading (OrganizationCategoryCriterion Instant category.id))
    (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (validity : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (instant : Instant)
    (inactive : sourceInForce validity (clock.legalDay instant) choice.classification.model.reading.source = false) :
    ¬ satisfiesCategoryAt org category choice clock validity instant := by
  simp [satisfiesCategoryAt, inactive]

end CnLaw.Organization
