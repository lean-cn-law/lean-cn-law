import Lean.Data.Name

/-! Stable object identifiers shared by the legal kernels. -/
namespace CnLaw.Objects

private def parseObjectPath (text : String) : Option Lean.Name :=
  let segments := text.splitOn "."
  if segments.all (fun segment => !segment.isEmpty) then
    some (segments.foldl Lean.Name.str .anonymous)
  else none

private structure ObjectKey where
  text : String
  parsed : Option Lean.Name
  consistent : parsed = parseObjectPath text
  deriving Repr

private instance : Coe String ObjectKey where
  coe text := ⟨text, parseObjectPath text, rfl⟩

/-- AI: A neutral object identity carries no classification premise. Create
one with a dotted string literal, for example `⟨"property.degree"⟩`. -/
structure ObjectId where
  identity : ObjectKey
  deriving Repr

namespace ObjectId

/-- Construct an identity from its published spelling. -/
def ofString (key : String) : ObjectId := ⟨key⟩

instance : Inhabited ObjectId := ⟨ofString ""⟩

/-- The verbatim key used by existing equality proofs and public exports. -/
def key (id : ObjectId) : String := id.identity.text

@[simp] private theorem key_ofString (text : String) : (ofString text).key = text := rfl

instance : Hashable ObjectId where
  hash id := hash id.key

private theorem keyInjective : Function.Injective key := by
  rintro ⟨⟨text, parsed, consistent⟩⟩ ⟨⟨otherText, otherPath, otherConsistent⟩⟩ equal
  change text = otherText at equal
  subst otherText
  have samePath : parsed = otherPath := consistent.trans otherConsistent.symm
  cases samePath
  rfl

instance : DecidableEq ObjectId := fun left right =>
  decidable_of_iff (left.key = right.key) ⟨fun equal => keyInjective equal, congrArg key⟩

/-- The already-parsed identifier, if it has a nonempty name at every segment. -/
def path? (id : ObjectId) : Option Lean.Name := id.identity.parsed

def under (id ancestor : ObjectId) : Bool :=
  match id.path?, ancestor.path? with
  | some path, some head => head.isPrefixOf path
  | _, _ => false

end ObjectId

/-- A specific object, a category in a specified system, or an unidentified referent. -/
inductive ObjectRef where
  | object (identity : ObjectId)
  | category (system category : ObjectId)
  | unidentified
  deriving DecidableEq, Repr, Inhabited

/-- A category key is a neutral relation endpoint in its expressly named
system, not the identity of a concrete member of that category. -/
def ObjectRef.categoryKeyFor? (reference : ObjectRef) (system : ObjectId) : Option ObjectId :=
  match reference with
  | .category actual key => if actual = system then some key else none
  | _ => none

theorem ObjectRef.categoryKeyFor_exact (reference : ObjectRef) (system key : ObjectId) :
    reference.categoryKeyFor? system = some key ↔ reference = .category system key := by
  cases reference with
  | object id => simp [ObjectRef.categoryKeyFor?]
  | unidentified => simp [ObjectRef.categoryKeyFor?]
  | category actual candidate =>
    by_cases h : actual = system
    · subst actual; simp [ObjectRef.categoryKeyFor?]
    · simp [ObjectRef.categoryKeyFor?, h]

namespace RelationClaims

/-- The classification system used for general identity requirements. -/
def identitySystem : ObjectId := ⟨"classification.identity"⟩

/- Reusable category identifiers. Membership and hierarchy still require
dated evidence from the selected system. -/
namespace Category

def person : ObjectId := ⟨"category.person"⟩
def organization : ObjectId := ⟨"category.organization"⟩
def socialClass : ObjectId := ⟨"category.social-class"⟩

/-- Canonical references retain the classification system. Reusing a
category does not assert the identity or membership of a concrete object. -/
def personRef : ObjectRef := .category identitySystem person
def organizationRef : ObjectRef := .category identitySystem organization
def socialClassRef : ObjectRef := .category identitySystem socialClass

end Category

end RelationClaims

end CnLaw.Objects
