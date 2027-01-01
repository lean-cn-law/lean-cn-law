import CnLaw.Kernel.Syntax.Artifact.Wire
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Lean.Elab.Deriving.FromToJson

namespace CnLaw.Syntax.Static.Artifact
open Lean
open CnLaw CnLaw.Syntax.Static

/-- Lean's default JSON Name instance is textual. Preserve exact numeric
and string components instead of relying on spelling. -/
private inductive NamePart where
  | str (value : String)
  | num (value : Nat)
  deriving ToJson, FromJson

private def nameParts : Name → List NamePart
  | .anonymous => []
  | .str p s => nameParts p ++ [.str s]
  | .num p n => nameParts p ++ [.num n]

private def appendNamePart (parent : Name) (part : NamePart) : Name :=
  match part with
  | .str s => .str parent s
  | .num n => .num parent n

private def fromParts (parts : List NamePart) : Name :=
  parts.foldl appendNamePart .anonymous

private theorem name_roundtrip (n : Name) : fromParts (nameParts n) = n := by
  induction n with
  | anonymous => rfl
  | str p s ih =>
    change List.foldl appendNamePart .anonymous (nameParts p) = p at ih
    simp [nameParts, fromParts, List.foldl_append, appendNamePart, ih]
  | num p n ih =>
    change List.foldl appendNamePart .anonymous (nameParts p) = p at ih
    simp [nameParts, fromParts, List.foldl_append, appendNamePart, ih]

local instance (priority := 2000) : ToJson Name where
  toJson n := toJson (nameParts n)

local instance (priority := 2000) : FromJson Name where
  fromJson? j := fromParts <$> fromJson? (α := List NamePart) j

/-- Explicit tag by array arity avoids default null/some-null collision.
The instances in this file use these codecs, not global overrides. -/
local instance (priority := 2000) [ToJson α] : ToJson (Option α) where
  toJson
    | none => .arr #[]
    | some v => .arr #[toJson v]

local instance (priority := 2000) [FromJson α] : FromJson (Option α) where
  fromJson? j := do
    match (← j.getArr?).toList with
    | [] => return none
    | [v] => some <$> fromJson? v
    | _ => throw "invalid option"

local instance : ToJson Objects.ObjectId where
  toJson id := toJson id.key

local instance : FromJson Objects.ObjectId where
  fromJson? j := Objects.ObjectId.ofString <$> j.getStr?

/-- Reconstruct proof fields through the existing legal source validators.
No decoder may manufacture a positive suffix or dotted label proof. -/
local instance : ToJson ArticleExtension where
  toJson
    | .plain => .arr #[.str "plain"]
    | .inserted n _ => .arr #[.str "inserted",toJson n]
    | .dotted d _ => .arr #[.str "dotted",toJson d]

local instance : FromJson ArticleExtension where
  fromJson? j := do
    match (← j.getArr?).toList with
    | [.str "plain"] => return .plain
    | [.str "inserted",n] =>
      let n ← n.getNat?
      if valid : 0 < n then return .inserted n valid else throw "invalid inserted suffix"
    | [.str "dotted",d] =>
      let d ← d.getStr?
      if valid : validDottedArticleLabel d = true then return .dotted d valid
      else throw "invalid dotted suffix"
    | _ => throw "invalid article suffix"

/-- The constructor tags are the existing typed numeric comparison,
including its two restricting Boolean indices. -/
local instance : ToJson (NumericComparison upper equality) where
  toJson op := .str (match op with
    | .ge => "ge" | .gt => "gt" | .lt => "lt" | .le => "le" | .eq => "eq")

private def numericFromTag :
    (upper equality : Bool) → String → Except String (NumericComparison upper equality)
  | _, _, "ge" => .ok .ge
  | _, _, "gt" => .ok .gt
  | true, _, "lt" => .ok .lt
  | true, _, "le" => .ok .le
  | true, true, "eq" => .ok .eq
  | _, _, _ => .error "comparison not available in this domain"

local instance : FromJson (NumericComparison upper equality) where
  fromJson? j := do
    numericFromTag upper equality (← j.getStr?)

-- Generate serialization directly from the existing constructors/fields.
-- A new field with an unsupported type must fail compilation, not be omitted.
deriving instance ToJson, FromJson for UD.UPOS
deriving instance ToJson, FromJson for UD.DepRel
deriving instance ToJson, FromJson for PhraseStructure.Cat
deriving instance ToJson, FromJson for Clause.Linking
deriving instance ToJson, FromJson for Aspect.ViewpointType
deriving instance ToJson, FromJson for Aspect.Phasal
deriving instance ToJson, FromJson for CnLaw.Syntax.LexicalModifier
deriving instance ToJson, FromJson for Tense.Connective.Relation
deriving instance ToJson, FromJson for ModalForce
deriving instance ToJson, FromJson for ModalFlavor
deriving instance ToJson, FromJson for ArgumentStructure.ThetaRole
deriving instance ToJson, FromJson for CnLaw.Interpretation.EnumerationExtent
deriving instance ToJson, FromJson for CnLaw.Interpretation.AppositionReading
deriving instance ToJson, FromJson for CnLaw.LegalModel.ReviewScopeFacet
deriving instance ToJson, FromJson for CnLaw.LegalModel.ScopeQuantifier
deriving instance ToJson, FromJson for CnLaw.Objects.ObjectRef
deriving instance ToJson, FromJson for CnLaw.NKind
deriving instance ToJson, FromJson for CnLaw.NormativeAscription
deriving instance ToJson, FromJson for CnLaw.NormativeBasis
deriving instance ToJson, FromJson for CnLaw.NormativeTrigger
deriving instance ToJson, FromJson for CnLaw.PredicativeNominalContent
deriving instance ToJson, FromJson for CnLaw.Quantitative.Unit
deriving instance ToJson, FromJson for CnLaw.Quantitative.Basis
deriving instance ToJson, FromJson for CnLaw.Quantitative.Bound
deriving instance ToJson, FromJson for CnLaw.Quantitative.IndefiniteCardinality
deriving instance ToJson, FromJson for CnLaw.Quantitative.QuantityCriterion
deriving instance ToJson, FromJson for CnLaw.VotingThreshold.RatioTokenRole
deriving instance ToJson, FromJson for CnLaw.VotingThreshold.RatioFraction
deriving instance ToJson, FromJson for CnLaw.VotingThreshold.RatioThreshold
deriving instance ToJson, FromJson for CnLaw.VotingThreshold.DenominatorBase
deriving instance ToJson, FromJson for CnLaw.Syntax.ReferentConstraint
deriving instance ToJson, FromJson for CnLaw.Syntax.SourceRelationSlot
deriving instance ToJson, FromJson for CnLaw.Syntax.RelationClaims.Orientation
deriving instance ToJson, FromJson for CnLaw.Syntax.RelationClaims.Direction
deriving instance ToJson, FromJson for CnLaw.Syntax.SourceOperation
deriving instance ToJson, FromJson for CnLaw.LawSource.LawIdentity
deriving instance ToJson, FromJson for CnLaw.Syntax.SourceAtomicMeaning
deriving instance ToJson, FromJson for CnLaw.Syntax.SourcePayloadBinding
deriving instance ToJson, FromJson for CnLaw.LawSource.ArticlePosition
deriving instance ToJson, FromJson for CnLaw.ArticleId
deriving instance ToJson, FromJson for CnLaw.Edition.Reference
deriving instance ToJson, FromJson for CnLaw.TemporalValidity.EndReason
deriving instance ToJson, FromJson for CnLaw.TemporalValidity.ValidityScope
deriving instance ToJson, FromJson for CnLaw.TemporalValidity.ProvisionWindow
deriving instance ToJson, FromJson for CnLaw.TemporalValidity.SubdayPrecision
deriving instance ToJson, FromJson for CnLaw.TemporalValidity.LegalBoundary
deriving instance ToJson, FromJson for CnLaw.Syntax.AdjunctDistribution
deriving instance ToJson, FromJson for CnLaw.Syntax.LocalSyntaxCandidate
deriving instance ToJson, FromJson for CnLaw.Syntax.ConfirmedApposition
/-- RecordedWindow's value is indexed by its legal-time basis. Decode
the basis first and reconstruct the exact dependent boundary data;
never convert a date into an invented midnight or discard precision. -/
local instance : ToJson CnLaw.TemporalValidity.RecordedWindow where
  toJson w := .arr #[toJson w.basis,toJson w.value]

local instance : FromJson CnLaw.TemporalValidity.RecordedWindow where
  fromJson? j := do
    let [basis,data] := (← j.getArr?).toList | throw "invalid recorded window"
    let basis ← basis.getStr?
    let value : CnLaw.TemporalValidity.ProvisionWindow
        (CnLaw.TemporalValidity.LegalBoundary basis) ← fromJson? data
    let result : CnLaw.TemporalValidity.RecordedWindow := ⟨basis,value⟩
    unless result.validInterval do throw "invalid recorded validity interval"
    return result

deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ReadingObjectSpec
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ClassificationReadingSpec
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ReadingAlternative
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ReadingContextSpec
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Readings
deriving instance ToJson, FromJson for CnLaw.Interpretation.Method
deriving instance ToJson, FromJson for CnLaw.Interpretation.AuthorityKind
deriving instance ToJson, FromJson for CnLaw.Interpretation.AuthorityBasis
deriving instance ToJson, FromJson for CnLaw.Interpretation.CandidateStatus
deriving instance ToJson, FromJson for CnLaw.Syntax.ConditionGrouping
deriving instance ToJson, FromJson for CnLaw.TimePeriod.StartRule
deriving instance ToJson, FromJson for CnLaw.TimePeriod.HolidayPolicy
deriving instance ToJson, FromJson for CnLaw.Syntax.NodeCompetition.PriorKnowledgeAnchor
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.DocumentaryPin
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.DeadlineReadingSpec
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.DeadlinePeriodPolicy
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.GroupingReadingSpec
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.SupportedReadingProgram
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ReadingDeclaration
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.AliasView
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Link
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ReferentReading
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ArgumentSource
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.DeadlineSource
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Attachment
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Projection
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Label
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Shape
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Use
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Interval
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Row
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.TimedRow
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.ConstructorOrigin
deriving instance ToJson, FromJson for CnLaw.Syntax.Static.Sentence
deriving instance ToJson, FromJson for ArticleData
deriving instance ToJson, FromJson for Packet

/-- Standard safe syntax for wire data, not a legal text syntax/parser. -/
def encode (packet : Packet) : String := (toJson packet).compress

/-- Bound structural nesting before the standard JSON parser runs. This
is only a resource preflight, not a second JSON or legal-text parser.
Quoted/escaped delimiters do not change nesting depth. -/
def withinDepth (maxDepth : Nat) (bytes : ByteArray) : Bool := Id.run do
  let mut stack : List UInt8 := []
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  for byte in bytes do
    if quoted then
      if escaped then escaped := false
      else if byte == 92 then escaped := true
      else if byte == 34 then quoted := false
    else if byte == 34 then
      quoted := true
    else if byte == 123 || byte == 91 then
      depth := depth+1
      if depth > maxDepth then return false
      stack := byte :: stack
    else if byte == 125 || byte == 93 then
      let opener :: rest := stack | return false
      if (byte == 125 && opener != 123) || (byte == 93 && opener != 91) then
        return false
      stack := rest
      depth := depth-1
  return !quoted && !escaped && stack.isEmpty

/-- Read only a regular, bounded file. Stat before allocating, then enforce
the same limit on the opened stream (the file may have grown meanwhile).
Reject invalid UTF-8 and size changes. The caller must still authorize the
actual file; arbitrary host paths/devices are not a legal artifact service. -/
def readBounded (maxBytes : Nat) (path : System.FilePath) : IO String := do
  let metadata ← path.symlinkMetadata
  unless metadata.type == .file do throw (IO.userError "expected regular artifact file")
  if metadata.byteSize.toNat > maxBytes then throw (IO.userError "artifact exceeds byte limit")
  IO.FS.withFile path .read fun handle => do
    let mut bytes := ByteArray.empty
    for _ in [:maxBytes+1] do
      let request := min 65536 (maxBytes+1-bytes.size)
      let part ← handle.read request.toUSize
      if part.isEmpty then
        unless bytes.size == metadata.byteSize.toNat do throw (IO.userError "artifact size changed")
        let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
        return text
      bytes := bytes ++ part
      if bytes.size > maxBytes then throw (IO.userError "artifact exceeds byte limit")
    throw (IO.userError "artifact stream did not terminate")

/-- Re-encoding must match exactly: reject duplicate keys collapsed by the
standard parser, extra/unknown fields, noncanonical encodings and trailing
bytes. Decoding alone does not establish any law's authenticity. -/
def decode (maxBytes : Nat) (input : String) : Except String Packet := do
  let bytes := input.toUTF8
  if bytes.size > maxBytes then throw "artifact exceeds byte limit"
  unless withinDepth 128 bytes do throw "invalid/excessive JSON nesting"
  let json ← Json.parse input
  let schema ← json.getObjValAs? Nat "schema"
  if schema != schemaVersion then throw "unsupported schema"
  let packet : Packet ← fromJson? json
  if encode packet != input then throw "noncanonical or unsupported artifact fields"
  return packet

/-- Exact typed comparison, not textual hashes or count-only tests. -/
def agrees (actual expected : Packet) : Bool := decide (actual = expected)

/-- Kernel-checked specification of an accepted verification, retaining the
exact input text and typed equality, not just count or digest. Concrete
artifact verification is executed independently against the authored packet;
a caller-selected hypothetical canonical packet conveys no legal authority. -/
structure VerifiedPacket (maxBytes : Nat) (canonical : Packet) (wire : String) where
  private mk ::
  decoded : Packet
  decodedExact : decode maxBytes wire = .ok decoded
  exact : decoded = canonical

def verify (maxBytes : Nat) (canonical : Packet) (wire : String) :
    Except String (VerifiedPacket maxBytes canonical wire) :=
  match result : decode maxBytes wire with
  | .error error => .error error
  | .ok decoded =>
    if h : decoded = canonical then .ok ⟨decoded,result,h⟩
    else .error "exact typed source mismatch"

theorem verified_eq {maxBytes : Nat} {canonical : Packet} {wire : String}
    (checked : VerifiedPacket maxBytes canonical wire) : checked.decoded = canonical :=
  checked.exact


-- Pure negative/roundtrip controls for the special codecs.
#guard toJson (Name.num .anonymous 1) != toJson (Name.str .anonymous "1")
#guard (fromJson? (α := Name) (toJson (Name.num (.str .anonymous "x") 5))).toOption ==
  some (Name.num (.str .anonymous "x") 5)
#guard (fromJson? (α := Option (Option Nat)) (toJson (some none : Option (Option Nat)))).toOption ==
  some (some none)
#guard (fromJson? (α := ArticleExtension) (.arr #[.str "inserted",toJson (0 : Nat)])).isOk == false
#guard (fromJson? (α := NumericComparison false false) (.str "eq")).isOk == false


end CnLaw.Syntax.Static.Artifact
