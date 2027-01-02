import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Predication

/-! Quantities retain both lexical operands. A source-defined measurement
and an observed count have different evidence requirements. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects CnLaw.Quantitative

variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure Measure (s : Selected db key) where
  private mk ::
  number : Cursor s
  unit : Cursor s
  amount : Nat
  scale : CnLaw.Quantitative.Unit

omit [DecidableEq E] in
def Cursor.measure (phrase : Cursor s) : Except Failure (Measure s) := do
  let (n,u,_) ← match phrase.numberUnitPair with
    | .error .invalidTree => throw .wrongSource
    | other => other
  let some (.quantityMagnitude amount) := (← n.bound).meaning | throw .missingEvidence
  let some (.quantityUnit scale) := (← u.bound).meaning | throw .missingEvidence
  return ⟨n,u,amount,scale⟩

omit [DecidableEq E] in
/-- Reuse the actual selected number/unit payload and original paired
constituent reader. No measured value is inferred from the nominal head. -/
theorem Cursor.measure_fromComponents (phrase number unit : Cursor s) (amount : Nat)
    (scale : CnLaw.Quantitative.Unit)
    (pair : phrase.numberUnitPair = .ok (number,unit,none))
    (numberBinding unitBinding : SourcePayloadBinding)
    (numberBound : number.bound = .ok numberBinding)
    (unitBound : unit.bound = .ok unitBinding)
    (numberMeaning : numberBinding.meaning = some (.quantityMagnitude amount))
    (unitMeaning : unitBinding.meaning = some (.quantityUnit scale)) :
    ∃ measured, phrase.measure = .ok measured ∧
      measured.number = number ∧ measured.unit = unit ∧
      measured.amount = amount ∧ measured.scale = scale := by
  refine ⟨⟨number,unit,amount,scale⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [Cursor.measure,pair,numberBound,unitBound,numberMeaning,unitMeaning,
    bind,Except.bind] <;> rfl

/-- A calendar position retains the genuine ordinal and calendar unit,
not a number of elapsed units, an absolute day, a particular era, or the
effective legal edition. A temporal suffix stays a lexical relation. -/
structure CalendarOrdinal (s : Selected db key) where
  private mk ::
  number : Cursor s
  unit : Cursor s
  index : Nat
  scale : CnLaw.Quantitative.Unit
  suffix : Option (Cursor s × Tense.Connective.Relation)

omit [DecidableEq E] in
def Cursor.calendarOrdinal (phrase : Cursor s) : Except Failure (CalendarOrdinal s) := do
  let (number,unit,suffix) ← phrase.numberUnitPair true
  let some (.ordinalIndex index) := (← number.bound).meaning | throw .missingEvidence
  let some (.quantityUnit scale) := (← unit.bound).meaning | throw .missingEvidence
  unless index > 0 && scale.isCalendar && phrase.node.row.grammar.category == .lex .NOUN &&
      unit.node.row.grammar.category == .lex .NOUN do throw .wrongSource
  return ⟨number,unit,index,scale,suffix⟩

omit [DecidableEq E] in
private def comparisonMarker (phrase : Cursor s) : Except Failure (Cursor s × Comparison) := do
  let some parts := phrase.children | throw .invalidTree
  let [op] := parts.filter (fun part =>
    let g := part.node.row.grammar
    part.node.children.isEmpty && g.dependency.isNone &&
      [PhraseStructure.Cat.lex .VERB, .lex .ADJ].contains g.category)
    | throw .missingField
  let some (.numericComparison value) := (← op.bound).meaning | throw .missingEvidence
  return (op,value)

omit [DecidableEq E] in
private def comparison (phrase : Cursor s) : Except Failure Comparison := do
  return (← comparisonMarker phrase).2

/-- A lexical comparison and its actual typed number-unit constituent.
Neither a surface word nor the nominal object's identity supplies a bound. -/
structure MeasuredBound (s : Selected db key) where
  private mk ::
  phrase : Cursor s
  operator : Cursor s
  operation : Comparison
  limit : Measure s

omit [DecidableEq E] in
def Cursor.measuredBound (phrase : Cursor s) : Except Failure (MeasuredBound s) := do
  let (operator,operation) ← comparisonMarker phrase
  let some children := phrase.children | throw .invalidTree
  let [measure] := children.filter (·.id != operator.id) | throw .conflict
  unless measure.node.row.grammar.category == .lex .NUM &&
      measure.node.row.grammar.dependency.isNone do throw .wrongSource
  return ⟨phrase,operator,operation,← measure.measure⟩

omit [DecidableEq E] in
/-- The actual comparison marker and its unique measured dependent
remain separate source occurrences, as in the existing measured reader. -/
theorem Cursor.measuredBound_fromComponents (phrase operator measure : Cursor s)
    (parts : List (Cursor s)) (operation : Comparison)
    (binding : SourcePayloadBinding) (limit : Measure s)
    (children : phrase.children = some parts)
    (marker : parts.filter (fun part =>
      let g := part.node.row.grammar
      part.node.children.isEmpty && g.dependency.isNone &&
        [PhraseStructure.Cat.lex .VERB,.lex .ADJ].contains g.category) = [operator])
    (operatorBound : operator.bound = .ok binding)
    (operatorMeaning : binding.meaning = some (.numericComparison operation))
    (measuredChild : parts.filter (·.id != operator.id) = [measure])
    (measureCategory : measure.node.row.grammar.category = .lex .NUM)
    (measureDependency : measure.node.row.grammar.dependency = none)
    (actualMeasure : measure.measure = .ok limit) :
    ∃ bound, phrase.measuredBound = .ok bound ∧
      bound.phrase = phrase ∧ bound.operator = operator ∧
      bound.operation = operation ∧ bound.limit = limit := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  have comparisonExact : comparisonMarker phrase = .ok (operator,operation) := by
    simp only [comparisonMarker,children]
    rw [marker]
    simp [operatorBound,operatorMeaning,pureOk,bind,Except.bind] <;> rfl
  refine ⟨⟨phrase,operator,operation,limit⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [Cursor.measuredBound,comparisonExact,children,measuredChild,measureCategory,
    measureDependency,actualMeasure,pureOk,bind,Except.bind] <;> rfl

omit [DecidableEq E] in
/-- Compose the original paired measurement and comparison reader from
actual direct source children, retaining either printed comparison order.
The scale, amount and operator are arbitrary typed source payloads. -/
theorem Cursor.measuredBound_fromDirectParts
    (phrase operator measure number unit : Cursor s) (parts : List (Cursor s))
    (amount : Nat) (scale : CnLaw.Quantitative.Unit) (operation : Comparison)
    (children : phrase.children = some parts)
    (order : parts = [measure,operator] ∨ parts = [operator,measure])
    (measureParts : measure.children = some [number,unit])
    (numberCategory : number.node.row.grammar.category = .lex .NUM)
    (numberDependency : number.node.row.grammar.dependency = some .nummod)
    (unitDependency : unit.node.row.grammar.dependency = none)
    (numberTerminal : number.node.children = [])
    (unitTerminal : unit.node.children = [])
    (measureCategory : measure.node.row.grammar.category = .lex .NUM)
    (measureDependency : measure.node.row.grammar.dependency = none)
    (operatorTerminal : operator.node.children = [])
    (operatorDependency : operator.node.row.grammar.dependency = none)
    (operatorCategory : operator.node.row.grammar.category = .lex .VERB ∨
      operator.node.row.grammar.category = .lex .ADJ)
    (distinct : measure.id ≠ operator.id)
    (numberBinding unitBinding operatorBinding : SourcePayloadBinding)
    (numberBound : number.bound = .ok numberBinding)
    (unitBound : unit.bound = .ok unitBinding)
    (operatorBound : operator.bound = .ok operatorBinding)
    (numberMeaning : numberBinding.meaning = some (.quantityMagnitude amount))
    (unitMeaning : unitBinding.meaning = some (.quantityUnit scale))
    (operatorMeaning : operatorBinding.meaning = some (.numericComparison operation)) :
    phrase.measuredBound = .ok ⟨phrase,operator,operation,⟨number,unit,amount,scale⟩⟩ := by
  have pair := measure.numberUnitPair_fromChildren number unit measureParts
    numberCategory numberDependency unitDependency numberTerminal unitTerminal
  obtain ⟨limit,measured,n,u,a,q⟩ := measure.measure_fromComponents number unit amount scale
    pair numberBinding unitBinding numberBound unitBound numberMeaning unitMeaning
  have limitExact : limit = ⟨number,unit,amount,scale⟩ := by
    cases limit
    simp_all
  have markerSelected : parts.filter (fun part =>
      let g := part.node.row.grammar
      part.node.children.isEmpty && g.dependency.isNone &&
        [PhraseStructure.Cat.lex .VERB,.lex .ADJ].contains g.category) = [operator] := by
    rcases order with order | order <;> rcases operatorCategory with category | category <;>
      simp [order,measureCategory,operatorTerminal,operatorDependency,category]
  have measuredSelected : parts.filter (·.id != operator.id) = [measure] := by
    rcases order with order | order <;> simp [order,distinct]
  obtain ⟨bound,built,p,o,k,l⟩ :=
    phrase.measuredBound_fromComponents operator measure parts operation operatorBinding limit
      children markerSelected operatorBound operatorMeaning measuredSelected
      measureCategory measureDependency measured
  have boundExact : bound = ⟨phrase,operator,operation,⟨number,unit,amount,scale⟩⟩ := by
    cases bound
    simp_all
  rw [boundExact] at built
  exact built

/-- An actual lower and upper quantity bound on one source nominal.
Open-ended, competing, or differently measured constraints are not a band. -/
structure BoundedQuantity (s : Selected db key) where
  private mk ::
  nominal : Cursor s
  target : SourceObjectOccurrence
  lower : MeasuredBound s
  upper : MeasuredBound s

def Cursor.boundedQuantity (nominal : Cursor s) : Except Failure (BoundedQuantity s) := do
  let (head,parts) ← nominal.nominalWithDependents (· == .nummod) true
  let [a,b] ← parts.mapM Cursor.measuredBound | throw .conflict
  let pair ← match a.operation,b.operation with
    | .ge,.le | .ge,.lt | .gt,.le | .gt,.lt => pure (a,b)
    | .le,.ge | .lt,.ge | .le,.gt | .lt,.gt => pure (b,a)
    | _,_ => throw .wrongSource
  let (lower,upper) := pair
  unless lower.limit.scale == upper.limit.scale &&
      lower.limit.amount ≤ upper.limit.amount &&
      (lower.limit.amount != upper.limit.amount ||
        (lower.operation == .ge && upper.operation == .le)) do throw .conflict
  return ⟨nominal,⟨head.id,← head.objectId⟩,lower,upper⟩

/-- The original bounded quantity reader accepts precisely the two
verified ordered source bounds (in either textual order), compatible
units and the original nonempty interval check, and the actual target. -/
theorem Cursor.boundedQuantity_fromComponents (nominal head : Cursor s)
    (parts : List (Cursor s)) (lower upper : MeasuredBound s) (identity : ObjectId)
    (spine : nominal.nominalWithDependents (· == .nummod) true = .ok (head,parts))
    (measurements : parts.mapM Cursor.measuredBound = .ok [lower,upper] ∨
      parts.mapM Cursor.measuredBound = .ok [upper,lower])
    (lowerOperation : lower.operation = .ge ∨ lower.operation = .gt)
    (upperOperation : upper.operation = .le ∨ upper.operation = .lt)
    (sameScale : lower.limit.scale = upper.limit.scale)
    (ordered : lower.limit.amount ≤ upper.limit.amount)
    (nonempty : lower.limit.amount ≠ upper.limit.amount ∨
      (lower.operation = .ge ∧ upper.operation = .le))
    (actualObject : head.objectId = .ok identity) :
    ∃ band, nominal.boundedQuantity = .ok band ∧
      band.nominal = nominal ∧ band.target = ⟨head.id,identity⟩ ∧
      band.lower = lower ∧ band.upper = upper := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  have scaleOk : (lower.limit.scale == upper.limit.scale) = true := by
    rw [sameScale]
    cases upper.limit.scale <;> rfl
  have intervalOk : (lower.limit.scale == upper.limit.scale &&
      lower.limit.amount ≤ upper.limit.amount &&
      (lower.limit.amount != upper.limit.amount ||
        (lower.operation == .ge && upper.operation == .le))) = true := by
    rcases nonempty with different | inclusive
    · simp [scaleOk,ordered,different]
    · simp [scaleOk,ordered,inclusive.1,inclusive.2]
  refine ⟨⟨nominal,⟨head.id,identity⟩,lower,upper⟩,?_,rfl,rfl,rfl,rfl⟩
  rcases measurements with measured | measured <;>
    rcases lowerOperation with lowerKind | lowerKind <;>
    rcases upperOperation with upperKind | upperKind <;>
    simp only [lowerKind,upperKind] at intervalOk <;>
    simp only [Cursor.boundedQuantity,spine,measured,lowerKind,upperKind,
      pureOk,bind,Except.bind,intervalOk,ite_true,actualObject] <;> rfl

/-- The original bound certificate has an exact constructed public band.
This projection permits proof tooling to compose one checked measurement
with another without normalizing either concrete source tree. -/
theorem Cursor.boundedQuantity_exactFromComponents (nominal head : Cursor s)
    (parts : List (Cursor s)) (lower upper : MeasuredBound s) (identity : ObjectId)
    (spine : nominal.nominalWithDependents (· == .nummod) true = .ok (head,parts))
    (measurements : parts.mapM Cursor.measuredBound = .ok [lower,upper] ∨
      parts.mapM Cursor.measuredBound = .ok [upper,lower])
    (lowerOperation : lower.operation = .ge ∨ lower.operation = .gt)
    (upperOperation : upper.operation = .le ∨ upper.operation = .lt)
    (sameScale : lower.limit.scale = upper.limit.scale)
    (ordered : lower.limit.amount ≤ upper.limit.amount)
    (nonempty : lower.limit.amount ≠ upper.limit.amount ∨
      (lower.operation = .ge ∧ upper.operation = .le))
    (actualObject : head.objectId = .ok identity) :
    nominal.boundedQuantity = .ok ⟨nominal,⟨head.id,identity⟩,lower,upper⟩ := by
  obtain ⟨band,built,n,t,l,u⟩ := nominal.boundedQuantity_fromComponents head parts lower upper identity
    spine measurements lowerOperation upperOperation sameScale ordered nonempty actualObject
  have exactBand : band = ⟨nominal,⟨head.id,identity⟩,lower,upper⟩ := by
    cases band
    simp_all
  rw [exactBand] at built
  exact built

/-- Keep the exact original band read while projecting only the public
source identity, operators, amounts and scales. The selected anchor may
have been hydrated by another proof roster of the same record. -/
theorem Cursor.boundedQuantity_projectedFromExact (nominal target head : Cursor s)
    (lower upper : MeasuredBound s) (identity : ObjectId) (sourceId targetId : Nat)
    (sourceExact : nominal.id = sourceId) (targetExact : target.id = targetId)
    (sameId : sourceId = targetId)
    (read : nominal.boundedQuantity = .ok ⟨nominal,⟨head.id,identity⟩,lower,upper⟩)
    (loOp hiOp : Comparison) (loAmount hiAmount : Nat) (loUnit hiUnit : CnLaw.Quantitative.Unit)
    (loOperation : lower.operation = loOp) (hiOperation : upper.operation = hiOp)
    (loMagnitude : lower.limit.amount = loAmount) (hiMagnitude : upper.limit.amount = hiAmount)
    (loScale : lower.limit.scale = loUnit) (hiScale : upper.limit.scale = hiUnit)
    (loOperator hiOperator loNumber hiNumber loUnitNode hiUnitNode : Nat)
    (loOperatorExact : lower.operator.id = loOperator) (hiOperatorExact : upper.operator.id = hiOperator)
    (loNumberExact : lower.limit.number.id = loNumber) (hiNumberExact : upper.limit.number.id = hiNumber)
    (loUnitExact : lower.limit.unit.id = loUnitNode) (hiUnitExact : upper.limit.unit.id = hiUnitNode) :
    ∃ band, target.boundedQuantity = .ok band ∧ band.nominal.id = targetId ∧
      band.target.identity = identity ∧ band.lower.operation = loOp ∧ band.upper.operation = hiOp ∧
      band.lower.limit.amount = loAmount ∧ band.upper.limit.amount = hiAmount ∧
      band.lower.limit.scale = loUnit ∧ band.upper.limit.scale = hiUnit ∧
      band.lower.operator.id = loOperator ∧ band.upper.operator.id = hiOperator ∧
      band.lower.limit.number.id = loNumber ∧ band.upper.limit.number.id = hiNumber ∧
      band.lower.limit.unit.id = loUnitNode ∧ band.upper.limit.unit.id = hiUnitNode := by
  have same := nominal.eq_of_id target (sourceExact.trans (sameId.trans targetExact.symm))
  subst target
  exact ⟨_,read,targetExact,rfl,loOperation,hiOperation,loMagnitude,hiMagnitude,loScale,hiScale,
    loOperatorExact,hiOperatorExact,loNumberExact,hiNumberExact,loUnitExact,hiUnitExact⟩

/-- A rational observation in a declared source unit. The denominator is
the actual measurement convention (e.g. 100 integer hundredths per unit),
not a rounded conversion or a unit inferred from a number. -/
structure ScaledMagnitude where
  amount : Nat
  unit : CnLaw.Quantitative.Unit
  denominator : Nat
  deriving DecidableEq

omit [DecidableEq E] in
def BoundedQuantity.contains (band : BoundedQuantity s) (sample : ScaledMagnitude) : FactStatus :=
  if sample.unit = band.lower.limit.scale ∧ sample.unit = band.upper.limit.scale ∧
      0 < sample.denominator then
    .ofBool (band.lower.operation.test sample.amount (band.lower.limit.amount * sample.denominator) &&
      band.upper.operation.test sample.amount (band.upper.limit.amount * sample.denominator))
  else .undetermined

omit [DecidableEq E] in
theorem BoundedQuantity.contains_inclusive (band : BoundedQuantity s) (sample : ScaledMagnitude)
    (lower : band.lower.operation = .ge) (upper : band.upper.operation = .le) :
    band.contains sample = .established ↔
      sample.unit = band.lower.limit.scale ∧ sample.unit = band.upper.limit.scale ∧
      0 < sample.denominator ∧
      band.lower.limit.amount * sample.denominator ≤ sample.amount ∧
      sample.amount ≤ band.upper.limit.amount * sample.denominator := by
  by_cases valid : sample.unit = band.lower.limit.scale ∧ sample.unit = band.upper.limit.scale ∧
      0 < sample.denominator
  · have same : band.lower.limit.scale = band.upper.limit.scale := valid.1.symm.trans valid.2.1
    simp [BoundedQuantity.contains,valid,lower,upper,FactStatus.ofBool_eq_established_iff,same]
  · rw [BoundedQuantity.contains,ite_eq_right valid]
    constructor
    · intro impossible
      cases impossible
    · intro h
      exact (valid ⟨h.1,h.2.1,h.2.2.1⟩).elim

omit [DecidableEq E] in
def BoundedQuantity.demand {T : Type} (band : BoundedQuantity s) (event : T) (person : ObjectId) : FactKey T :=
  ⟨s.record.site,band.nominal.id,event,.quantityRangeObservation person band.target
    band.lower.operator.id band.upper.operator.id⟩

omit [DecidableEq E] in
def BoundedQuantity.assess {T : Type} [DecidableEq T] (band : BoundedQuantity s) (event : T) (person : ObjectId)
    (samples : List (FactKey T × ScaledMagnitude)) : FactStatus :=
  ((observed samples (band.demand event person)).map band.contains).getD .undetermined

structure BoundMember (Identity : Type := ObjectId) where
  office : Identity
  owner : Option (SourceObjectOccurrence ObjectRef)
  deriving DecidableEq

/-- A single actual owner projection serves observed bounds, static
comparisons and their source-qualified measured variants. A category or
object is retained as the selected source occurrence; a missing or competing
qualifier is not silently dropped. -/
def NominalSelection.boundMemberUsing {Identity : Type} (member : NominalSelection s)
    (read : Cursor s → Except Failure Identity) : Except Failure (BoundMember Identity) := do
  unless !member.collective do throw .missingEvidence
  let identity ← read member.head
  let owner ← match member.shared ++ member.dependents with
    | [] => pure none
    | [qualifier] => do
      unless qualifier.node.row.grammar.dependency == some .nmod do throw .wrongSource
      let (actual,edges) ← qualifier.nominalStructure
      unless edges.isEmpty do throw .missingEvidence
      pure (some (⟨actual.id,← actual.objectReference⟩ : SourceObjectOccurrence ObjectRef))
    | _ => throw .missingEvidence
  return ⟨identity,owner⟩

structure MemberBound (s : Selected db key) where
  private mk ::
  frame : Cursor s
  members : List BoundMember
  predicate : ObjectId
  modifier : ObjectId
  kind : NKind
  op : Comparison
  limit : Measure s

/-- The office identity alone cannot discharge a qualified owner. Retain
the selected owner occurrence, not a second table of institution scopes. -/
def MemberBound.participants (b : MemberBound s) : List ObjectId :=
  b.members.map (·.office)

def Cursor.memberBound (frame : Cursor s) : Except Failure (MemberBound s) := do
  let some clause := frame.parent? | throw .invalidTree
  unless clause.node.row.grammar.category == .S &&
      frame.node.row.grammar.category == .lex .VERB && frame.node.row.grammar.dependency.isNone do
    throw .wrongSource
  -- A standalone numerical bound cannot discharge a marked condition or
  -- exception. Reuse the actual condition evaluator; errors fail closed too.
  let .ok none := interpretAssessmentAt (s := s) clause.id clause.node clause.located |
    throw .wrongSource
  let subject ← match clause.role .nsubj, clause.node.row.grammar.details.controlledSubjectFrom with
    | some direct, none => pure direct
    | none, some name => do
      unless clause.node.row.grammar.dependency == some .conj do throw .wrongSource
      let some host := clause.parent? | throw .invalidTree
      unless host.node.row.grammar.category == .S do throw .wrongSource
      let some parts := host.children | throw .invalidTree
      let [prior] := parts.filter (fun p => p.id < clause.node.start &&
        p.node.row.grammar.category == .S && p.node.row.grammar.dependency.isNone) | throw .conflict
      let some antecedent := prior.role .nsubj | throw .missingEvidence
      let bound ← s.syntaxEndpoint name true
      let some owner ← antecedent.nominalModifier .nmod | throw .missingField
      unless bound.id == owner.id do throw .wrongSource
      pure owner
    | _, _ => throw .conflict
  let members ← subject.nominalSelections
  unless members.all (!·.collective) do throw .missingEvidence
  let ids ← members.mapM (fun member => member.boundMemberUsing Cursor.objectId)
  unless ids.Nodup do throw .conflict
  let some mode := (frame.role .aux).bind Cursor.modality | throw .missingEvidence
  let some context := frame.role .advcl | throw .missingField
  let some modifier := context.role .advmod | throw .missingField
  let some obj := frame.role .obj | throw .missingField
  return ⟨frame,ids,← context.objectId,← modifier.objectId,mode,← comparison frame,← obj.measure⟩

structure BasisKey where
  site : Site
  occurrence : Nat
  participant : ObjectId
  predicate : ObjectId
  modifier : ObjectId
  caseKey : String
  owner : Option (SourceObjectOccurrence ObjectRef) := none
  deriving DecidableEq

omit [DecidableEq E] in
def MemberBound.demandFor (b : MemberBound s) (person : ObjectId)
    (owner : Option ObjectRef) (caseKey : String) : Option BasisKey := do
  let [selected] := b.members.filter (fun member =>
    member.office == person && member.owner.map (·.identity) == owner) | none
  return ⟨s.record.site,b.frame.id,person,b.predicate,b.modifier,caseKey,selected.owner⟩

omit [DecidableEq E] in
def MemberBound.demand (b : MemberBound s) (person : ObjectId) (caseKey : String) :
    Option BasisKey :=
  b.demandFor person none caseKey

omit [DecidableEq E] in
def MemberBound.evaluateFor (b : MemberBound s) (person : ObjectId)
    (owner : Option ObjectRef) (caseKey : String)
    (sample : QuantitySample) (bases : List (BasisKey × Basis)) : Option FactStatus := do
  let wanted ← b.demandFor person owner caseKey
  let some basis := observed bases wanted | return .undetermined
  let bound : Bound := ⟨b.op,b.limit.amount,b.limit.scale,basis⟩
  return (QuantityCriterion.exact bound).assessFor caseKey sample none

omit [DecidableEq E] in
def MemberBound.evaluate (b : MemberBound s) (person : ObjectId) (caseKey : String)
    (sample : QuantitySample) (bases : List (BasisKey × Basis)) : Option FactStatus :=
  b.evaluateFor person none caseKey sample bases

omit [DecidableEq E] in
def Cursor.universalQuantifier (c : Cursor s) : Except Failure _root_.Unit := do
  let some det := c.role .det | throw .missingField
  let some (.quantifier .universal) := (← det.bound).meaning | throw .wrongSource

omit [DecidableEq E] in
def Cursor.exportedTerm (c : Cursor s) : Except Failure Lean.Name := do
  let [name] := c.node.row.grammar.references.filterMap (fun r =>
    match r with | .exported n => some n | _ => none)
    | throw .missingEvidence
  return name

/-- The operands of a comparison are actual local nominal occurrences.
A shared legal term is not itself an authorized external quantity rule. -/
structure ComparisonOperands (s : Selected db key) where
  private mk ::
  frame : Cursor s
  left : Cursor s
  right : Cursor s
  leftQuantifier : Cursor s
  rightQuantifier : Cursor s
  leftOwner : Cursor s
  rightOwner : Cursor s
  leftQuantity : Cursor s
  rightQuantity : Cursor s
  operation : Comparison

def Cursor.comparisonOperands (frame : Cursor s) : Except Failure (ComparisonOperands s) := do
  let some parts := frame.children | throw .invalidTree
  let mut subjects := parts.filter (·.node.row.grammar.dependency == some .nsubj)
  if let some parent := frame.parent? then
    if parent.node.row.grammar.category == .S then
      let some siblings := parent.children | throw .invalidTree
      let external := siblings.filter (·.node.row.grammar.dependency == some .nsubj)
      if !external.isEmpty then
        let [head] := siblings.filter (fun child =>
          let g := child.node.row.grammar
          g.category == .lex .VERB && g.dependency.isNone && !g.adjunction) | throw .conflict
        unless head.id == frame.id do throw .wrongSource
        subjects := subjects ++ external
  let [left] := subjects | throw .wrongSource
  let some oblique := frame.role .obl | throw .missingField
  let some (_,right) := oblique.adposition .obl | throw .wrongSource
  left.universalQuantifier
  right.universalQuantifier
  let some leftQuantifier := left.role .det | throw .missingField
  let some rightQuantifier := right.role .det | throw .missingField
  let some leftOwner ← left.nominalModifier .nmod | throw .missingField
  let some rightOwner ← right.nominalModifier .nmod | throw .missingField
  return ⟨frame,left,right,leftQuantifier,rightQuantifier,leftOwner,rightOwner,
    ← left.nominalHead,← right.nominalHead,← comparison frame⟩

/-- A symbolic comparison and a law-defined fixed measurement share the
same two selected quantities and their actual owners. Selecting an owner
never collapses a coordinated group or changes the other endpoint. -/
structure ComparisonOwnerGroup (s : Selected db key) where
  private mk ::
  operands : ComparisonOperands s
  leftMembers : List (BoundMember (SourceObjectOccurrence ObjectRef))
  rightMember : BoundMember (SourceObjectOccurrence ObjectRef)

def Cursor.comparisonOwnerGroup (frame : Cursor s) :
    Except Failure (ComparisonOwnerGroup s) := do
  let operands ← frame.comparisonOperands
  let left ← operands.leftOwner.nominalSelections
  let right ← operands.rightOwner.nominalSelections
  unless left.all (!·.collective) && right.all (!·.collective) do throw .missingEvidence
  let [reference] := right | throw .conflict
  let read := fun c : Cursor s => do
    return (⟨c.id,← c.objectReference⟩ : SourceObjectOccurrence ObjectRef)
  let owners ← left.mapM fun member => member.boundMemberUsing read
  unless !owners.isEmpty &&
    (owners.map (fun m => (m.office.identity,m.owner.map (·.identity)))).Nodup do throw .conflict
  let rightMember ← reference.boundMemberUsing read
  return ⟨operands,owners,rightMember⟩

omit [DecidableEq E] in
/-- Without an explicit owner, only a genuine singleton is a scalar
comparison. A missing or competing owner supplies no evidence. -/
def ComparisonOwnerGroup.forOwner? (group : ComparisonOwnerGroup s)
    (owner : Option ObjectRef := none) (scope : Option ObjectRef := none) :
    Option (SourceObjectOccurrence ObjectRef) := do
  let [selected] := group.leftMembers.filter (fun member =>
    owner.all (· == member.office.identity) && member.owner.map (·.identity) == scope) | none
  return selected.office

structure MeasureComparison where
  private mk ::
  owner : ObjectId
  ownerScope : Option (SourceObjectOccurrence ObjectRef)
  referenceOwner : ObjectId
  referenceScope : Option (SourceObjectOccurrence ObjectRef)
  comparisonSite : Site
  comparisonOccurrence : Nat
  source : Site
  origin : Nat
  operation : Comparison
  magnitude : Nat
  scale : CnLaw.Quantitative.Unit

/-- Both comparands must cite the very same quantity occurrence.
The operand's owner and distributive scope are checked at its origin. -/
def Cursor.measureComparisons (frame : Cursor s) : Except Failure (List MeasureComparison) := do
  let group ← frame.comparisonOwnerGroup
  let operands := group.operands
  let owners ← group.leftMembers.mapM fun member => do
    let .object id := member.office.identity | throw .missingEvidence
    return (⟨id,member.owner⟩ : BoundMember)
  let .object other := group.rightMember.office.identity | throw .missingEvidence
  let a := operands.leftQuantity
  let b := operands.rightQuantity
  let x ← a.resolve (← a.exportedTerm)
  let y ← b.resolve (← b.exportedTerm)
  unless x.targetKey == y.targetKey && x.origin.id == y.origin.id do throw .wrongSource
  let some nominal := x.origin.parent? | throw .missingField
  let some clause := nominal.parent? | throw .missingField
  unless clause.node.row.grammar.category == .S && (← nominal.nominalHead).id == x.origin.id do
    throw .wrongSource
  let some subject := clause.role .nsubj | throw .missingField
  subject.universalQuantifier
  let [origin] ← subject.nominalSelections | throw .wrongSource
  let actual ← origin.boundMemberUsing Cursor.objectReference
  unless actual.office == .object other && actual.owner.map (·.identity) ==
    group.rightMember.owner.map (·.identity) do throw .wrongSource
  let some phrase := nominal.role .nmod | throw .missingField
  let amount ← phrase.measure
  let op := operands.operation
  return owners.map fun member => ⟨member.office,member.owner,other,group.rightMember.owner,
    s.record.site,frame.id,x.target.record.site,x.origin.id,op,amount.amount,amount.scale⟩

/-- A scalar request cannot silently collapse a coordinated comparand. -/
def Cursor.measureComparison (frame : Cursor s) : Except Failure MeasureComparison := do
  let [rule] ← frame.measureComparisons | throw .conflict
  return rule

def MeasureComparison.evaluateFor (rule : MeasureComparison)
    (owner : ObjectId) (ownerScope : Option ObjectRef)
    (referenceOwner : ObjectId) (referenceScope : Option ObjectRef)
    (amount : Nat) (scale : CnLaw.Quantitative.Unit) : Option Bool := do
  guard (rule.owner == owner && rule.ownerScope.map (·.identity) == ownerScope &&
    rule.referenceOwner == referenceOwner && rule.referenceScope.map (·.identity) == referenceScope &&
    rule.scale == scale)
  return rule.operation.test amount rule.magnitude

/-- A bare owner is deliberately ineligible for a genuinely qualified office. -/
def MeasureComparison.evaluate (rule : MeasureComparison) (owner : ObjectId)
    (amount : Nat) (scale : CnLaw.Quantitative.Unit) : Option Bool :=
  rule.evaluateFor owner none rule.referenceOwner none amount scale

omit [DecidableEq E] in
theorem MemberBound.with_basisFor (b : MemberBound s) (person : ObjectId)
    (owner : Option ObjectRef) (caseKey : String) (sample : QuantitySample)
    (demand : BasisKey) (basis : Basis)
    (found : b.demandFor person owner caseKey = some demand) :
    b.evaluateFor person owner caseKey sample [(demand,basis)] =
      some ((QuantityCriterion.exact ⟨b.op,b.limit.amount,b.limit.scale,basis⟩).assessFor caseKey sample none) := by
  simp [MemberBound.evaluateFor, found, Static.observed]

omit [DecidableEq E] in
theorem MemberBound.with_basis (b : MemberBound s) (person : ObjectId) (caseKey : String)
    (sample : QuantitySample) (demand : BasisKey) (basis : Basis)
    (found : b.demand person caseKey = some demand) :
    b.evaluate person caseKey sample [(demand,basis)] =
      some ((QuantityCriterion.exact ⟨b.op,b.limit.amount,b.limit.scale,basis⟩).assessFor caseKey sample none) := by
  have h : b.demandFor person none caseKey = some demand := found
  simp [MemberBound.evaluate, MemberBound.evaluateFor, h, Static.observed]



/-- Source-only period geometry is shared by corpus audit and selected
deadline evaluation. Neither calendar nor case evidence is loaded here. -/
structure DeadlinePeriodSource (s : Selected db key) where
  private mk ::
  scope : Cursor s
  knowledge : Cursor s
  predicate : Cursor s
  holder : Cursor s
  holderRef : ObjectRef
  measure : Measure s

def Cursor.deadlinePeriodSource (scope : Cursor s) : Except Failure (DeadlinePeriodSource s) := do
  let some (_,body) := scope.adposition .obl | throw .wrongSource
  let some parts := body.children | throw .invalidTree
  let some knowledge := body.role .advcl | throw .wrongSource
  let some upper := body.role .case | throw .wrongSource
  let [duration] := parts.filter (fun c => c.node.row.grammar.dependency.isNone &&
    c.node.row.grammar.category == .lex .NOUN) | throw .conflict
  unless parts.length == 3 && [knowledge.id,upper.id,duration.id].Nodup do throw .wrongSource
  let some (.numericComparison .le) := (← upper.bound).meaning | throw .wrongSource
  let some children := knowledge.children | throw .invalidTree
  let [(_,temporal)] ← Cursor.roleMeaningsIn children .mark SourceAtomicMeaning.isEventTimeRelation
    | throw .wrongSource
  unless temporal.meaning == some (.eventTimeRelation .after) do throw .wrongSource
  let [reference] ← knowledge.adverbialPredications | throw .wrongSource
  unless reference.object.isSome do throw .wrongSource
  let measured ← duration.measure
  unless measured.amount > 0 do throw .wrongSource
  let some parent := scope.parent? | throw .invalidTree
  let frame ← parent.owningPredicateContent
  unless frame.obliques.any (·.id == scope.id) do throw .wrongSource
  let some holder := frame.subject | throw .missingField
  let holderRef ← holder.objectReference
  return ⟨scope,reference.predicate,frame.predicate,holder,holderRef,measured⟩

/-- The expired reference must be a period, not a specified order. -/
def Cursor.expiredPeriodSource (marker : Cursor s) : Except Failure (DeadlinePeriodSource s) := do
  let .inr prior ← marker.expiryEndpoint | throw .wrongSource
  prior.deadlinePeriodSource

/-- Shared audit checks both sorts of earlier expiry source without
calling either calendar evaluator. -/
def Cursor.auditExpirySource (marker : Cursor s) : Except Failure _root_.Unit := do
  match ← marker.expiryEndpoint with
  | .inl _ => pure ()
  | .inr prior => discard <| prior.deadlinePeriodSource

end CnLaw.Syntax.Static
