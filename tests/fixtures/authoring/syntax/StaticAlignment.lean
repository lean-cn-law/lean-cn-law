import CnLaw.Kernel.Syntax.Article
import CnLawNormVerify.CheckedSentence

/-! Synthetic data. The two editions have identical words. -/
namespace StaticAlignmentFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLawNormVerify
open CnLawNormVerify.ArticleAlignment

private def articleOrdinals := Edition.EditionOrdinals.from [false, true]
private structure Family where
  instrument : String
private structure PreparedInput where
  family : Family
private def articlePreparedWindows : PreparedInput := ⟨⟨"fixture"⟩⟩

formalized_article demo retained_from false where
  | S claim source 1 "1"
    | NOUN "甲" .nsubj
    | VERB
      | VERB "做" => model duty : NKind := .duty => { explanation := "合成义务" }
      | NOUN "乙" .obj
    | PUNCT "。"

private def reference (e : Bool) : Edition.Reference := ⟨"fixture", if e then "new" else "old"⟩
private def key := demo.key `claim
private def pin (e : Bool) : Site :=
  ⟨key, ⟨"fixture","digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition (reference e) 1 "1" "甲做乙。"⟩

private def sec : Sec :=
  { id := "fixture#art1", lawId := "fixture", articleNo := 1, status := .inForce,
    subs := [("1",.inForce)] }
private def sample : Norm := {kind := .duty, who := "甲", what := "做乙", quote := "甲做乙。"}
private def snapshot (rules : List Norm) : Snapshot :=
  {law := "fixture", edition := "old", items := [⟨⟨sec,"1",some 0⟩,rules,true⟩]}

private def checks : Bool := Id.run do
  let .ok db := registry (some ∘ reference)
    (fun id ref => if id == key then some (pin (ref == reference true)) else none)
    (fun id e => if id == key then some (pin e) else none) [demo] | return false
  let .ok selected := select db key (.unique false (reference false)) | return false
  let mut words := []
  for i in [:selected.record.tree.index.nodes.size] do
    let some c := Cursor.at? selected i | return false
    words := Cursor.spelling c :: words
  unless words.reverse == ["甲", "做", "乙", "做乙", "。", "甲做乙。"] do return false
  let review : Review Bool :=
    ⟨db,false,reference false,pin false,`claim,[`claim.duty],.duty,simplePredication,.sentence⟩
  let real := snapshot [sample]
  let outcomes := CheckedSentence.regressions ⟨demo, review⟩ real
  unless outcomes.length == 13 && outcomes.all id do return false
  let rejected := fun (a : Article Bool Label Bindings) r base =>
    (CheckedSentence.checkedEvidence ⟨a, r⟩ base).isEmpty
  let changed := { demo with sentences := demo.sentences.map fun (s : Sentence Label Bindings) =>
    {s with rows := s.rows.map fun (t : TimedRow Label Bindings) =>
      {t with row := {t.row with input := some `extra}}} }
  return rejected changed review real &&
    rejected {demo with instrument := "different"} review real &&
    rejected demo {review with edition := true} real &&
    rejected demo {review with site := pin true} real &&
    rejected demo {review with effects := [`claim.duty,`claim.duty]} real &&
    rejected demo {review with effects := [`wrong.duty]} real &&
    rejected demo review (snapshot [sample,sample]) &&
    rejected demo review (snapshot [{sample with kind := .power}])

#guard checks
-- An unrelated synthetic numbered source: no real law names, IDs, or
-- Chinese-specific assumptions in the general scope reader.
formalized_article roster retained_from false where
  | S grant source 1 "1"
    | NOUN "A" .nsubj
    | VERB
      | NOUN "may" => model modality : NKind := .power => { explanation := "synthetic authorization" }
      | PUNCT ":"
      | VERB as items
        | VERB source "1[1].1"
          | PUNCT "(a)"
          | VERB
            | VERB "x" as actA
            | NOUN "u" .obj as targetA
          | PUNCT ";"
        | VERB source "1[1].2"
          | PUNCT "(b)"
          | VERB
            | VERB "y" as actB
            | NOUN "v" .obj as targetB
          | PUNCT "."

private def rosterKey := roster.key `grant
private def rosterPin (e : Bool) : Site :=
  ⟨rosterKey,⟨"fixture","digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition (reference e) 1 "1" "Amay:(a)xu;(b)yv."⟩

private def scopedGeometryChecks {db : Registry Bool} {key}
    (s : Selected db key) (e : Bool) : Bool := Id.run do
  let .ok root := query s `grant | return false
  let .ok list := query s `grant.items | return false
  let .ok lead := enumerationIntroduction root.cursor list.cursor | return false
  unless lead == LawSource.SourceText.inEdition (reference e) 1 "1" "Amay:" &&
      lead != LawSource.SourceText.inEdition (reference (!e)) 1 "1" "Amay:" do return false
  let .ok (first,_) := s.structuralChildSource (.sentence "1" 1 [1]) | return false
  let .ok (second,_) := s.structuralChildSource (.sentence "1" 1 [2]) | return false
  let .ok x := query s `grant.actA | return false
  let .ok u := query s `grant.targetA | return false
  let .ok y := query s `grant.actB | return false
  let .ok a := properAspect first [x.cursor] | return false
  let .ok b := properAspect first [u.cursor] | return false
  let .ok combined := properAspect first [x.cursor,u.cursor] | return false
  let .ok reversed := properAspect first [u.cursor,x.cursor] | return false
  let .error .wrongSource := properAspect first [x.cursor,y.cursor] | return false
  let .error .wrongSource := properAspect first [first] | return false
  let .error .conflict := properAspect first [x.cursor,x.cursor] | return false
  let .error .missingField := properAspect first [] | return false
  let .error .wrongSource := enumerationIntroduction root.cursor first | return false
  return a.id != b.id && combined.id == reversed.id && combined.spelling == "xu" &&
    a.spelling == "x" && b.spelling == "u" && second.id != first.id

private def rosterSnapshot (e : Bool) : Snapshot :=
  let rosterSec : Sec := {
    id := "fixture#roster"
    lawId := "fixture"
    articleNo := 1
    status := .inForce
    subs := [("1",.inForce)]
    childPaths := [[1,1],[1,2]] }
  let source := fun path text => LawSource.SourceText.inEdition (reference e) 1 path text
  { law := "fixture"
    edition := (reference e).key
    items := [⟨⟨rosterSec,"1",some 0⟩,
      [{kind := .power, who := "A", what := "xu", quote := "(a)xu;"},
       {kind := .power, who := "A", what := "yv", quote := "(b)yv."}],true⟩]
    itemSources := [source "1" "Amay:\n(a)xu;\n(b)yv.",source "1.1" "(a)xu;",source "1.2" "(b)yv."]}

private def reviewAspect {db : Registry Bool} {key} {s : Selected db key}
    (word : String) (anchor : Cursor s) (kind : NKind) : Option Norm := do
  guard (anchor.spelling == word)
  let body ← anchor.parent?
  let item ← body.parent?
  let root ← (query s `grant).toOption
  let [actor,_] ← root.cursor.children | none
  return {kind,who := actor.spelling,what := body.spelling,quote := item.spelling}

private def reviewIntroduction {db : Registry Bool} {key} {s : Selected db key}
    (list : Cursor s) (kind : NKind) : Option Norm := do
  let root ← (query s `grant).toOption
  let [actor,predicate] ← root.cursor.children | none
  let [modal,delimiter,items] ← predicate.children | none
  guard (items.id == list.id && modal.modality == some kind)
  let source ← (enumerationIntroduction root.cursor list).toOption
  return {kind,who := actor.spelling,what := modal.spelling ++ delimiter.spelling,quote := source.quotation}

private def scopedReviewChecks (e : Bool) : Bool := Id.run do
  let .ok db := registry (some ∘ reference)
    (fun id ref => if id == rosterKey then some (rosterPin (ref == reference true)) else none)
    (fun id edition => if id == rosterKey then some (rosterPin edition) else none) [roster] | return false
  let .ok s := select db rosterKey (.unique e (reference e)) | return false
  unless scopedGeometryChecks s e do return false
  let source := LawSource.SourceText.inEdition (reference e) 1 "1.1" "(a)xu;"
  let lead := LawSource.SourceText.inEdition (reference e) 1 "1" "Amay:"
  let review : Review Bool := ⟨db,e,reference e,rosterPin e,`grant,[`grant.modality],.power,
    reviewAspect "x",.enumerationAspect (some (.sentence "1" 1 [1])) source [`grant.actA] .power []⟩
  let other : Review Bool := { review with
    project := reviewAspect "u"
    scope := .enumerationAspect (some (.sentence "1" 1 [1])) source [`grant.targetA] .power []}
  let intro : Review Bool := { review with
    project := reviewIntroduction
    scope := .enumerationIntroduction `grant.items lead .power}
  let first : CheckedSentence.Binding Bool := ⟨roster,review⟩
  let second : CheckedSentence.Binding Bool := ⟨roster,other⟩
  let introduction : CheckedSentence.Binding Bool := ⟨roster,intro⟩
  let some (_,_,firstSource,_,firstAddress,some firstId,false) := first.describe | return false
  let some (_,_,secondSource,_,secondAddress,some secondId,false) := second.describe | return false
  let some (_,_,introSource,_,none,some introId,true) := introduction.describe | return false
  unless firstSource == secondSource && firstAddress == secondAddress && firstId != secondId &&
      introSource == lead && introId != firstId && introId != secondId do return false
  let current := rosterSnapshot e
  unless [first,second,introduction].all (fun binding =>
      (CheckedSentence.regressions binding current).all id) do return false
  -- An independent explicit lead may exclude punctuation from its
  -- semantic wording. This is still the same registered source scope.
  let directReview : Review Bool := { intro with project := fun cursor kind => do
    let norm ← reviewIntroduction cursor kind
    let text ← norm.what.dropSuffix? ":"
    return {norm with what := text.toString} }
  let direct : CheckedSentence.Binding Bool := ⟨roster,directReview⟩
  let directRecord : Norm := {kind := .power,who := "A",what := "may",quote := "Amay:"}
  let explicit := {current with items := current.items.map fun item =>
    {item with rules := directRecord :: item.rules} }
  unless CheckedSentence.verdict direct explicit == .agrees &&
      (CheckedSentence.regressions direct explicit).all id &&
      CheckedSentence.verdict direct current == .unavailable &&
      (CheckedSentence.checkedEvidence direct explicit).isEmpty do return false
  -- Partial matches remain quotation-only; an introduction has no child
  -- record of its own. A wrong selected aspect cannot borrow its sibling.
  let evidence := CheckedSentence.checkedEvidence first current ++ CheckedSentence.checkedEvidence second current ++
    CheckedSentence.checkedEvidence introduction current
  unless (articleRecordCoverage current (.ordinary 1) evidence).map (·.coverage) ==
      [.quotationOnly,.noDiscoveredEvidence] &&
      (CheckedSentence.checkedEvidence introduction current).isEmpty do return false
  let wrong := {review with scope := .enumerationAspect (some (.sentence "1" 1 [1])) source [`grant.actB] .power []}
  let wrongLead := { intro with
    scope := .enumerationIntroduction `grant.items
      (LawSource.SourceText.inEdition (reference (!e)) 1 "1" "Amay:") .power }
  return (CheckedSentence.Binding.describe ⟨roster,wrong⟩).isNone &&
    (CheckedSentence.Binding.describe ⟨roster,wrongLead⟩).isNone &&
    CheckedSentence.verdict first (rosterSnapshot (!e)) == .unavailable &&
    CheckedSentence.verdict introduction (rosterSnapshot (!e)) == .unavailable

#guard [false,true].all scopedReviewChecks

end StaticAlignmentFixture
