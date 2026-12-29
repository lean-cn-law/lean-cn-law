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
end StaticAlignmentFixture
