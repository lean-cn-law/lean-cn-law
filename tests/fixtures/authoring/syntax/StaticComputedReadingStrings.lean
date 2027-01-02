import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

/-! The trusted typed constant is deliberately constructed from closed
strings rather than source string literals. This synthetic roster is not
a legally authorized interpretation or a new law. -/
namespace StaticComputedReadingStrings
open CnLaw CnLaw.Syntax.Static CnLaw.TemporalValidity Lean

def computedRoster : Readings :=
  { alternatives :=
      [⟨`first, .classification ⟨`subject, ⟨"对象" ++ "甲"⟩⟩⟩,
       ⟨`second, .designation ⟨`subject, ⟨"对象" ++ "甲"⟩⟩ ⟨"属性" ++ "乙"⟩
         [⟨`class, ⟨"类" ++ "别"⟩⟩]⟩]
    preferred := some `second
    window := ⟨"时钟" ++ "-甲", ⟨.corpus ("法" ++ "@版甲"),
      .timed 20260101 9 .hour, some (.timed 20260102 11 .minute,.superseded)⟩⟩
    context := some ⟨`context, ⟨"法" ++ "律", "版" ++ "甲"⟩,
      ⟨"时钟" ++ "-乙", ⟨.provision ("法" ++ "律") (.ordinary 1) [2],
        .timed 20260101 3 .second, none⟩⟩⟩ }

run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let actual ← CnLaw.Syntax.Static.Lower.importedReadings `StaticComputedReadingStrings.computedRoster
    unless decide (actual = computedRoster) do
      throwError "computed closed roster did not preserve exact source/clock/identity data"

edition_family for registered "synthetic-computed-roster" titled "Fixture" where
  enacted ("2026-01-01", 20260101)

formalized_article demo retained_from .enacted2026 where
  | S firstSentence source 1 "1"
    | NOUN "甲" => model identity : Objects.ObjectId := ⟨"subject"⟩ =>
        { explanation := "synthetic", interpretations := computedRoster }

#guard demo.sentences.any fun sentence => sentence.rows.any fun cell =>
  cell.row.grammar.references.any fun link => decide (link = Link.alternatives (.classification computedRoster))
#guard computedRoster.window.basis == "时钟-甲" && computedRoster.valid

def malformed : Readings :=
  { computedRoster with window := ⟨"" ++ "", ⟨.corpus ("法" ++ "@版甲"), .date 20260101, none⟩⟩ }

def unauthorized : List String := ["法" ++ "律"]

/-- error: invalid source readings -/
#guard_msgs in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let _ ← CnLaw.Syntax.Static.Lower.importedReadings `StaticComputedReadingStrings.malformed
    pure ()

/-- error: expected a typed Readings constant: StaticComputedReadingStrings.unauthorized -/
#guard_msgs in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let _ ← CnLaw.Syntax.Static.Lower.importedReadings `StaticComputedReadingStrings.unauthorized
    pure ()

end StaticComputedReadingStrings
