import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Compiler.Address

/-! Synthetic unnumbered body controls. The body is the existing ArticleId.body
source identity, not a new numbered article or a special semantic model. -/
namespace NativeBodySource
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static Lean

run_cmd do
  let env ← Lean.getEnv
  let read (text : String) : Except String ArticleId := do
    let stx ← Lean.Parser.runParserCategory env `articleSourceNumber text
    articleIdValue ⟨stx⟩
  match read "body", read "7" with
  | .ok bodyId, .ok numberId =>
    unless bodyId == ArticleId.body && numberId == ArticleId.ordinary 7 do
      throwError "body marker did not preserve the existing typed numbering identity"
  | .error err, _ => throwError "body marker rejected: {err}"
  | _, .error err => throwError "number marker rejected: {err}"
  if (read "body7").isOk then throwError "unexpected body-number mixture"

edition_family for registered "synthetic-native-body" titled "Fixture" where
  enacted ("2020-01-01", 20200101)

formalized_article nativeBody retained_from .enacted2020 source body where
  | S passage source "1[1]"
    | NOUN "序言"
    | PUNCT "。"

formalized_article numbered retained_from .enacted2020 source 7 where
  | S passage source "1[1]"
    | NOUN "条文"
    | PUNCT "。"

#guard nativeBody.sentences.any fun s => s.numbers.any (fun n => n.2 == ArticleId.body)
#guard numbered.sentences.any fun s => s.numbers.any (fun n => n.2 == ArticleId.ordinary 7)
#guard ArticleId.body != ArticleId.ordinary 7

/-- expected exactly one source numbering declaration -/
#guard_msgs (error, substring := true) in
formalized_article wrongNumber retained_from .enacted2020 source body where
  | S passage source 7 "1[1]"
    | NOUN "序言"
    | PUNCT "。"

/-- expected exactly one source numbering declaration -/
#guard_msgs (error, substring := true) in
formalized_article wrongBody retained_from .enacted2020 source 7 where
  | S passage source body "1[1]"
    | NOUN "条文"
    | PUNCT "。"

end NativeBodySource
