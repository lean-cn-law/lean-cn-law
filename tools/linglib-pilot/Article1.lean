import Dependency
import Modality
import Linglib.Syntax.CCG.Derivation

/-! AI: Source-checked Article 1 pilot; candidate parses are not registered Semantics readings. -/
namespace LinglibPilot.Article1

def article : String := "中华人民共和国是工人阶级领导的、以工农联盟为基础的人民民主专政的社会主义国家。"
def words : List String :=
  ["中华人民共和国", "是", "工人阶级", "领导", "的", "、", "以", "工农联盟", "为", "基础",
   "的", "人民民主专政", "的", "社会主义", "国家", "。"]

inductive Relation where
  | subject | copula | modifier | relativizer | coordination | punctuation | marker | argument | predicate
  deriving DecidableEq, Repr

def arcs : List (Fin 16 × Fin 16 × Relation) :=
  [(14,0,.subject), (14,1,.copula), (14,3,.modifier), (3,2,.subject), (3,4,.relativizer),
   (3,9,.coordination), (9,5,.punctuation), (9,6,.marker), (9,7,.argument), (9,8,.predicate),
   (9,10,.relativizer), (14,11,.modifier), (11,12,.relativizer), (14,13,.modifier),
   (14,15,.punctuation)]

#guard treeMatches article (fun i => words[i.val]!) ⟨14, by decide⟩ arcs
#guard !(treeMatches article (fun i => words[i.val]!) ⟨14, by decide⟩ (arcs.drop 1))

namespace CcgProbe
open CCG CCG.Derivation
inductive Atom where
  | s | n | np | lead | baseIntro | basis
  deriving DecidableEq

abbrev S : Cat Atom := .atom .s
abbrev N : Cat Atom := .atom .n
abbrev NP : Cat Atom := .atom .np
abbrev L : Cat Atom := .atom .lead
abbrev B : Cat Atom := .atom .baseIntro
abbrev F : Cat Atom := .atom .basis
abbrev fw (x y : Cat Atom) : Cat Atom := .slash .right x .star y
abbrev bw (x y : Cat Atom) : Cat Atom := .slash .left x .star y
abbrev M := fw N N
abbrev D := Derivation (fun _ : Cat Atom => String) (.multimodal 0)
def w (cat : Cat Atom) (tok : String) : D cat := .lex cat tok

def leading : D M := bapp (bapp (w NP "工人阶级") (w (bw L NP) "领导")) (w (bw M L) "的")
def based : D M := bapp (bapp (fapp (w (fw B NP) "以") (w NP "工农联盟"))
    (fapp (w (fw (bw F B) N) "为") (w N "基础"))) (w (bw M F) "的")
def coordinated : D M := bapp leading (fapp (w (fw (bw M M) M) "、") based)
def socialistState : D N := fapp (w M "社会主义") (w N "国家")
def withRegime : D N := fapp (bapp (w N "人民民主专政") (w (bw M N) "的")) socialistState
def state : D N := fapp coordinated withRegime
def documentSentence : D S :=
  bapp (bapp (w NP "中华人民共和国") (fapp (w (fw (bw S NP) N) "是") state)) (w (bw S S) "。")

-- AI: Alternate modifier attachment under the very same controlled lexicon.
def altRegime : D N := fapp coordinated (w N "人民民主专政")
def altState : D N := fapp (bapp altRegime (w (bw M N) "的")) socialistState
def alternate : D S :=
  bapp (bapp (w NP "中华人民共和国") (fapp (w (fw (bw S NP) N) "是") altState)) (w (bw S S) "。")
example : alternate.yield = documentSentence.yield := by decide
example : documentSentence.yield = words := by decide
example : String.join documentSentence.yield = article := by decide
example : documentSentence.opCount = 15 := by decide
example : ¬ documentSentence.HasComp := by decide
end CcgProbe

/-! AI: Anchor the study to the exact chapter location in each supplied repository text. -/
def matchesCorpus (text : String) : Bool :=
  (text.splitOn "\n").any fun line => line == "第一条　" ++ article || line == "第一条 " ++ article

def checkCorpus (paths : List String) : IO Unit := do
  if paths.isEmpty then throw <| IO.userError "Supply at least one edition file"
  for path in paths do
    unless matchesCorpus (← IO.FS.readFile path) do
      throw <| IO.userError s!"Article 1 does not match the pilot: {path}"
  IO.println s!"Article 1: verified dependency tree, two CCG candidates, and separate quantifier/modal scope; exact source checked in {paths.length} edition files."

end LinglibPilot.Article1

def main := LinglibPilot.Article1.checkCorpus
