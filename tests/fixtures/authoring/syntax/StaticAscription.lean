import CnLaw.Kernel.Syntax.Compiler.Static

/-! Synthetic same-grammar ascription. The local harness feeds the existing
sentence parser to the data lowering without registering an author command. -/
namespace StaticAscriptionFixture
open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

private def domain := Edition.EditionOrdinals.from [false,true]

local macro "inspect_static% " item:articleSentenceSpec : term => do
  let s := item.raw
  unless s.isOfKind `CnLaw.Syntax.articleSourceAddressInForce do Macro.throwErrorAt s "expected sentence"
  let owner := s[2].getId
  let aliases := if s[7].getArgs.isEmpty then #[] else #[owner ++ s[7][1].getId]
  Lower.sentence (← `(domain)) owner aliases (s[8].getArgs.map (fun c => ⟨c⟩))

private def table := inspect_static%
  | S sample source 1 "1" model grant
    | NOUN "甲" .nsubj => model member : ObjectId := ⟨"person"⟩ => { explanation := "合成语义标记" }
    | VERB
      | VERB "有" => model assignment : NormativeAscription := .ascribes => { explanation := "合成语义标记" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "乙" => model conduct : ObjectId := ⟨"conduct"⟩ => { explanation := "合成语义标记" }
          , { adjunctDistribution := .distributive }
        | NOUN
          | NOUN "丙" => model first : NKind := .right => { explanation := "合成语义标记" }
          | CCONJ "和"
          | NOUN "丁" .conj => model second : NKind := .duty => { explanation := "合成语义标记" }
    | PUNCT "。" retained_from true

private def key : ProvisionId := ⟨"sample"⟩
private def ref (e : Bool) : Edition.Reference := ⟨"fixture", if e then "new" else "old"⟩
private def site (e : Bool) : Site :=
  ⟨key, ⟨"case", "fixture-digest", 1, [1]⟩, .paragraph "1",
    LawSource.SourceText.inEdition (ref e) 1 "1" (if e then "甲有乙丙和丁。" else "甲有乙丙和丁")⟩

private def check (e : Bool) : Bool := Id.run do
  let .ok timeline := table | return false
  let db := timeline.archive key (some ∘ ref) (fun _ r => some (site (r == ref true))) (some ∘ site)
  let .ok s := select db key (.unique e (ref e)) | return false
  let .ok hit := query s `sample.grant | return false
  let some positions := hit.cursor.ascriptions | return false
  let .ok word := query s `sample.conduct | return false
  return positions.map (·.kind) == [.right,.duty] &&
    positions.all (fun p => p.holder.identity == some ⟨"person"⟩ &&
      p.modifiers.map (·.identity) == [some ⟨"conduct"⟩]) &&
    (evidence word).first == 2 && (evidence word).site == site e &&
    (evidence hit).stop == (if e then 7 else 6)

#guard check false
#guard check true

end StaticAscriptionFixture
