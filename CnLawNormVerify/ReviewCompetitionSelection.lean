import CnLawNormVerify.ReviewEditionSelection
import CnLaw.Kernel.Syntax.Reference.Competition.Proofs
import CnLawNormVerify.ReviewGroupingLogic
import CnLawNormVerify.ReviewDeadlineLogic

/-! Optional typed competition projection. Only review consumers import it. -/
namespace CnLawNormVerify.ReviewCompetitionSelection
open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.TemporalValidity

def augment [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time]
    (windows : Edition.WindowIndex E Time) (article : Article E Label Bindings)
    {db : Registry E} {key : ProvisionId}
    (selected : Selected db key) (row : Json) : IO Json := do
  let mut result : Array Json := #[]
  for node in selected.record.tree.index.nodes do
    let alternatives := node.row.grammar.references.filterMap fun link => match link with
      | .alternatives r => some r
      | _ => none
    if alternatives.isEmpty then continue
    let [declared] := alternatives | throw (IO.userError "ambiguous local alternatives")
    let .ok source := row.getObjVal? "source" | throw (IO.userError "missing source")
    let [owner] := article.sentences.filter (fun item => article.key item.owner == selected.record.site.identity) |
      throw (IO.userError "ambiguous source owner")
    let [name] := node.row.names | throw (IO.userError "ambiguous reading definition")
    unless owner.owner.isPrefixOf name do throw (IO.userError "wrong reading owner")
    let .ok hit := query selected name | throw (IO.userError "missing reading node")
    let .ok (anchor,actual) := hit.cursor.selectedReadingDeclaration |
      throw (IO.userError "invalid selected readings")
    unless anchor.id == hit.id && actual == declared do
      throw (IO.userError "reading source mismatch")
    let initial := [("source",source),("nodeId",toJson anchor.id),
      ("nodeName",toJson name.toString),("first",toJson anchor.node.first),
      ("stop",toJson anchor.node.stop),("declaration",toJson declared)]
    match actual with
    | .classification _ =>
      match article.autoCompetition db owner.owner (name.replacePrefix owner.owner .anonymous) windows with
      | .ok proof =>
        if proof.selected.ref == selected.ref && proof.selected.record.site == selected.record.site && proof.origin.id == anchor.id then
          -- Comparisons.exactKeys binds these actual Fin endpoints to the
          -- ordered roster. Do not serialize them through the default
          -- textual Lean.Name instance (distinct typed names can collide).
          let certified := proof.contest.proof.certificates.toList.map fun cert =>
            Json.mkObj [("leftIndex",toJson cert.left.val),
              ("rightIndex",toJson cert.right.val)]
          let context ← match proof.contest.context with
            | none => pure Json.null
            | some actual =>
              let .ok contextSite := db.exactSource (.unique selected.edition selected.ref) actual |
                throw (IO.userError "invalid certified context")
              let some key := actual.provision.registeredKey? |
                throw (IO.userError "missing certified context registration")
              pure (Json.mkObj [("sourceKey",toJson key),("quotation",toJson actual.quotation),
                ("identity",toJson contextSite.identity.key),("position",Json.mkObj [
                  ("corpusId",toJson contextSite.position.corpusId),
                  ("sha256",toJson contextSite.position.sha256),
                  ("articleKey",toJson contextSite.position.article.key),
                  ("path",toJson contextSite.position.path)])])
          result := result.push (Json.mkObj (initial ++ [("status",toJson "certified"),
            ("pairs",toJson certified),("context",context)]))
        else result := result.push (Json.mkObj (initial ++ [("status",toJson "different-certified-edition")]))
      | .error _ => result := result.push (Json.mkObj (initial ++ [("status",toJson "unresolved-certificate")]))
    | .conditionGrouping _ =>
      -- The sentence owner's actual governing scope is the only selected
      -- source used here. An unsupported nesting stays unresolved instead
      -- of borrowing an unrelated condition or trying arbitrary parents.
      let logical := do
        let root ← query selected owner.owner
        let prepared ← root.declaredGroupingPlans hit
        ReviewGroupingLogic.project prepared
      match logical with
      | .ok (some evidence) =>
        result := result.push (Json.mkObj (initial ++ [("status",toJson "logical-certified"),
          ("logicalDifference",evidence)]))
      | _ => result := result.push (Json.mkObj (initial ++ [("status",toJson "unresolved-logical-difference")]))
    | .eventDeadline roster =>
      match ReviewDeadlineLogic.project anchor roster with
      | .ok (some evidence) =>
        result := result.push (Json.mkObj (initial ++ [("status",toJson "conditional-theorem"),
          ("conditionalDifference",evidence)]))
      | _ => result := result.push (Json.mkObj (initial ++ [("status",toJson "unresolved-logical-difference")]))
  return row.setObjVal! "competitionReview" (toJson result)

def emit [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time]
    (archive : Corpus.CorpusData E) (reference : E → Option Edition.Reference)
    (windows : Edition.WindowIndex E Time) (articles : List (Article E Label Bindings))
    (editionKey : String) (provisionKey : Option String) : IO Unit :=
  ReviewEditionSelection.emitUsing archive reference articles editionKey provisionKey
    (fun article selected row => augment windows article selected row)

end CnLawNormVerify.ReviewCompetitionSelection
