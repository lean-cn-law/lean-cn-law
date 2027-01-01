"""Validate actual typed competition projections; no terminology or text inference."""
from __future__ import annotations

def need(ok,msg):
    if not ok:raise ValueError(msg)

def walk(node):
    yield node
    for child in node.get("children",[]):yield from walk(child)

def name_parts(parts):
    need(isinstance(parts,list) and parts,"missing typed name")
    values=[]
    for part in parts:
        need(isinstance(part,dict) and len(part)==1,"invalid name part")
        kind,value=next(iter(part.items()))
        need(kind in ("str","num") and isinstance(value,dict) and set(value)=={"value"},"invalid typed name")
        value=value["value"]
        need((kind=="str" and isinstance(value,str) and value) or
             (kind=="num" and type(value) is int and value>=0),"invalid typed name value")
        values.append((kind,value))
    return tuple(values)

def name_label(parts):
    # Display only; typed tuple above is the actual comparison identity.
    return ".".join(str(value) for _,value in name_parts(parts))

def project_competition(row, context_check=None):
    entries=row.get("competitionReview",[])
    need(isinstance(entries,list),"invalid competition inventory")
    nodes=list(walk(row["tree"]));seen=set()
    for node in nodes:node.pop("typedCompetition",None)
    for entry in entries:
        need(entry.get("source")==row["source"],"competition source differs")
        node_id=entry.get("nodeId")
        matches=[n for n in nodes if n.get("nodeId")==node_id]
        need(type(node_id) is int and node_id not in seen and len(matches)==1,"ambiguous competition anchor")
        seen.add(node_id);node=matches[0]
        need((entry.get("first"),entry.get("stop"))==(node.get("first"),node.get("stop")),"competition span differs")
        status=entry.get("status")
        need(status in ("certified","different-certified-edition","unresolved-certificate","unexported-proof-kind","logical-certified","unresolved-logical-difference","conditional-theorem"),"unknown competition status")
        d=entry.get("declaration")
        need(isinstance(d,dict) and len(d)==1,"invalid competition declaration")
        kind,payload=next(iter(d.items()))
        need(isinstance(payload,dict) and set(payload)=={"roster"} and isinstance(payload["roster"],dict),"invalid competition roster")
        roster=payload["roster"];alts=roster.get("alternatives")
        need(isinstance(alts,list) and len(alts)>=2,"invalid candidate roster")
        keys=[name_parts(a["key"]) for a in alts]
        need(len(set(keys))==len(keys),"repeated actual candidate")
        projected={**entry,"alternativesDisplay":[{**a,"keyLabel":name_label(a["key"])} for a in alts]}
        if status=="certified":
            need(kind=="classification","unsupported proof kind cannot claim certificate")
            pairs=entry.get("pairs")
            need(isinstance(pairs,list),"missing typed certificates")
            identities=[];projected_pairs=[]
            for pair in pairs:
                need(isinstance(pair,dict) and set(pair)=={"leftIndex","rightIndex"},"invalid certificate endpoint encoding")
                left,right=pair["leftIndex"],pair["rightIndex"]
                need(type(left) is int and type(right) is int and
                     0<=left<len(keys) and 0<=right<len(keys) and left!=right,
                     "invalid certificate endpoint")
                identities.append(frozenset((left,right)))
                l,r=alts[left]["key"],alts[right]["key"]
                projected_pairs.append({**pair,"left":l,"right":r,
                                        "leftLabel":name_label(l),"rightLabel":name_label(r)})
            expected={frozenset((i,j)) for i in range(len(keys)) for j in range(i+1,len(keys))}
            need(len(identities)==len(set(identities)) and set(identities)==expected,"incomplete or foreign certificate pairs")
            context=entry.get("context")
            if context is not None:
                need(isinstance(context,dict) and all(k in context for k in ("sourceKey","identity","quotation","position")),"invalid competition context")
                if context_check is not None:need(context_check(context),"competition context differs from independent source")
            projected["pairs"]=projected_pairs
        elif status=="logical-certified":
            need(kind=="conditionGrouping" and "pairs" not in entry and "context" not in entry,
                 "logical proof cannot claim case certificate")
            logical=entry.get("logicalDifference")
            need(isinstance(logical,dict) and set(logical)=={"governingNodeId","anchorIds","pairs"},
                 "invalid logical proof scope")
            by_id={n.get("nodeId"):n for n in nodes}
            scope=logical["governingNodeId"]; anchors=logical["anchorIds"]
            need(type(scope) is int and scope in by_id and isinstance(anchors,list) and anchors
                 and all(type(i) is int and i in by_id for i in anchors),"invalid logical source anchors")
            descendants={n.get("nodeId") for n in walk(by_id[scope])}
            need(node_id in descendants and set(anchors)<=descendants,"logical proof outside scope")
            need(isinstance(logical["pairs"],list),"invalid logical pairs")
            indices=[];pairs=[]
            for pair in logical["pairs"]:
                need(isinstance(pair,dict) and set(pair)=={"leftIndex","rightIndex","hypotheses","leftStatus","rightStatus"},
                     "invalid logical pair fields")
                left,right=pair["leftIndex"],pair["rightIndex"]
                need(type(left) is int and type(right) is int and 0<=left<right<len(keys),
                     "invalid logical proof indices")
                need({pair["leftStatus"],pair["rightStatus"]}=={"established","negated"},
                     "unknown or same status is not a logical distinction")
                hyps=pair["hypotheses"]
                need(isinstance(hyps,list) and all(isinstance(h,dict) and set(h)=={"nodeId","status"}
                     and isinstance(h["status"],str) and h["status"] in ("established","negated","undetermined") for h in hyps)
                     and [h["nodeId"] for h in hyps]==anchors,"logical hypotheses differ from actual anchors")
                indices.append((left,right))
                pairs.append({**pair,"leftLabel":name_label(alts[left]["key"]),"rightLabel":name_label(alts[right]["key"])})
            expected={(i,j) for i in range(len(keys)) for j in range(i+1,len(keys))}
            need(len(indices)==len(set(indices)) and set(indices)==expected,"incomplete logical pair coverage")
            projected["logicalDifference"]={**logical,"pairs":pairs}
        elif status=="conditional-theorem":
            need(kind=="eventDeadline" and all(k not in entry for k in ("pairs","context","logicalDifference")),
                 "conditional implication cannot claim case or existence certificate")
            conditional=entry.get("conditionalDifference")
            need(isinstance(conditional,dict) and set(conditional)=={"theorem","pairs","measure","knowledgeNodeId","governingNodeId","holderNodeId"}
                 and conditional["theorem"]=="deadline-anchor-opposition","invalid conditional theorem")
            policy=roster.get("context")
            need(isinstance(policy,list) and len(policy)==1 and policy[0].get("holidayPolicy")=="rolloverToNextWorkday",
                 "unsupported conditional period policy")
            by_id={n.get("nodeId"):n for n in nodes}; measure=conditional["measure"]
            need(isinstance(measure,dict) and set(measure)=={"numberNodeId","unitNodeId","amount","scale"}
                 and type(measure["amount"]) is int and measure["amount"]>0
                 and measure["scale"] in ("calendarDay","workingDay","calendarMonth","calendarYear"),
                 "invalid source measure")
            for loc in ("knowledgeNodeId","governingNodeId","holderNodeId"):
                need(type(conditional[loc]) is int and conditional[loc] in by_id,"missing conditional source endpoint")
            for loc in ("numberNodeId","unitNodeId"):
                need(type(measure[loc]) is int and measure[loc] in by_id,"missing source duration endpoint")
            facts=row.get("grammarReview",{}).get("facts",[])
            for field,loc,value in (("quantityMagnitude","numberNodeId",measure["amount"]),("quantityUnit","unitNodeId",measure["scale"])):
                matches=[f["meaning"] for f in facts if f.get("nodeId")==measure[loc] and f.get("kind")=="declaredMeaning" and f.get("mode")==field]
                need(matches==[{field:{"value":value}}],"conditional theorem measure not from actual typed source")
            pairs=conditional["pairs"]
            need(isinstance(pairs,list) and len(pairs)==1 and len(keys)==2,"unknown conditional roster")
            pair=pairs[0]
            need(isinstance(pair,dict) and set(pair)=={"leftIndex","rightIndex"},"invalid conditional pair")
            left,right=pair["leftIndex"],pair["rightIndex"]
            need(type(left) is int and type(right) is int and {left,right}=={0,1}
                 and alts[left]["program"]["program"]["priorAnchor"]=="opening"
                 and alts[right]["program"]["program"]["priorAnchor"]=="openingNotice","wrong conditional anchor pair")
            projected["conditionalDifference"]={**conditional,"pairs":[{**pair,
                "leftLabel":name_label(alts[left]["key"]),"rightLabel":name_label(alts[right]["key"])}]}
        else:need(all(k not in entry for k in ("pairs","context","logicalDifference","conditionalDifference")),
                  "unresolved competition claims proof")
        if status=="certified":need(all(k not in entry for k in ("logicalDifference","conditionalDifference")),"mixed proof kinds")
        if status=="logical-certified":need("conditionalDifference" not in entry,"mixed proof kinds")
        node["typedCompetition"]=projected
    return len(entries)
