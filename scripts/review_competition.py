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
        need(status in ("certified","different-certified-edition","unresolved-certificate","unexported-proof-kind"),"unknown competition status")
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
        else:need("pairs" not in entry and "context" not in entry,"unresolved competition claims certificate")
        node["typedCompetition"]=projected
    return len(entries)
