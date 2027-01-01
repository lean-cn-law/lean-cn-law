"""Validate typed independent Norm source candidates without inferring equivalence."""
from __future__ import annotations
import re

STATUSES={"exact-source-candidates","ambiguous-source","no-exact-quote","parent-only-unpaired","unavailable-source"}
KINDS={"duty","prohibition","permission","power","right","exemption","definition","penalty","effect","procedure","purpose","other"}
TEXT=("who","what","when","amount","scope","quote")

def need(ok,msg):
    if not ok:raise ValueError(msg)

def validate_norm_rows(rows,provider):
    """Only one explicitly registered provider; no unsolicited Norm data.

    This checks custody/shape/source linkage, not semantic truth or equivalence.
    The exact successful producer artifact remains the authority for records.
    """
    for row in rows:
        obj=row.get("normSourceCandidates")
        if provider is None:
            need("normSourceCandidates" not in row,"unsolicited Norm data")
            continue
        src=row.get("source",{})
        need((src.get("law"),src.get("edition"))==(provider.law,provider.edition)
             and src.get("registration")=="registered","wrong source provider")
        need(isinstance(obj,dict) and set(obj)=={"source","status","nationalSourceDigest","effective","records"}
             and obj["source"]==src,"Norm row has wrong exact selected source")
        need(obj["nationalSourceDigest"]==provider.sha256 and obj["effective"]==provider.effective
             and re.fullmatch(r"[0-9a-f]{64}",provider.sha256),"wrong independent Norm provider digest/commencement")
        status,records=obj["status"],obj["records"]
        need(isinstance(status,str) and status in STATUSES and isinstance(records,list) and bool(records)==(status=="exact-source-candidates"),
             "inconsistent Norm pairing status")
        for n in records:
            need(isinstance(n,dict) and set(n)=={"kind","conditions","exceptions","refs",*TEXT}
                 and isinstance(n["kind"],str) and n["kind"] in KINDS and all(isinstance(n[k],str) for k in TEXT)
                 and n["quote"]==src.get("quotation") and bool(n["quote"]),"malformed Norm or mismatched quotation")
            need(all(isinstance(n[k],list) and all(isinstance(v,str) for v in n[k])
                     for k in ("conditions","exceptions")),"invalid Norm premises/exception fields")
            need(isinstance(n["refs"],list),"invalid Norm references")
            for ref in n["refs"]:
                need(isinstance(ref,dict) and set(ref)=={"law","section","article","paragraph","index","valid"}
                     and ref["valid"] is True
                     and all(isinstance(ref[k],str) for k in ("law","section","article","paragraph"))
                     and all(ref[k] for k in ("law","section","article"))
                     and (ref["index"] is None or type(ref["index"]) is int and ref["index"]>=0),
                     "malformed Norm reference")
    return len(rows)

def validate_workbench_norm(root,data,law,edition,claimed):
    need(data.get("normSelection")==claimed,"workbench Norm custody mismatch")
    if claimed is None:need("normSelection" not in data,"unsolicited Norm selection")
    provider=None
    if claimed is not None:
        from review_norm_provider import registered_descriptor
        provider=registered_descriptor(root,law,edition,claimed)
    rows=[r for group in data.get("groups",[]) for r in group.get("syntaxRows",[])]
    validate_norm_rows(rows,provider)
    return provider
