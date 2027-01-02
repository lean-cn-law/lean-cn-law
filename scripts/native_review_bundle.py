"""Native registry review custody, distinct from the approved packet gate."""
from __future__ import annotations
import hashlib
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile

from export_selected_review import checked_edition, checked_workbench, revision
from lean_module_path import module_name_for_path
from project_review_node_interpretations import project
from review_registry_plan import plan_registries, render_driver
from verification.generate_national_corpus_shards import OUTPUT, import_catalog
from verify_static_batch import require

INVENTORY="native-inventory.json"


def sha(path):
    require(path.is_file() and not path.is_symlink(),"invalid native custody file")
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def read(path):
    require(path.is_file() and not path.is_symlink(),"invalid native review input")
    data=json.loads(path.read_text("utf8"))
    require(isinstance(data,dict),"invalid native review input")
    return data


def parse_selection(raw):
    def unique(pairs):
        result={}
        for k,v in pairs:
            require(k not in result,"duplicate native instrument selection")
            result[k]=v
        return result
    selection=json.loads(raw,object_pairs_hook=unique)
    require(isinstance(selection,dict) and selection
            and all(isinstance(k,str) and k and isinstance(v,str) and v for k,v in selection.items()),
            "native selection must specify exact law to registered edition keys")
    return selection


def plans_from_inventory(root,path,head,selection,packet_reserved):
    inventory=read(path)
    require(set(inventory)=={"schema","commit","authors","independentProviders","records",
                            "generatedProviders","generatedRecords"}
            and inventory["schema"]==1 and inventory["commit"]==head,"stale native discovery inventory")
    authors, independent=import_catalog(root)
    generated=[module_name_for_path(p.relative_to(root)) for p in sorted((root/OUTPUT).glob("*.lean"))]
    require(inventory["authors"]==authors and inventory["independentProviders"]==independent
            and inventory["generatedProviders"]==generated,"native discovery roster differs from exact checkout")
    plans,unavailable=plan_registries(inventory["records"],authors,independent,
        inventory["generatedRecords"],generated,as_of_day=0,packet_reserved=packet_reserved,selected=selection)
    require(not unavailable and {p.law:p.edition for p in plans}==selection,
            "requested native registry selection unavailable: "+str(unavailable))
    return plans


def validate_workbench(path,head,plan,inventory_sha,emission):
    data=read(path)
    selection=dict(kind="registered-native-registry",law=plan.law,edition=plan.edition,
                   inventory=inventory_sha,plan=plan.digest(),emission=emission)
    require(data.get("sourceRef")==head and data.get("nativeSelection")==selection
            and "staticSelection" not in data,"native registry cannot claim packet approval")
    count=checked_workbench(data,plan.edition,plan.law,"foreign native registry instrument")
    # Every selected actual source occurrence must be exported, not every
    # paragraph in the independently preserved printed article. A paragraph
    # can contain multiple distinct authored sentence positions.
    actual=Counter()
    for group in data.get("groups",[]):
        for row in group.get("syntaxRows",[]):
            src=row["source"];paragraph=src.get("paragraph");pos=src["position"]
            # Corpus.indexed permits the paragraph key or its explicit sentence
            # key, without descendants. Neither can name another printed point.
            physical=pos["path"];label=str(physical[0]);ordinal=physical[1] if len(physical)==2 else 1
            require(src.get("articleKey")==pos["articleKey"] and
                    paragraph in (label,f"{label}[{ordinal}]"),"authored source address differs from printed position")
            actual[(pos["articleKey"],paragraph)]+=1
    require(plan.active_positions and actual==Counter(plan.active_positions),
            "native review rows differ from actual active authored source positions")
    return count


def produce_native(root,stage,inventory_path,head,approval,selection,index,packet_reserved,*,include_norms=False):
    require(approval==head==revision(root),"native source commit not explicitly reviewed")
    require(index.get("commit")==head and index.get("dirty") is False,"stale compiled terminology")
    inventory_sha=sha(inventory_path)
    plans=plans_from_inventory(root,inventory_path,head,selection,packet_reserved)
    (stage/INVENTORY).write_bytes(inventory_path.read_bytes())
    require(sha(stage/INVENTORY)==inventory_sha,"discovery inventory drift")
    targets=list(dict.fromkeys(["CnLawNormVerify.ReviewCompetitionSelection"]+
        [m for p in plans for m in (p.provider,p.family_module,*(a[0] for a in p.authors))]))
    env={**os.environ,"LEAN_NUM_THREADS":"1"}
    # The Core proof worker already built the actual discovered source modules.
    # Only validate stock artifacts here. A stale target fails closed.
    subprocess.run(["lake","--no-cache","--no-build","build",*targets],cwd=root,env=env,check=True)
    norm_providers={}
    if include_norms:
        from review_norm_provider import select_provider
        norm_providers={p.law:select_provider(root,p.law,p.edition) for p in plans}
        extra=list(dict.fromkeys(m for p in norm_providers.values() if p is not None for m in p.modules()))
        if extra:
            subprocess.run(["lake","build","CnLawNormVerify.ReviewNormSelection",*extra],cwd=root,env=env,check=True)
    entries=[]
    with tempfile.TemporaryDirectory(prefix="cnlaw-native-selected-") as tmp:
        for i,plan in enumerate(plans):
            driver=Path(tmp)/f"Read{i}.lean"
            provider=norm_providers.get(plan.law)
            driver.write_text(render_driver(plan,provider),"utf8")
            raw=subprocess.check_output(["lake","env","lean","-j1","--run",str(driver)],cwd=root,env=env,encoding="utf8")
            emission=hashlib.sha256(raw.encode()).hexdigest()
            rows=checked_edition(raw,plan.edition)
            workbench=dict(sourceRef=head,groups=[dict(syntaxRows=rows)],
                           nativeSelection=dict(kind="registered-native-registry",law=plan.law,edition=plan.edition,
                             inventory=inventory_sha,plan=plan.digest(),emission=emission))
            from review_norm_candidates import validate_norm_rows
            validate_norm_rows(rows,provider)
            if provider is not None:
                from review_norm_provider import descriptor
                workbench["normSelection"]=descriptor(provider)
            project(workbench,index,"zh")
            file=f"native-{i}.json";path=stage/file
            path.write_text(json.dumps(workbench,ensure_ascii=False,separators=(",",":"))+"\n","utf8")
            count=validate_workbench(path,head,plan,inventory_sha,emission)
            entries.append(dict(law=plan.law,edition=plan.edition,plan=plan.digest(),emission=emission,
                                file=file,rows=count,workbench=sha(path)))
            if provider is not None:entries[-1]["normProvider"]=workbench["normSelection"]
    require(revision(root)==head and sha(inventory_path)==inventory_sha,"native review source or inventory drift")
    return dict(reviewedCommit=approval,selection=selection,inventory=inventory_sha,entries=entries)


def validate_native(root,bundle,head,manifest,packet_reserved):
    require(set(manifest)=={"reviewedCommit","selection","inventory","entries"}
            and manifest["reviewedCommit"]==head,"native registry review approval mismatch")
    inventory=bundle/INVENTORY
    require(sha(inventory)==manifest["inventory"],"native inventory digest mismatch")
    selection=parse_selection(json.dumps(manifest["selection"],ensure_ascii=False))
    plans=plans_from_inventory(root,inventory,head,selection,packet_reserved)
    entries=manifest["entries"]
    require(isinstance(entries,list) and len(entries)==len(plans),"native entry roster mismatch")
    outputs=[]
    for i,(plan,entry) in enumerate(zip(plans,entries)):
        file=f"native-{i}.json";path=bundle/file
        required={"law","edition","plan","emission","file","rows","workbench"}
        require(set(entry) in (required,required|{"normProvider"})
                and entry["law"]==plan.law and entry["edition"]==plan.edition and entry["plan"]==plan.digest()
                and entry["file"]==file and isinstance(entry["emission"],str)
                and len(entry["emission"])==64 and all(c in "0123456789abcdef" for c in entry["emission"]),
                "native workbench selects a different actual registry")
        require(sha(path)==entry["workbench"],"native workbench digest mismatch")
        count=validate_workbench(path,head,plan,manifest["inventory"],entry["emission"])
        from review_norm_candidates import validate_workbench_norm
        validate_workbench_norm(root,read(path),plan.law,plan.edition,entry.get("normProvider"))
        require(type(entry["rows"]) is int and count==entry["rows"],"native review row count mismatch")
        outputs.append(path)
    return outputs
