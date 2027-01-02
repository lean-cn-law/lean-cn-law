"""Build source-first law reading using existing independent corpus readers.
Selected workbenches are optional outputs of export_selected_review.py, not a second parser.
"""
from __future__ import annotations
import argparse, hashlib, json, re, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
HISTORY_PROVIDER = Path('corpus/constitution-history')

def history_registration(root, snapshots):
    """Match the existing independent historical source provider by registration,
    never by a hardcoded instrument ID or authored filename."""
    matches = [s for s in snapshots if isinstance(s.get('complete_text'),str)
               and Path(s['complete_text']).is_relative_to(HISTORY_PROVIDER)]
    if len(matches) != 1:
        raise ValueError('missing or ambiguous historical archive registration')
    return matches[0]

def dump(x): return json.dumps(x,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n'

def build(root, dest, workbenches=(), historical=(), *, verified_native=False):
    sys.path[:0]=[str(root/'scripts'),str(root/'corpus/constitution-history')]
    from reconstruct import editions, source, numbered_articles, article_evidence, article_number
    from archive_addresses import sentence_source_evidence, body_source_evidence
    from normverify_scaffold import resolve_official_articles, load_registered_snapshots
    from parsers import article_label, article_sort_key
    from review_source_explanations import grammar_review_result
    from verification.generate_national_corpus_shards import _rows
    revision=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
    dirty=bool(subprocess.check_output(['git','-C',str(root),'status','--porcelain','--untracked-files=no'],text=True).strip())
    if dirty and workbenches:
        raise ValueError('selected review requires clean tracked checkout')
    out=dest/'law-review-data';out.mkdir(parents=True,exist_ok=True)
    catalog={}; paths={}; docs={}
    snapshots=load_registered_snapshots(root)
    history=history_registration(root,snapshots)
    manifest=json.loads((root/'corpus/manifest.json').read_text('utf8'))
    part_titles={r['local_file']:r.get('title_zh') for r in manifest['corpora'] if r.get('local_file')}
    def coverage(articles):
        slots=[slot for article in articles for slot in article.get('reviews',{}).values()]
        return dict(sentences=sum(len(p['sentences']) for a in articles for p in a['paragraphs']),
                    unresolvedBlocks=sum('unresolvedText' in p for a in articles for p in a['paragraphs']),
                    emptyArticles=sum(not a['paragraphs'] for a in articles),
                    current=sum('current' in slot for slot in slots), historical=sum('historical' in slot for slot in slots))
    def add(law,title,edition,effective,source_label,digest,articles):
        if (law,edition) in paths or not all(re.fullmatch(r'[A-Za-z0-9_.-]+',v) for v in (law,edition)):
            raise ValueError('duplicate or invalid registered law/edition key')
        key=law+'-'+edition; cov=coverage(articles)
        doc={'law':law,'title':title,'edition':edition,'effective':effective,'source':source_label,
             'sha256':digest,'articles':articles,'reviewCoverage':cov}
        path=out/(key+'.json');path.write_text(dump(doc),encoding='utf8')
        entry=catalog.setdefault(law,{'law':law,'title':title,'versions':[]})
        meta={'edition':edition,'effective':effective,'precision':'date' if len(effective)==10 else 'timestamp',
              'file':path.name,'articles':len(articles),'reviewCoverage':cov}
        entry['versions'].append(meta);paths[(law,edition)]=(path,meta)
    # Existing dedicated historical source adapter; actual registered instrument
    # and title are obtained from the same published archive metadata.
    history_source=resolve_official_articles(history['law'],[],edition=history['edition'],root=root)
    if not history_source.pinned or not history_source.registered_complete_text:
        raise ValueError('unverified historical source registration')
    reconstructed=editions()
    body=body_source_evidence()
    byday={row['edition']:[{'article':'0','label':'序言','printedLabel':'序言','chapter':'序言','paragraphs':row['paragraphs']}] for row in body}
    numbers=sorted(set().union(*(set(numbered_articles(reconstructed.get(y) or source('edition',y)))
                                   for y in sorted({int(day[:4]) for day in byday}))))
    for number in numbers:
        evidence={row['edition']:row for row in article_evidence(number)['editions']}
        for row in sentence_source_evidence(number):
            if not row['present']:continue
            ev=evidence[row['edition']]; loc=ev['location'] or {}
            byday[row['edition']].append({'article':str(number),'label':article_label(number),'printedLabel':f'第{article_number(number)}条','chapter':loc.get('chapter') or '条文',
                                          'section':loc.get('section'),'paragraphs':row['paragraphs'],'numbered_groups':row['numbered_groups']})
    for day,articles in sorted(byday.items()):
        ev=next(x for x in article_evidence(1)['editions'] if x['edition']==day)
        year=int(day[:4]);full=reconstructed.get(year) or source('edition',year)
        add(history['law'],history_source.title_zh,day,day,ev['sources'],hashlib.sha256(full.encode()).hexdigest(),articles)
    # Every other independently registered complete-text source. Only one
    # resolved law is held at a time; its immutable edition file is written
    # immediately. No native syntax tree or semantic packet is generated here.
    for snap in sorted(snapshots,key=lambda x:(x['law'],x['edition'])):
        if snap is history:continue
        if not snap.get('complete_text'):continue
        law=snap['law'];resolved=resolve_official_articles(law,[],edition=snap['edition'],root=root)
        if not resolved.pinned or not resolved.registered_complete_text:
            raise ValueError(f'unverified registered complete source: {law}@{snap["edition"]}')
        counts=Counter(str(a.source_file) for a in resolved.articles.values())
        articles=[]
        for k,a in sorted(resolved.articles.items(),key=lambda item:article_sort_key(item[1].article_no)):
            ps={}
            try:
                for p,n,q in _rows(a):ps.setdefault(p,[]).append(q)
                paragraphs=[{'address':str(p),'sentences':ss} for p,ss in ps.items()]
            except ValueError:
                # This independent printed article does not yet have a verified
                # sentence partition. Preserve its original parser blocks,
                # without labelling list-item fragments as statutory sentences.
                paragraphs=[{'address':str(i+1),'sentences':[],
                             'unresolvedText':p.text+''.join(p.items)}
                            for i,p in enumerate(a.paragraphs)]
            source_file=str(a.source_file);chapter=part_titles.get(source_file) if counts[source_file]>1 and len(counts)>1 else None
            articles.append({'article':str(k),'label':article_label(a.article_no),'printedLabel':a.header_raw,'chapter':chapter or '条文',
                             'paragraphs':paragraphs})
        add(law,resolved.title_zh,resolved.edition,resolved.effective_date,resolved.source_label,snap['sha256'],articles)
    # A current registered packet is accepted only on exact edition, physical
    # address, sentence quotation and source position, then canonical renderer.
    def attach(row, rev, packet, *, diagnostic=False, native=None, norm_provider=None):
        src=row.get('source',{}); key=(src.get('law'),src.get('edition'))
        if key not in paths:return False
        if key not in docs:docs[key]=json.loads(paths[key][0].read_text('utf8'))
        doc=docs[key]
        pos=src.get('position',{}); path=pos.get('path')
        if not doc or pos.get('sha256') != doc['sha256'] or not isinstance(path,list) or len(path) not in (1,2) or pos.get('articleKey') != src.get('articleKey'):return False
        article=next((a for a in doc['articles'] if a['article']==str(src.get('articleKey'))),None)
        if not article:return False
        paragraph=next((p for p in article['paragraphs'] if p['address']==str(path[0])),None)
        n=path[1] if len(path)>1 else 1
        if not paragraph or type(n) is not int or n<1 or n>len(paragraph['sentences']) or paragraph['sentences'][n-1]!=src.get('quotation'):return False
        from review_competition import project_competition
        def context_check(ctx):
            cp=ctx.get("position",{}); pp=cp.get("path")
            if cp.get("sha256")!=doc["sha256"] or not isinstance(pp,list) or len(pp) not in (1,2):
                return False
            if any(type(i) is not int or i<=0 for i in pp):return False
            target=next((a for a in doc["articles"] if a["article"]==str(cp.get("articleKey"))),None)
            target_p=next((q for q in target["paragraphs"] if q["address"]==str(pp[0])),None) if target else None
            n=pp[1] if len(pp)>1 else 1
            return bool(target_p and n<=len(target_p["sentences"]) and target_p["sentences"][n-1]==ctx.get("quotation"))
        project_competition(row,context_check)
        facts=grammar_review_result(row,row.get('grammarReview'),'zh')
        if facts is None:return False
        key=f"{article['article']}-{paragraph['address']}-{n}";file=f"{doc['law']}-{doc['edition']}-{key}-review-{rev[:12]}.json"
        item={'revision':rev,'packet':packet,'nativeRegistry':native,'source':src,'tree':row['tree'],'facts':facts,'current':not diagnostic and rev==revision}
        from review_norm_candidates import validate_norm_rows
        validate_norm_rows([row],norm_provider)
        if norm_provider is not None:
            item["normSourceCandidates"]=row["normSourceCandidates"]
        (out/file).write_text(dump(item),encoding='utf8');reviews=article.setdefault('reviews',{})
        slot=reviews.setdefault(key,{})
        lane='current' if not diagnostic and rev==revision else 'historical'
        if lane in slot:raise ValueError('duplicate review location')
        slot[lane]=file;return True
    for p in workbenches:
        w=json.loads(p.read_text('utf8'))
        if w.get('sourceRef')!=revision:raise ValueError('stale selected workbench')
        packet=w.get('staticSelection');native=w.get('nativeSelection')
        if native is not None:
            if not verified_native or packet is not None or native.get('kind')!='registered-native-registry':
                raise ValueError('native workbench requires exact validated CI bundle custody')
        elif not all(re.fullmatch(r'[0-9a-f]{64}',str((packet or {}).get(k,''))) for k in ('source','artifact')):
            raise ValueError('unapproved selected packet workbench')
        from review_norm_candidates import validate_workbench_norm
        rows=[r for g in w.get('groups',[]) for r in g.get('syntaxRows',[])]
        claimed=w.get("normSelection")
        if claimed is not None and not verified_native:
            raise ValueError("Norm data requires exact validated CI bundle custody")
        actual=rows[0]["source"] if rows else {}
        provider=validate_workbench_norm(root,w,actual.get("law"),actual.get("edition"),claimed)
        for row in rows:
            if not attach(row,revision,packet,native=native,norm_provider=provider):raise ValueError('selected row fails exact source join')
    # Historical audit snapshots explicitly separate from current author evidence.
    for p,rev in historical:
        if not attach(json.loads(p.read_text('utf8')),rev,None,diagnostic=True):raise ValueError('historical row fails source join')
    for key,doc in docs.items():
        path,meta=paths[key];cov=coverage(doc['articles'])
        doc['reviewCoverage']=cov;meta['reviewCoverage']=cov
        path.write_text(dump(doc),encoding='utf8')
    entries=sorted(catalog.values(),key=lambda x:x['law'])
    (out/'index.json').write_text(dump({'schema':1,'revision':revision,'sourceDirty':dirty,'laws':entries}),encoding='utf8')
    return entries

def render_outputs(root, destination=None, *, bundle=None):
    """Use the existing static site build; never invoke Lean or discover raw packets.

    The optional input is the same-HEAD trusted CI data artifact.
    Its manifest, approved packet digest and every independent quotation are checked.
    """
    target=destination or root/'site'
    if bundle is None:
        selected=()
    else:
        from review_site_bundle import validate_bundle
        selected=validate_bundle(root,bundle)
    with tempfile.TemporaryDirectory(prefix='cnlaw-law-review-') as temp:
        stage=Path(temp)
        build(root,stage,selected,verified_native=bundle is not None)
        for file in sorted((stage/'law-review-data').glob('*.json')):
            yield target/'law-review-data'/file.name,file.read_text('utf8')
    if destination is not None:
        for name in ('law-review.html','assets/law-review.js','assets/law-review.css'):
            yield target/name,(root/'site'/name).read_text('utf8')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,default=BASE);p.add_argument('--destination',type=Path,default=BASE/'site');p.add_argument('--workbench',type=Path,action='append',default=[]);p.add_argument('--historical-audit',nargs=2,action='append',default=[]);a=p.parse_args()
    print(dump(build(a.root,a.destination,a.workbench,[(Path(path),rev) for path,rev in a.historical_audit])))
