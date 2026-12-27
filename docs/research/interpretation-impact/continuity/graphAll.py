"""Only traverse local proof and definition bodies. Do not inflate edges via types."""
import json
from pathlib import Path
decl={}; typ={}
for row in Path('bodyAll.log').read_text('utf-8').splitlines():
    p,mod,n,thm,refs,t=row.split('|')
    assert p=='EDGE' and n not in decl
    decl[n]=set(filter(None,refs.split(',')))
    typ[n]=set(filter(None,t.split(',')))
index={s.split('\t')[2]:s.split('\t')[0] for s in Path('proofsAll.tsv').read_text('utf-8').splitlines()[1:]}
assert index.keys() <= decl.keys()
def close(src,stop):
    visited=set();leaf=set();front=list(decl[src])
    while front:
        n=front.pop()
        if n in visited or n==src:continue
        visited.add(n)
        if n in index:
            leaf.add(n)
            if stop:continue
        front.extend(decl.get(n,()))
    return leaf
new=['Provenance', 'Window', 'Origin', 'Receipt', 'Bulletin', 'Alignment', 'Trust']
roots=[x for x in index if index[x] in new]
graph={n:sorted(close(n,True)) for n in index}
bodies={n:sorted(close(n,False)|{n}) for n in roots}
for n,links in {
'Origin.endToEnd':['OpenExt.block_iff','Audit46.represent','Fault38.criterion','Trace46.collisionTest','Groups48.union','Supports.propagate','HistoryWindow.supportCertificate','Origin.tight'],
'Provenance.localAgreement':['Trace46.priceOfFault','Provenance.frontier'],
'Trust.localPositive':['Receipt.accept','Provenance.upper','Origin.joint'],
'Trust.localNegative':['Receipt.reject','Trust.lostIff','Origin.joint'],
'Receipt.removable':['Receipt.certificate','HistoryWindow.ambiguity','Supports.cut_iff'],
'Receipt.anchorOne':['Chronicle.anchored'],
'Bulletin.scopedRetention':['Receipt.seen','Bulletin.event'],
'Alignment.deterministic':['Alignment.exact']
}.items():
    assert set(links)<=set(bodies[n]),(n,set(links)-set(bodies[n]))
Path('edgesAll.tsv').write_text('consumer\tuses\tpath\n'+''.join(f"{n}\t{d}\t{'direct' if d in decl[n] else 'folded'}\n" for n in graph for d in graph[n]),'utf-8')
Path('rootsAll.json').write_text(json.dumps(bodies,indent=2,sort_keys=True)+'\n','utf-8')
print('proof usage',len(index),sum(map(len,graph.values())),len(set().union(*bodies.values())))
