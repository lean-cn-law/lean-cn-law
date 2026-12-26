"""Check equal-cost reachability separately from the answer table."""
import json
from itertools import combinations
from collections import Counter
from pathlib import Path

def forest(n, edges):
    rep=list(range(n))
    out=[]
    # Stable tie breaks are source row indices. No answers read here.
    for cost,u,v in sorted(edges):
        a,b=rep[u],rep[v]
        if a!=b:
            rep=[a if k==b else k for k in rep]
            out.append((cost,u,v))
    return out

def cover(sample,edges):
    # Independent graph walk: endpoints must already connect at their own cost.
    assert set(sample)<=set(edges)
    for bound,u,v in edges:
        visited={u}
        todo=[u]
        while todo:
            x=todo.pop()
            for cost,i,j in sample:
                if cost<=bound and x in (i,j):
                    y=j if i==x else i
                    if y not in visited:
                        visited.add(y)
                        todo.append(y)
        if v not in visited: return False
    return True

def minimum(edges,values):
    return min((c for c,u,v in edges if values[u]!=values[v]),default=None)

def check():
    hand=json.loads(Path('handoff.json').read_bytes())
    out=dict(tests={},counts={})
    totals=Counter()
    for name,group in hand['groups'].items():
        rows=group['rows']
        assert len({tuple(r['x']) for r in rows})==len(rows)>0
        counts=Counter()
        for test in group['probes']:
            if test['kind']!='fields': continue
            s=test['subset']
            xs=[tuple(r['x']) for r in rows]
            keys=[tuple(x[j] for j in s) for x in xs]
            edges=[(sum(a!=b for a,b in zip(xs[i],xs[j],strict=True)),i,j)
                for i,j in combinations(range(len(rows)),2) if keys[i]==keys[j]]
            sample=forest(len(rows),edges)
            assert len(sample)==len(rows)-len(set(keys))
            assert cover(sample, edges)
            values=[r['goal'] for r in rows]
            m=minimum(edges,values)
            assert m==minimum(sample,values)
            assert m==(test['witness']['distance'] if test['witness'] else None)
            assert (m is None)==(test['status']=='sufficient_in_scope')
            counts.update(queries=1,full=len(edges),reduced=len(sample),
                          missed_by_distance_one=int(m is not None and m>1))
            out['tests'][test['name']]=[len(edges),len(sample),m]
        totals.update(counts)
        out['counts'][name]=dict(counts)
    # Negative control: ordinary connectedness preserves detection but loses minimum.
    sample=[(1,0,1),(2,1,2)]
    full=sample+[(1,0,2)]
    assert not cover(sample,full) and cover([(1,i,j) for _,i,j in sample],[(1,i,j) for _,i,j in full])
    assert [minimum(E,[0,0,1]) for E in [sample,full]]==[2,1]
    out['counts']['total']=dict(totals)
    assert len(out['tests'])==totals['queries']==72
    return out
print(json.dumps(check(),sort_keys=True,indent=2))
