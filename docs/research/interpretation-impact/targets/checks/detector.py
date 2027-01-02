"""Generic finite observation audit. No target, domain or challenge-specific logic."""
from itertools import combinations
import json,sys
from pathlib import Path
def check(ok,reason):
    if not ok: raise ValueError(reason)
def nat(x): return type(x) is int and x>=0
def vec(v,n): return isinstance(v,list) and len(v)==n and n>0 and all(map(nat,v))
def solve(rows,case):
    check(isinstance(rows,list) and rows,'empty')
    check(all(isinstance(r,dict) and isinstance(r.get('y'),list) and r['y'] for r in rows),'missing target')
    check(all(isinstance(r.get('x'),list) and r['x'] for r in rows),'missing input')
    n,d=len(rows[0]['x']),len(rows[0]['y'])
    x,y=[r['x'] for r in rows],[r['y'] for r in rows]
    check(all(vec(t,n) for t in x) and all(vec(t,d) for t in y),'shape')
    check(len(set(map(tuple,x)))==len(rows),'duplicate')
    view,outputs=case['view'],case['claims']
    check(vec(view,len(rows)) and type(outputs) is list and len(outputs)==len(rows),'coverage')
    check(all(type(t) is list and len(t)==3 and all(vec(z,d) for z in t) for t in outputs),'claims')
    split=[]; shared=[]; bins={}
    for i,((a,b,c),v) in enumerate(zip(outputs,view,strict=True)):
        if not a==b==c: split.append(i)
        elif a!=y[i]: shared.append(i)
        bins.setdefault(v,[]).append(i)
    smallest=None
    # Retain only inclusion-minimal supports. Ties are settled on the complete list.
    cuts=set()
    for block in bins.values():
        for i,j in combinations(block,2):
            if y[i]==y[j]: continue
            diff=frozenset(k for k in range(n) if x[i][k]!=x[j][k])
            score=(len(diff),i,j)
            if smallest is None or score<smallest: smallest=score
            if not any(t<=diff for t in cuts):
                cuts={t for t in cuts if not diff<t}
                cuts.add(diff)
    for sz in range(n+1):
        repair=[list(s) for s in combinations(range(n),sz) if all(not e.isdisjoint(s) for e in cuts)]
        if repair: break
    check(repair,'unidentifiable')
    return dict(id=case['id'],pair=list(smallest[1:]) if smallest else None,
                distance=smallest[0] if smallest else None,shared=shared,split=split,repairs=repair)
def evaluate(boards,cases):
    check(type(cases) is list and len(cases)>0,'no cases')
    ids=set(); result=[]
    for c in cases:
        tag=c['id']
        check(isinstance(tag,str) and tag and tag.isascii() and tag not in ids,'id')
        ids.add(tag)
        check(c['board'] in boards,'foreign board')
        result.append(solve(boards[c['board']],c))
    return {'cases':result}
if __name__=='__main__':
    b,c=(json.loads(Path(f).read_bytes()) for f in sys.argv[1:])
    print(json.dumps(evaluate(b['boards'],c['cases']),separators=(',',':')))
