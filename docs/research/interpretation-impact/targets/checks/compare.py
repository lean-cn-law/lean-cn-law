"""Post-lock diagnostic suite. No tuning. Independent exhaustive reference without edge cuts."""
from pathlib import Path
import runpy, json
from itertools import product,combinations
from collections import Counter
from hashlib import sha256
if not __debug__: raise SystemExit('assertions required')
def get(f): return json.loads(Path(f).read_bytes())
program=runpy.run_path('detector.py')
solve=program['solve']
evaluate=program['evaluate']
bs=get('boards.json')['boards']
jobs=get('challenge.json')['cases']
first=get('prediction.json')['cases']
assert len(first)==len(jobs)==45
assert sha256(json.dumps(dict(cases=first),sort_keys=True,separators=(',',':')).encode()).hexdigest()=='9b7f7a2911e33d9373229aeda4463b474cd71e39e879c7488612f6b016172fa9'
# Independent witness and restore calculation by partition tables, no support reduction.
def measure(rows,c):
    keys=c['view']
    claims=c['claims']
    def different(i,j):return rows[i]['y']!=rows[j]['y']
    def changes(i,j):
        return sum(a!=b for a,b in zip(rows[i]['x'],rows[j]['x'],strict=True))
    ans=min(((changes(i,j),i,j) for i in range(len(rows)) for j in range(i+1,len(rows))
             if keys[i]==keys[j] and different(i,j)),default=None)
    def works(add):
        known={}
        for idx,r in enumerate(rows):
            k=(keys[idx],*(r['x'][i] for i in add))
            if known.setdefault(k,r['y'])!=r['y']: return False
        return True
    dist=len(rows[0]['x'])
    rs=[list(add) for n in range(dist+1) for add in combinations(range(dist),n) if works(add)]
    agree=[len(set(map(tuple,t)))==1 for t in claims]
    return dict(id=c['id'],pair=list(ans[1:]) if ans else None,distance=ans[0] if ans else None,
                shared=[i for i,a in enumerate(agree) if a and claims[i][0]!=rows[i]['y']],
                split=[i for i,a in enumerate(agree) if not a],
                repairs=[s for s in rs if len(s)==len(rs[0])])
# Compare the actual upstream function outputs with the already locked boards.
app={'C':[],'L':[]}
for line in Path('application.log').read_text().splitlines():
    if line.startswith("'CheckX."):continue
    k,x,y=line.split('|')
    app[k].append(dict(x=json.loads(x),y=json.loads(y)))
for k,v in app.items(): assert v==bs[k]
lean=[json.loads(line) for line in Path('evaluate.log').read_text().splitlines()]
# No code or branch condition above the frozen predictor sees a mutation kind.
counts=Counter()
for case,ref,trial in zip(jobs,first,lean,strict=True):
    rows=bs[case['board']]
    assert ref==measure(rows,case)
    trial['repairs'].sort()
    assert ref==trial
    counts['match']+=1
    counts['with_gap']+=int(ref['distance'] is not None)
    counts['multiple']+=int(len(ref['repairs'])>1)
    counts['sufficient_but_wrong']+=int(ref['distance'] is None and bool(ref['shared']))
    counts['shared']+=len(ref['shared']);counts['split']+=len(ref['split'])
    counts['rows']+=len(rows)
    # No dependence on original row order, column position, label, ID, or view code.
    for turn in (1,2,3):
        n,w=len(rows),len(rows[0]['x'])
        perm=list(range(n))
        order=list(range(w))
        if turn in (1,3): perm=perm[::-1]
        if turn in (2,3): order=order[1:]+order[:1] if turn==2 else order[::-1]
        def revalue(y):return [13]+[7*j+3 for j in reversed(y)] if turn in (2,3) else y
        newrows=[dict(x=[11*rows[i]['x'][j]+j for j in order],y=revalue(rows[i]['y'])) for i in perm]
        newcase=dict(id='relabel',view=[23*case['view'][i]+4 for i in perm],
                     claims=[[revalue(a) for a in reversed(case['claims'][i])] for i in perm])
        result=solve(newrows,newcase)
        assert result==measure(newrows,newcase)
        assert result['distance']==ref['distance']
        assert sorted(sorted(order[j] for j in z) for z in result['repairs'])==ref['repairs']
        for field in ('shared','split'):
            assert sorted(perm[i] for i in result[field])==ref[field]
        counts['transforms']+=1
# Exhaust all unlabeled partitions on five records, including constant and injective.
def partitions(seq,n):
    if len(seq)==n: yield seq
    else:
        for i in range(max(seq)+2):
            yield from partitions(seq+[i],n)
P=list(partitions([0],5))
assert len(P)==52
stress=Counter()
for layout in ([[0],[1],[2],[3],[4]],
               [[0,0,0],[0,1,1],[1,0,1],[1,1,0],[2,2,2]],
               [[0,0,0,0],[0,1,0,1],[1,0,1,0],[1,1,1,1],[2,2,2,2]]):
    for ob,t in product(P,repeat=2):
        rs=[dict(x=x,y=[j]) for x,j in zip(layout,t)]
        c=dict(id='test',view=ob,claims=[[[j]]*3 for j in t])
        found=solve(rs,c)
        assert found==measure(rs,c)
        stress['total']+=1
        stress['gaps']+=int(found['distance'] is not None)
        stress['tied']+=int(len(found['repairs'])>1)
        stress['empty_repair']+=int(found['repairs']==[[]])
# Every possible truth-table across three binary reports and an independent truth.
for t,a,b,c in product(range(2),repeat=4):
    x=solve([dict(x=[0],y=[t])],dict(id='solo',view=[0],claims=[[[a],[b],[c]]]))
    assert bool(x['shared'])==(len({a,b,c})==1 and a!=t)
    assert bool(x['split'])==(len({a,b,c})>1)
    stress['report_patterns']+=1
rows=[dict(x=[1],y=[0])]
normal=dict(id='ok',view=[1],claims=[[[1],[1],[1]]])
bad=[]
for inputs,probe,expect in [
    ([],normal,'empty'),([{'x':[1]}],normal,'missing target'),([dict(x=[],y=[0])],normal,'missing input'),
    ([dict(x=[False],y=[0])],normal,'shape'),([dict(x=[-1],y=[0])],normal,'shape'),
    (rows*2,normal,'duplicate'),(rows,dict(normal,view=[]),'coverage'),
    (rows,dict(normal,claims=[[[0],[0]]]),'claims'),(rows,dict(normal,claims=[[[1],[0],[False]]]),'claims')]:
    try:solve(inputs,probe)
    except ValueError as ex:assert str(ex)==expect;bad.append(expect)
    else: raise AssertionError('not rejected')
for specs,expect in [([],'no cases'),([dict(normal,board='other')],'foreign board'),([dict(normal,board='one')]*2,'id')]:
    try:evaluate({'one':rows},specs)
    except ValueError as ex:assert str(ex)==expect;bad.append(expect)
    else: raise AssertionError('not rejected')
# Shrinking all files coherently is not a shape error. A separately frozen board is required.
full=[{'x':[0],'y':[0]},{'x':[1],'y':[1]}]
partial=full[:1]
assert solve(full,dict(normal,view=[1,1],claims=normal['claims']*2))['distance']==1
assert solve(partial,normal)['distance'] is None
print(json.dumps(dict(locked=counts,public_model_rows={k:len(v) for k,v in app.items()},
     stress=stress,negative=bad,coherent_row_deletion='shape_only_misses'),indent=2,sort_keys=True))
