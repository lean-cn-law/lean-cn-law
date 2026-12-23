"""Independent finite oracle. Enumerate total functions, not intersections.
The Lean output uses three bits per evidence row. Conflict masks use a bit per row.
Also test changing order, all independent answer permutations, and incomplete catalogues.
"""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
import json,sys,runpy
P=Path(__file__).parent
partitions=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
ids=range(3)
def choices(m):
    return [tuple(a for a in ids if m>>(3*x+a)&1) for x in ids]
def test(ks,rows):
    count=good=0
    for v in product(*rows):
        count+=1
        good+=all(v[i]==v[j] for i,j in combinations(ids,2) if ks[i]==ks[j])
    return ('inconsistent' if count==0 else 'forced' if good==0 else
            'safe' if count==good else 'mixed'),count,good
def all_minima(keys,rows,k):
    pool=[i for i in ids if keys[i]==k]
    for sz in range(1,len(pool)+1):
        dead=[]
        for xs in combinations(pool,sz):
            if not any(len(set(vals))==1 for vals in product(*(rows[x] for x in xs))):
                dead.append(sum(1<<i for i in xs))
        if dead:return dead
    return [0]
def encode(rows):
    return sum(1<<(3*i+a) for i in ids for a in rows[i])
def normalize(ks):
    distinct=list(dict.fromkeys(ks))
    return tuple(distinct.index(x) for x in ks)
def posthoc():
    screen=runpy.run_path(str(P/'legacy.py'))['screen']
    by={'F':('确认是否应承担惩罚性赔偿责任','退还货款'),
        'L':('确认竞业限制条款不生效','支付违约金'),
        'W':('确认工伤','撤销行政决定')}
    samples=[]
    for d,(base,extra) in by.items():
        for suffix,expected in [('', 'no'),('，并请求'+extra,'yes'),
          ('，不另请求'+extra,'no'),('，其他请求未披露','unknown')]:
            s=base+suffix
            result,flags=screen(d,s)
            samples.append(dict(domain=d,text=s,scope=expected,predicted=result,signals=flags,
                                 correct=result==expected))
    return samples
def main():
    lines=(P/'coverage.log').read_text('utf8').splitlines()
    assert lines.pop(0)=='empty-test empty'
    out={}
    for line in lines:
        j,m,t,*mask=line.split()
        assert len(mask)==3 and (int(j),int(m)) not in out
        out[int(j),int(m)]=t,list(map(int,mask))
    assert len(out)==2560
    total=Counter();tot=good=hard=0; rowchecks=keychecks=0
    examples={};patterns=Counter();shrink=Counter();alias=Counter()
    for j,ks in enumerate(partitions):
        for m in range(512):
            rows=choices(m)
            label,n,ok=test(ks,rows)
            tot+=n;good+=ok;total[label]+=1
            tag,mask=out[j,m]
            assert tag==label,(j,m)
            for i in ids:
                assert mask[i] in all_minima(ks,rows,i),(ks,rows,i,mask)
            if label=='forced':
                size=min(z.bit_count() for z in mask if z)
                patterns[size]+=1
                if size>2:
                    hard+=1
                    examples.setdefault('only_group',dict(keys=ks,allowed=rows,core=mask))
            for perm in permutations(ids):
                ma=encode([tuple(perm[a] for a in g) for g in rows])
                assert out[j,ma][0]==label
                keychecks+=1
                j1=partitions.index(normalize(tuple(ks[a] for a in perm)))
                mr=encode([rows[a] for a in perm])
                assert out[j1,mr][0]==label
                rowchecks+=1
            # One possible value suppressed in all rows. Keep only satisfiable partial data.
            for a in ids:
                sm=[[u for u in g if u!=a] for g in rows]
                if not all(sm):continue
                t,_,_=test(ks,sm);shrink[label+'->'+t]+=1
                if t!=label:examples.setdefault(label+'->'+t,dict(keys=ks,allowed=rows,removed=a))
            if n:
                # Coarsen EXTERNAL answers by identifying two labels; do not corrupt the key.
                for a,b in combinations(ids,2):
                    co=[sorted({a if z==b else z for z in g}) for g in rows]
                    t,_,_=test(ks,co)
                    alias[label+'->'+t]+=1
    # Correlated alternatives, two rows, binary labels, one shared key.
    # Group by unary projections and retain the ambiguity of each marginal observation.
    forms=list(product((0,1),repeat=2));families={}
    for m in range(1,16):
        h=[v for i,v in enumerate(forms) if m>>i&1]
        q=tuple(tuple(sorted({v[i] for v in h})) for i in (0,1))
        n=sum(x==y for x,y in h)
        t='safe' if n==len(h) else 'mixed' if n else 'forced'
        families.setdefault(str(q),Counter())[t]+=1
    tests=posthoc()
    return dict(boards=len(lines),labels=total,completions=tot,sufficient_completions=good,
        minimum_cores=patterns,forced_not_pairwise=hard,masks_checked=3*len(lines),
        row_permutations=rowchecks,answer_permutations=keychecks,
        suppress_one_answer=shrink,combine_two_answers=alias,examples=examples,
        correlated=families,posthoc_scope_correct=sum(r['correct'] for r in tests),
        posthoc_scope_only=tests)
if __name__=='__main__':print(json.dumps(main(),indent=2,ensure_ascii=False,sort_keys=True))
