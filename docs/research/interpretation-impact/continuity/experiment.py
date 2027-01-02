"""Finite differential tests with explicit completions; no source-specific thresholds."""
from pathlib import Path
import itertools as it,json,collections

def sub(m):
    i=m
    while True:
        yield i
        if i==0:break
        i=(i-1)&m
def provenance():
    edges=[(0,1),(1,0),(2,3),(3,2)]+list(it.product([0,1],[2,3]))
    allcases=collections.Counter()
    common={}
    for m in range(256):
        live=[e for i,e in enumerate(edges) if m&(1<<i)]
        def direct(start):
            stack=[(start,{start})];hit=set()
            while stack:
                x,path=stack.pop()
                hit.add(x)
                stack.extend((v,path|{v}) for u,v in live if x==u and v not in path)
            return hit
        closed=[{i for i in range(4) if j>>i&1} for j in range(16)]
        closed=[s for s in closed if all(y in s for x,y in live if x in s)]
        for x in range(4):
            assert direct(x)==set.intersection(*(s for s in closed if x in s))
        common[m]=bool(direct(0)&direct(1)&{2,3})
    n=0
    for hi in range(256):
        for lo in sub(hi):
            outcomes=[common[lo|x] for x in sub(hi^lo)]
            n+=len(outcomes)
            assert all(outcomes)==common[lo] and any(outcomes)==common[hi]
            allcases['tied' if all(outcomes) else 'possible' if any(outcomes) else 'apart']+=1
    assert n==4**8 and sum(allcases.values())==3**8
    return dict(graphs=256,checks=n,ranges=allcases)
def histories():
    paths=list(range(1,8))
    counts=collections.Counter(); by_size=collections.Counter()
    n=0;deletions=0;removable=0
    for tag in range(1,128):
        f=[z for i,z in enumerate(paths) if tag>>i&1]
        def ok(dead):return any(not (m&dead) for m in f)
        def brute(ss,dd):return {ok(r) for r in range(8) if r&ss==dd}
        def sufficient(ss,dd):
            return any((m&(ss^dd))==m for m in f) or all(m&dd for m in f)
        for seen in range(8):
            for dead in sub(seen):
                resp=brute(seen,dead)
                n+=2**(3-seen.bit_count())
                assert bool(sufficient(seen,dead))==(len(resp)==1)
                assert resp=={ok(dead),ok((7^seen)|dead)}
                counts['keep' if resp=={True} else 'lost' if resp=={False} else 'open']+=1
                for bit in (1,2,4):
                    if seen&bit:
                        s=seen^bit; d=dead&s;deletions+=1
                        assert sufficient(s,d)==(len(brute(s,d))==1)
                        if sufficient(s,d):removable+=1
        for dead in range(8):
            sizes=[s.bit_count() for s in range(8) if sufficient(s,s&dead)]
            assert min(sizes)==min(s.bit_count() for s in range(8) if brute(s,s&dead)=={ok(dead)})
            by_size[min(sizes)]+=1
    assert n==127*4**3 and sum(counts.values())==127*27
    return dict(support_families=127,partial=counts,complete_assignments=n,
                deletions=deletions,determined_after_deletion=removable,minimum_by_observation_count=by_size)
def joint():
    # 3 contrasting report positions, 3 origin groups, one group fault, one old root per position.
    # A missing original support, or any dependency on a corrupted group, lets the position vary freely.
    masks=lambda x:[0,x&7,x>>3&7,x>>6&7]
    def messages(attack,world):return {world^v for m in attack for v in sub(m)}
    reports={g:(messages(masks(g),0),messages(masks(g),7)) for g in range(512)}
    def safe(c,d):return not any((x|y)==7 for x in c for y in d)
    def upper(g,loss=0):return [loss|x for x in masks(g)]
    checks=0;valid=0;both=0;combos=0;hist_total=0
    for hi in range(512):
        for lo in sub(hi):
            l=set();r=set()
            for t in sub(hi^lo):
                a,b=reports[lo|t];l|=a;r|=b;checks+=1
            assert l.isdisjoint(r)==safe(masks(hi),masks(hi))
            valid+=l.isdisjoint(r)
            # All 27 history windows jointly with every source envelope.
            for seen in range(8):
                for dead in sub(seen):
                    p=set();q=set()
                    for d in range(8):
                        if d&seen==dead:
                            p.update(x^v for v in sub(d) for x in l)
                            q.update(x^v for v in sub(d) for x in r)
                            hist_total+=1
                    cap=upper(hi,dead|(7^seen))
                    assert p.isdisjoint(q)==safe(cap,cap)
                    both+=p.isdisjoint(q);combos+=1
    assert checks==4**9 and combos==3**12
    # Correlated alternatives, allowed graphs need not contain their union.
    # Each graph alone works. A shared observed message is possible across graphs.
    assert all(safe(masks(i),masks(i)) for i in [3,4]) and not safe(masks(3),masks(4))
    cross=sorted(reports[3][0]&reports[4][1]);assert cross==[3]
    assert all(safe(masks(i),masks(j)) for i in [1,2,4] for j in [1,2,4]) and not safe(masks(7),masks(7))
    return dict(graphs=512,windows=3**9,completions=checks,safe_windows=valid,graph_and_history=combos,
                safe_joint=both,window_death_sets=hist_total,cross_world_message_lsb_first='110',upper_unattainable=[1,2,4])
def alignment():
    E=set(it.product(range(3),repeat=2))
    def projections(p):return {a for a,b in p},{b for a,b in p}
    yes=0;n=0;broken=collections.Counter()
    for cap in range(512):
        tab={m:{v for i,v in enumerate(sorted(E)) if (m>>i)&1} for m in sub(cap)}
        cls=collections.Counter(tuple(map(frozenset,projections(p))) for p in tab.values())
        for p in tab.values():
            a,b=projections(p)
            no_extra=(tab[cap]&set(it.product(a,b)))==p
            forced=all(sum(x==i for i,j in p)==1 or sum(y==j for i,j in p)==1 for x,y in p)
            unique=cls[frozenset(a),frozenset(b)]==1
            assert unique==(no_extra and forced)
            n+=1;yes+=unique
            if not unique:broken[f'extra={int(not no_extra)},deletable={int(not forced)}']+=1
    assert n==3**9
    return dict(pairs=n,unique=yes,not_unique=broken)
if __name__=='__main__':
    data={}
    for f in (provenance,histories,joint,alignment):
        data[f.__name__]=f();print(f.__name__,data[f.__name__],flush=True)
    Path('results.json').write_text(json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n','utf8')
