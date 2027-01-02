"""Independent finite checking / Lean obligation emitter. Inputs are old public calibrations.
Run from this directory. No repo/network access. Never execute Lean supplied as data."""
from pathlib import Path
from itertools import product, combinations
from hashlib import sha256
import json
from collections import Counter

if not __debug__:
    raise SystemExit("assertions required")
def sha(f): return sha256(Path(f).read_bytes()).hexdigest()
def load(f): return json.loads(Path(f).read_bytes())
def put(f,s): Path(f).write_bytes(s.encode())
def rec(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+"\n"

# Build declared fields and a separately written conditional reference.
catalogue = {
    "A":["minorType","actualImpact","majorHarm"],
    "F":["nonCompliant","producer","sellerKnows","harmlessOnly"],
    "F2":["nonCompliant","producer","seller","sellerKnows","harmlessOnly"],
    "W":["workTimeAndPost","path","elapsed","diagnosisLag"]}
models = {"A":"judge","F":"punitiveTriggered","F2":"punitiveTriggered","W":"deemedSuddenIllness"}
tableName={"A":"aRows","F":"(fRows false)","F2":"(fRows true)","W":"wRows"}
def domain(tag):
    if tag=="W":
        for duty in (0,1):
            yield duty,0,0,0
            yield duty,1,0,0
            for d,g in product(range(2879,2883),range(3)):
                yield duty,2,d,g
    else:
        for x in product((0,1),repeat=len(catalogue[tag])):
            if tag!="F2" or x[1]+x[2]==1:
                yield x

def oracle(tag,x):
    if tag=="A":
        small,affected,danger=x
        branch=[danger, int(small and not affected)]
        k=list(x)
    if tag.startswith("F"):
        bad,prod,knows,exc=x[0],x[1],x[-2],x[-1]
        branch=[0,0]
        if bad and not exc:
            if prod: branch[0]=1
            elif knows: branch[1]=1
        k=[bad,prod,knows,exc]
    if tag=="W":
        duty,route,d,g=x
        k=[duty, d+1 if route else 0]
        normalized=[duty,d-g+1 if route else 0]
        branch=[int(duty and route==1),int(duty and route==2 and d-g<=2880)]
        raw=int(duty and route!=0 and d<=2880)
        return k,normalized,raw,int(any(branch)),branch
    return k,k,int(any(branch)),int(any(branch)),branch

def support(x,y):
    return frozenset(i for i,(a,b) in enumerate(zip(x,y,strict=True)) if a!=b)
def subs(n):
    return [t for k in range(n+1) for t in combinations(range(n),k)]
def project(x,s): return tuple(x[i] for i in s)
def witness(z):
    if z==['-']: return None
    assert len(z)==3
    return (tuple(json.loads(z[0])),tuple(json.loads(z[1])),int(z[2]))

R,S,P=({t:{} for t in catalogue} for _ in range(3))
for line in Path('discover.log').read_text().splitlines():
    if line.startswith("'Cross."): continue
    kind,tag,t,*tail=line.split('|')
    if kind=='R':
        x=tuple(json.loads(t))
        assert x not in R[tag]
        rawKey,alignedKey,raw,aligned,goal,basis=map(json.loads,tail)
        assert [rawKey,alignedKey,raw,aligned,basis]==list(oracle(tag,x))
        assert aligned==goal
        R[tag][x]=dict(x=list(x),rawKey=rawKey,alignedKey=alignedKey,raw=raw,aligned=aligned,goal=goal,basis=basis)
    else:
        assert kind in ('S','P')
        group,key=(S[tag],tuple(json.loads(t))) if kind=='S' else (P[tag],t)
        assert key not in group
        group[key]=witness(tail)

def certify(rows,obs,target,actual):
    # Independent order: unordered combinations, distinct admissible rows, no self-pairs.
    edges=[(x,y,len(support(x,y))) for x,y in combinations(rows,2)
           if obs(x)==obs(y) and target(x)!=target(y)]
    assert min(edges,key=lambda pair:pair[2],default=None)==actual
    if actual is None: return None
    x,y,c=actual
    return dict(left=list(x),right=list(y),left_target=target(x),right_target=target(y),
                common_observation=obs(x),distance=c,changed=sorted(support(x,y)))

def status(rows,has_external,cover,w):
    if not has_external: return "external_target_missing"
    if w: return "collision"
    if not cover: return "unknown_coverage"
    if not rows: return "empty_domain"
    return "sufficient_in_scope"

head=load('models.json')[0]['uses'][0]
hand=dict(schema="M4-DISC-1",source=head,external_release=False,
          scope_hash=sha('models.json'),lean_log=sha("discover.log"),groups={})
summary={}
claims=['import Replay','open Cross Discover','namespace Generated']
names=[]
for tag,cols in catalogue.items():
    rs,ss,ps=R[tag],S[tag],P[tag]
    assert list(rs)==list(domain(tag)) and rs
    assert set(ss)==set(subs(len(cols))) and set(ps)=={'raw','aligned','basis'}
    keys=frozenset(range(len(cols)))
    answer=lambda x:rs[x]["goal"]
    # One scan of answer-changing pairs constructs an antichain of minimal losses.
    changes={support(x,y) for x,y in combinations(rs,2) if answer(x)!=answer(y)}
    cuts={d for d in changes if not any(z<d for z in changes)}
    assert frozenset() not in cuts
    group=dict(scope=dict(edition=head,domain=tag,model=models[tag],fields=cols,
                           unit="boolean-and-minutes",coverage="declared_finite_domain",
                           mode="public-calibration",cost="changed-columns"),
               rows=list(rs.values()),minimal_drops=sorted(sorted(d) for d in cuts),probes=[])
    hand["groups"][tag]=group
    totals=Counter()
    for s in subs(len(cols)):
        observation=lambda x:project(x,s)
        w=certify(rs,observation,answer,ss[s])
        assert bool(w)==any(d.isdisjoint(s) for d in cuts)
        # Shared compression. Use a valid representative, not a row with defaulted facts.
        byKey={}
        for x in rs: byKey.setdefault(observation(x),x)
        model={k:rs[x]['aligned'] for k,x in byKey.items()}
        claim={k:answer(x) for k,x in byKey.items()}
        tests=[(observation(x),int(any(rs[byKey[observation(x)]]['basis']))) for x in rs]
        assert model==claim and all(model[k]==y for k,y in tests)
        misses=[x for x in rs if model[observation(x)]!=answer(x)]
        assert bool(w)==bool(misses)
        if w:
            x,y=ss[s][:2]
            assert x in misses or y in misses
        name=tag+'_'+(''.join(map(str,s)) or 'empty')
        names.append(name)
        statement=f"sameOn {tableName[tag]} (observe field {list(s)}) Row.goal"
        if w:
            # Kernel checks each actual pair against the original executable definitions.
            i,j=list(rs).index(x),list(rs).index(y)
            claims += [f"theorem {name} : ¬ {statement} := by",
                       f"  intro h",
                       f"  have e := h ({tableName[tag]}[{i}]'(by decide)) (by decide) ({tableName[tag]}[{j}]'(by decide)) (by decide) (by decide)",
                       "  exact Bool.noConfusion e"]
        else:
            claims += [f"theorem {name} : {statement} := by", "  unfold sameOn", "  decide"]
        group['probes'].append(dict(name=name,kind="fields",subset=list(s),
          status=status(rs,True,True,w),witness=w,external_misses=len(misses),
          shared_internal_checks=len(tests),minimal_loss=keys.difference(s) in cuts))
        totals['queries']+=1
        totals['collisions']+=int(bool(w))
        totals['one_change_search_misses']+=int(bool(w) and w['distance']>1)
        totals['internal_rows']+=len(tests)
        totals['one_field_drop_collisions']+=int(bool(w) and len(s)+1==len(cols))
    for k in ('raw','aligned','basis'):
        key=lambda x:rs[x][k+'Key'] if k!='basis' else rs[x]['aligned']
        goal=lambda x:answer(x) if k!='basis' else rs[x]['basis']
        w=certify(rs,key,goal,ps[k])
        group['probes'].append(dict(name=tag+'_'+k,kind=k,subset=None,
                                     status=status(rs,True,True,w),witness=w))
    summary[tag]=dict(totals,rows=len(rs),raw_mismatches=sum(t['raw']!=t['goal'] for t in rs.values()),
        aligned_mismatches=sum(t['aligned']!=t['goal'] for t in rs.values()),minimal_drops=group['minimal_drops'],
        interface={k:bool(ps[k]) for k in ps})
claims+=['end Generated']+['#print axioms Generated.'+n for n in names]
# Admission controls are deliberately separate from refutations on complete tables.
w=hand['groups']['W']['probes'][-3]['witness']
assert w and status([],True,True,None)=='empty_domain'
assert status([1],True,False,None)=='unknown_coverage'
assert status([1],False,True,None)=='external_target_missing'
assert status([1,2],True,False,w)=='collision'
hand['controls']=['empty_domain','unknown_coverage','external_target_missing','clock_origin_unverified']
put('Generated.lean','\n'.join(claims)+'\n')
put('handoff.json',rec(hand))
put('summary.json',rec(summary))
print(rec(summary))
print('sha256',sha('handoff.json'),sha('Generated.lean'))
