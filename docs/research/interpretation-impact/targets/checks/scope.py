"""Independent recount after reveal. Changes here never affect FIRST."""
from pathlib import Path
from itertools import product
import sys,json,runpy
P=Path(__file__).resolve().parent
load=lambda f:json.loads((P/f).read_bytes())
read=lambda f:(P/f).read_text('utf8')
import csv
with (P/'cases.tsv').open(encoding='utf8') as f:
    labels=list(csv.DictReader(f,delimiter='\t'))
gold={r['id']:r for r in labels}
facts=load('facts.json')
pr=load('prediction.json')
ids=[x['id'] for x in pr]
assert ids==[x['id'] for x in facts] and set(ids)==set(gold) and len(ids)==len(gold)==len(labels)==12
gen=runpy.run_path(str(P/'generate.py'))
assert pr==gen['main'](facts,runpy.run_path(str(P/'legacy.py'))['screen'])
for row in pr:
    for k in ('ask','direction','handled'):
        assert gold[row['id']]['prediction_'+k]==row[k]
def expected_frame(x):
    return ' '.join([x['id']]+[str(int(v['off']))+str(int(v['exempt'])) for v in x['targets'] if v['kind']=='money'])
assert read('frames.tsv').splitlines()==list(map(expected_frame,pr))
for w,x in zip(facts,pr):
    for t in x['targets']:
        assert t['at']>=0 and w['text'].startswith(t['span'],t['at'])
def metric(task,method,rows):
    pairs=[(gold[w['id']][task],w.get(method,method)) for w in rows]
    cats=['yes','no'] if task!='direction' else ['pay','exempt','both','none']
    m={x:{y:pairs.count((x,y)) for y in cats+['unknown']} for x in cats+['unknown']}
    assert sum(sum(row.values()) for row in m.values())==len(rows)
    return dict(correct=sum(m[x][x] for x in cats),known=sum(x!='unknown' for x,y in pairs),matrix=m)
scores={}
for task,methods in load('score.json').items():
    for method,expected in methods.items():
        s=metric(task,method,pr)
        assert [s['correct'],s['known'],s['matrix']]==expected,(task,method)
        if task==method:scores[task]=[s['correct'],s['known']]
# Independent semantics of the 4-operator sequence, no iteration of the Lean update.
ops=list('KOIH')
expected=['none' if 'H' in w or w.count('O')%2 else 'exempt' if w.count('I')%2 else 'pay'
    for k in range(5) for w in product(ops,repeat=k)]
log=read('scope.log').splitlines()
assert [l[4:] for l in log if l.startswith('seq ')]==expected
assert [l[5:] for l in log if l.startswith('case ')]==[x['id']+' '+x['direction'] for x in pr]
# Small independent grammar. Enumerate unary and conjunction associations from character offsets.
from functools import lru_cache
@lru_cache(None)
def analyses(s):
    out=[]
    for a in ('支付工资','返还押金','返还物品'):
        if s==a:out.append([] if a=='返还物品' else [(a,False,False,False)])
    for head in ('请求','不请求','无需','曾'):
        if s.startswith(head):
            for r in analyses(s[len(head):]):
                out.append([(o,off^(head=='不请求'),inv^(head=='无需'),old or head=='曾') for o,off,inv,old in r])
    if s.endswith('除外'):
        for r in analyses(s[:-2]):out.append([(o,not off,inv,old) for o,off,inv,old in r])
    for i,c in enumerate(s):
        if c=='和':out.extend(x+y for x in analyses(s[:i]) for y in analyses(s[i+1:]))
    return out
def mark(bits):
    return {frozenset():'-',frozenset([True]):'1',frozenset([False]):'0',frozenset([True,False]):'?'}[frozenset(bits)]
raw=[]
for l in log:
    if not l.startswith('raw '):continue
    _,s,n,flags=l.split()
    rs=[[(o,inv) for o,off,inv,old in r if not off and not old] for r in analyses(s)]
    m=''.join(mark(any(test(o,b) for o,b in r) for r in rs) for test in
       (lambda o,b:True,lambda o,b:o=='支付工资',lambda o,b:o=='返还押金',lambda o,b:b))
    assert m==flags and len(rs)==int(n),s
    raw.append(dict(text=s,readings=rs,flags=m))
assert len(raw)==12 and len(log)==len(raw)+len(expected)+len(pr)
def call(s):
    tr=gen['parse'](s)
    return gen['decide'](tr),gen['decide'](tr,True),tr
# Only score the add-on in the prior archived task. A monetary lead clause can be present.
reg=[]
for w in load('regression.json'):
    x=w['text']
    _,_,t=call(x)
    seg=x.split('，')
    acts=[v for v in t['targets'] if v['at']>0]
    result='unknown' if t['unclear'] else ('yes' if any(not v['off'] for v in acts) else 'no')
    reg.append({'text':x,'expected':w['scope'],'old':w['predicted'],'now':result,'positions':len(acts)})
# Controlled post-hoc template perturbations. No training. Count failures separately.
stress=[]
for a,b in [('支付工资','支付违约金'),('赔偿损失','支付医疗费'),('退还货款','返还押金')]:
    for s,label in [('请求'+a,'pay'),('不请求'+a,'none'),('请求无需'+a,'exempt'),
        ('不请求无需'+a,'none'),('不请求'+a+'，但请求'+b,'pay'),
        ('不请求'+a+'但请求'+b,'pay'),('请求无需'+a+'，但请求'+b,'both'),
        ('请求无需'+a+'但请求'+b,'both'),('请求'+a+'，不另请求'+b,'pay')]:
        u,v,_=call(s)
        stress.append({'text':s,'expected':label,'frozen':u[1],'flat':v[1]})
# Independent truth is supplied only for the synthetic typed object, not inferred from a verb.
objects=[]
for item,kind in [('货款','money'),('押金','money'),('样品','thing'),('原件','thing'),('某项费用','money'),('某标的','unknown')]:
    s='请求返还'+item
    objects.append(dict(text=s,kind=kind,typed={'money':'yes','thing':'no','unknown':'unknown'}[kind],frozen=call(s)[0][0]))
print(json.dumps(dict(scores=scores,cases=len(pr),pages=len(set(x['url'] for x in gold.values())),chains=len(expected),
    dedup=len({x['text'] for x in facts}),controlled=raw,regression=reg,posthoc=stress,object_control=objects,
    regression_errors={k:sum(r[k]!=r['expected'] for r in reg) for k in ['old','now']},
    stress_errors={k:sum(r[k]!=r['expected'] for r in stress) for k in ['flat','frozen']}),ensure_ascii=False,indent=2,sort_keys=True))
