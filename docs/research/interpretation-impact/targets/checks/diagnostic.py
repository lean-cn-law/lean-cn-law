"""Revealed-only experiment. Does not read answers and does not replace FIRST."""
from itertools import product
from pathlib import Path
import re, json,runpy
p=Path(__file__).resolve().parent
g=runpy.run_path(str(p/'generate.py'))
def original(s):
    return g['decide'](g['parse'](s))[1]

# Compare two rules for an explicit new speech act preceded by a contrast marker.
# Deliberately shallow. Quote boundaries and full procedural history are not parsed.
def proposal(s,all_heads=True):
    left=r'(?:但(?:仍|另|又)?|然而|不过)'
    head=r'(?:不)?' if all_heads else ''
    parts=re.split(left+'(?='+head+'(?:请求|要求|主张|诉请))',s)
    result=set()
    for x in parts:
        d=original(x)
        if d=='unknown':return 'unknown'
        if d=='both':result.update(['pay','exempt'])
        elif d!='none':result.add(d)
    return 'both' if len(result)==2 else next(iter(result),'none')
def make(s,gold):
    return dict(text=s,expected=gold,frozen=original(s),positive_only=proposal(s,False),revised=proposal(s))
def measure(rows):
    return dict(n=len(rows),errors={k:sum(r[k]!=r['expected'] for r in rows) for k in ['frozen','positive_only','revised']},rows=rows)
prior=[make(v['text'],v['expected']) for v in json.loads((p/'audit.json').read_bytes())['posthoc']]
# Cross all operator pairs. Change both source objects and connective.
blocks=[('给付抚养费','返还保证金'),('支付劳务费','赔偿医疗费'),('退还定金','支付利息')]
ops={'请求':'pay','不请求':'none','请求无需':'exempt'}
def union(a,b):
    s={a,b}-{'none'}
    return 'both' if len(s)==2 else next(iter(s),'none')
pairs=[make(a+x+t+b+y,union(ops[a],ops[b])) for (x,y),a,b,t in product(blocks,ops,ops,['但','然而','不过','，但'])]
continuations=[make(a+x+t+y,ops[a]) for (x,y),a,t in product(blocks,ops,['和','及'])]
# Current issue is solely non-money. Historical quote is outside that scope.
quotes=[make('已撤回“不请求'+x+'但请求'+y+'”的原诉请，现仅请求确认合同无效','none') for x,y in blocks]
real=[dict(id=v['id'],frozen=original(v['text']),revised=proposal(v['text'])) for v in json.loads((p/'facts.json').read_bytes())]
print(json.dumps(dict(prior=measure(prior),cross=measure(pairs),coordinated=measure(continuations),
    quoted=measure(quotes),changed_real=[w for w in real if w['frozen']!=w['revised']]),indent=2,ensure_ascii=False,sort_keys=True))
