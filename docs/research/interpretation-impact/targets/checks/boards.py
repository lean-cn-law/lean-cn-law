"""Public calibration boards. Frozen before the engineering transformations."""
from itertools import product,combinations_with_replacement
import json
from pathlib import Path
if not __debug__: raise SystemExit('assertions required')
def terms(t):
    s=sum(t)
    return [max(t),min(s,(300 if s>=420 else 240))]
def request(t):
    has=any(t[:4])
    return [int(not has and t[4]),int(has and t[5] and t[6])]
def build():
    termsSet=(6,59,60,119,120,121,179,180)
    c=[{'x':list(t),'y':terms(t)} for t in combinations_with_replacement(termsSet,3)]
    l=[{'x':list(t),'y':request(t)} for t in product((0,1),repeat=7)
       if t[4]+t[5]<=1 and (any(t[:4]) or not t[6])]
    assert {419,420,421}<=set(sum(r['x']) for r in c)
    assert (len(c),len(l))==(120,93)
    boards={'C':c,'L':l}
    frozen=Path('handoff.json').read_bytes()
    for k in ('A','F2','W'):
        boards[k]=[{'x':r['x'],'y':[r['goal']]} for r in json.loads(frozen)['groups'][k]['rows']]
    return {'boards':boards}
if __name__=='__main__': print(json.dumps(build(),separators=(',',':')))
