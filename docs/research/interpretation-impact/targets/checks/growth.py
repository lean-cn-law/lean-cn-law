"""Post-score leave-one-row-out stress test. Never changes the first result.
Compare all frozen detector solutions to a separate edge-wise check on reintroduction."""
from collections import Counter
import json,itertools,runpy
from pathlib import Path
if not __debug__: raise SystemExit('assertions required')
def get(f): return json.loads(Path(f).read_bytes())
solve=runpy.run_path('detector.py')['solve']
boards=get('boards.json')['boards']
jobs=get('challenge.json')['cases']
pred=get('prediction.json')['cases']
def rowset(arr):return {tuple(t) for t in arr}
summary={k:Counter() for k in boards}
detail=[]
for task,answer in zip(jobs,pred,strict=True):
    tag=task['board']; rows=boards[tag]; report=summary[tag]
    vs=task['view']
    full=rowset(answer['repairs'])
    n=len(rows)
    def contrast(i,j,s):
        return vs[i]==vs[j] and rows[i]['y']!=rows[j]['y'] and all(rows[i]['x'][k]==rows[j]['x'][k] for k in s)
    for i in range(n):
        partial=dict(task,view=vs[:i]+vs[i+1:],claims=task['claims'][:i]+task['claims'][i+1:])
        before=solve(rows[:i]+rows[i+1:],partial)
        old=rowset(before['repairs'])
        rejected={}
        for s in sorted(old):
            j=next((j for j in range(n) if contrast(i,j,s)),None)
            if j is not None: rejected[s]=j
        survived=old-set(rejected)
        assert survived==(old & full)
        old_k=len(before['repairs'][0]);new_k=len(answer['repairs'][0])
        assert old_k<=new_k
        assert (old_k==new_k)==bool(survived)
        if survived: assert survived==full
        if before['distance'] is not None: assert answer['distance']<=before['distance']
        state='cost_up' if not survived else ('ties_pruned' if rejected else 'stable')
        report['trials']+=1;report[state]+=1
        report['lost_detection']+=int(before['distance'] is None and answer['distance'] is not None)
        report['min_pair_cost_drops']+=int(before['distance'] is not None and answer['distance']<before['distance'])
        report['old_plans']+=len(old);report['invalid_plans']+=len(rejected)
        if rejected:
            detail.append(dict(id=task['id'],board=tag,omitted=i,
                        state=state,before=old_k,after=new_k,kept=sorted(survived),
                        rejected=[dict(cols=s,other=j) for s,j in rejected.items()]))
total=sum(summary.values(),Counter())
assert total['trials']==2385 and total['stable']+len(detail)==total['trials']
print(json.dumps(dict(total=total,boards=summary,failures=detail),sort_keys=True,separators=(',',':')))
