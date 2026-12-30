"""Read-only current-run artifact receipts; required jobs remain independent."""
import json,os,re,subprocess as sp,sys,time
from pathlib import Path
PHASES=('producer','left','right')
PAT=re.compile(r'(?m)^.*?\bPARTITION_PACKET (producer|left|right) ([0-9]+) ([a-f0-9]{64})\s*$')
def collect(jobs,logs,run,head):
    selected={}
    for phase in PHASES:
        rows=[j for j in jobs if j['name']==f'Real law partition build ({phase})']
        if len(rows)!=1:return None
        job=rows[0]
        if job['run_id']!=int(run) or job['head_sha']!=head:raise ValueError('job provenance mismatch')
        if job['status']!='completed':return None
        if job['conclusion']!='success':raise ValueError('partition job not successful: '+phase)
        matches=PAT.findall(logs(job['id']))
        if len(matches)!=1 or matches[0][0]!=phase:raise ValueError('ambiguous or missing actual artifact log receipt')
        selected[phase]=matches[0][1:]
    return selected
def main():
    e=os.environ
    if (e['GITHUB_EVENT_NAME']!='workflow_dispatch' or e['GITHUB_REPOSITORY']!='lean-cn-law/lean-cn-law'
            or e['GITHUB_SHA']!=e['APPROVED_PARTITION_SHA']):
        raise ValueError('not reviewed current-run partition')
    run,attempt=e['GITHUB_RUN_ID'],e['GITHUB_RUN_ATTEMPT']
    if not run.isdigit() or not attempt.isdigit():raise ValueError('invalid run identity')
    api=f"repos/{e['GITHUB_REPOSITORY']}/actions"
    def get(path):
        return sp.check_output(['gh','api',api+'/'+path],timeout=60).decode('utf8','replace')
    deadline=time.monotonic()+35*60
    while True:
        data=json.loads(get(f'runs/{run}/attempts/{attempt}/jobs?per_page=100'))
        # Never silently omit a job on truncated pagination.
        if data['total_count']!=len(data['jobs']):raise ValueError('incomplete job inventory')
        try:ready=collect(data['jobs'],lambda id:get(f'jobs/{id}/logs'),run,e['GITHUB_SHA'])
        except sp.CalledProcessError:ready=None # log endpoint may still be publishing
        if ready is not None:break
        if time.monotonic()>deadline:raise TimeoutError('partition receipts not available; ordinary full Lake fallback')
        print('Waiting only for reviewed current-run partition build receipts',flush=True);time.sleep(15)
    out=Path(sys.argv[1])
    for phase,(id,digest) in ready.items():
        sp.run(['bash','scripts/verification/partition_download.sh',id,digest,
                f'partition-{phase}-{attempt}',str(out/f'partition-{phase}.zip')],check=True,timeout=600)
if __name__=='__main__':main()
