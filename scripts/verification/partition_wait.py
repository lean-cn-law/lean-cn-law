"""Read-only current-run artifact receipts; required jobs remain independent."""
import json,os,re,subprocess as sp,sys,time
from pathlib import Path
PHASES=('producer','left','right')
def receipt_pattern(tag, phases):
    # Only the actual uncoloured GitHub timestamped output line can carry
    # a receipt. Commands echoed by the runner, escape/control prefixes
    # and arbitrary text preceding the marker are not receipt lines.
    return re.compile(r"(?m)^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z "
                      + re.escape(tag) + r" (" + phases + r") ([0-9]+) ([a-f0-9]{64})[ \t\r]*$")

PAT=receipt_pattern("PARTITION_PACKET", "producer|left|right")


class JobLogNotReady(RuntimeError):
    """Only the official job log endpoint may still be publishing."""


def read_job_log(api, job_id, *, attempts=3):
    if not str(job_id).isdigit():
        raise ValueError("invalid official job ID")
    args=["gh","api",f"{api}/jobs/{job_id}/logs"]
    raw=False
    for attempt in range(attempts):
        result=sp.run(args+(["--allow-escape-sequences"] if raw else []),
                      stdout=sp.PIPE,stderr=sp.PIPE,timeout=60)
        # Recent gh refuses raw terminal escapes even when stdout is captured.
        # Retry only that exact diagnostic, only for logs, never display bytes.
        if not raw and result.returncode and b"response contains terminal escape sequences" in result.stderr:
            raw=True
            result=sp.run(args+["--allow-escape-sequences"],stdout=sp.PIPE,
                          stderr=sp.PIPE,timeout=60)
        if result.returncode==0:
            return result.stdout.decode("utf8","replace")
        if b"(HTTP 404)" not in result.stderr:
            raise RuntimeError("official job log retrieval failed")
        if attempt+1<attempts:
            time.sleep(5)
    raise JobLogNotReady("official completed-job log is not yet available")

def collect(jobs,logs,run,head):
    return collect_named(jobs,logs,run,head,{phase:f'Real law partition build ({phase})' for phase in PHASES},PAT)

def collect_named(jobs,logs,run,head,names,pattern):
    # Inspect the full metadata inventory before downloading any large logs.
    # A known failed sibling invalidates this seed even if another phase has
    # not yet started or its log endpoint is still publishing.
    completed={}
    for phase, name in names.items():
        rows=[j for j in jobs if j['name']==name]
        if len(rows)>1:raise ValueError('ambiguous partition job: '+phase)
        if not rows:continue
        job=rows[0]
        if job['run_id']!=int(run) or job['head_sha']!=head:raise ValueError('job provenance mismatch')
        if job['status']!='completed':continue
        if job['conclusion']!='success':raise ValueError('partition job not successful: '+phase)
        completed[phase]=job
    if len(completed)!=len(names):return None
    selected={}
    for phase,job in completed.items():
        matches=pattern.findall(logs(job['id']))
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
    log_deadline=None
    while True:
        data=json.loads(get(f'runs/{run}/attempts/{attempt}/jobs?per_page=100'))
        # Never silently omit a job on truncated pagination.
        if data['total_count']!=len(data['jobs']):raise ValueError('incomplete job inventory')
        try:ready=collect(data['jobs'],lambda id:read_job_log(api,id),run,e['GITHUB_SHA'])
        except JobLogNotReady:
            ready=None
            if log_deadline is None:log_deadline=time.monotonic()+60
            if time.monotonic()>log_deadline:
                raise TimeoutError("completed partition log unavailable; ordinary full Lake fallback")
        if ready is not None:break
        if time.monotonic()>deadline:raise TimeoutError('partition receipts not available; ordinary full Lake fallback')
        print('Waiting only for reviewed current-run partition build receipts',flush=True);time.sleep(15)
    out=Path(sys.argv[1])
    for phase,(id,digest) in ready.items():
        sp.run(['bash','scripts/verification/partition_download.sh',id,digest,
                f'partition-{phase}-{attempt}',str(out/f'partition-{phase}.zip')],check=True,timeout=600)
if __name__=='__main__':main()
