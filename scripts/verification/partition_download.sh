#!/usr/bin/env bash
set -euo pipefail
id=$1 digest=$2 name=$3 output=$4
[[ $id =~ ^[0-9]+$ && $digest =~ ^[a-f0-9]{64}$ ]]
[[ $GITHUB_EVENT_NAME == workflow_dispatch && $GITHUB_REPOSITORY == lean-cn-law/lean-cn-law ]]
[[ $APPROVED_PARTITION_SHA == "$GITHUB_SHA" ]]
dir=$(mktemp -d "$RUNNER_TEMP/partition-download.XXXXXXXX")
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id" > "$dir/meta.json"
env -u GH_TOKEN python3 - "$dir/meta.json" <<'LIMIT'
import json,sys
with open(sys.argv[1]) as f:meta=json.load(f)
assert meta["size_in_bytes"]<=8*2**30,"artifact exceeds qualification budget"
LIMIT
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$dir/archive.zip"
env -u GH_TOKEN python3 - "$dir" "$id" "$digest" "$name" "$output" <<'PY'
import hashlib,json,os,stat,sys,zipfile
from pathlib import Path
d=Path(sys.argv[1]);id=int(sys.argv[2]);digest=sys.argv[3];name=sys.argv[4];out=Path(sys.argv[5])
m=json.loads((d/'meta.json').read_text());r=m['workflow_run']
assert m['id']==id and not m['expired'] and m['name']==name
assert m['digest']=='sha256:'+digest and r['id']==int(os.environ['GITHUB_RUN_ID'])
assert r['head_sha']==os.environ['GITHUB_SHA'] and r['repository_id']==int(os.environ['GITHUB_REPOSITORY_ID'])
assert r['head_repository_id']==int(os.environ['GITHUB_REPOSITORY_ID'])
MAX=8*2**30
p=d/'archive.zip';assert p.stat().st_size<=MAX
with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==digest
with zipfile.ZipFile(p) as z:
    assert z.namelist()==['packet.zip'] and not stat.S_ISLNK(z.infolist()[0].external_attr>>16)
    assert z.infolist()[0].file_size<=MAX
    import shutil
    with z.open('packet.zip') as src,out.open('xb') as dest:shutil.copyfileobj(src,dest,length=2**20)
PY
