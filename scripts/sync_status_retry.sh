#!/usr/bin/env bash
# Bounded single retry for scheduled/manual sync-status refreshes when a
# concurrent push moved origin/main during the 30-second regeneration window.
# Runs the shared scripts/sync_status_allowlist.py verifier also used by
# .github/workflows/sync-status.yml so allowlist, symlink, and
# advisory-header checks can never drift.
set -eo pipefail

fresh_snap="${RUNNER_TEMP:?RUNNER_TEMP is required}/fresh-normverify-conclusions.json"
if [ ! -s "$fresh_snap" ]; then
  echo "::warning::Fresh conclusions snapshot missing; skipping retry."
  exit 0
fi

fresh_rev="$(jq -r 'if (.revision | type) == "string" then .revision else "" end' "$fresh_snap" 2>/dev/null || true)"
if [[ ! "$fresh_rev" =~ ^[0-9a-f]{40}$ ]]; then
  echo "::warning::Fresh conclusions snapshot lacks a valid 40-char revision; skipping retry."
  exit 0
fi

git fetch origin main
latest_main="$(git rev-parse FETCH_HEAD)"
git reset --hard "$latest_main"
git clean -fd -- CnLaw/Generated

main_rev=""
if [ -f reports/norm_verify_article_conclusions.json ]; then
  main_rev="$(jq -r 'if (.revision | type) == "string" then .revision else "" end' reports/norm_verify_article_conclusions.json 2>/dev/null || true)"
fi

need_unshallow=false
if ! git cat-file -e "${fresh_rev}^{commit}" 2>/dev/null ||
   ! git merge-base --is-ancestor "$fresh_rev" HEAD 2>/dev/null; then
  need_unshallow=true
fi
if [[ "$main_rev" =~ ^[0-9a-f]{40}$ ]] && {
     ! git cat-file -e "${main_rev}^{commit}" 2>/dev/null ||
     ! git merge-base --is-ancestor "$main_rev" "$fresh_rev" 2>/dev/null;
   }; then
  need_unshallow=true
fi
if [ "$need_unshallow" = "true" ] && [ "$(git rev-parse --is-shallow-repository 2>/dev/null || true)" = "true" ]; then
  git fetch --filter=blob:none --unshallow origin main || git fetch --unshallow origin main || true
fi

python3 scripts/build_norm_verify.py --carry-forward-conclusions "$fresh_snap"
kept_rev="$(jq -r 'if (.revision | type) == "string" then .revision else "" end' reports/norm_verify_article_conclusions.json 2>/dev/null || true)"
if [[ ! "$kept_rev" =~ ^[0-9a-f]{40}$ ]] ||
   ! git merge-base --is-ancestor "$fresh_rev" "$kept_rev" 2>/dev/null ||
   ! git merge-base --is-ancestor "$kept_rev" HEAD 2>/dev/null; then
  echo "::warning::Could not preserve refreshed conclusions ($fresh_rev) on retry; deferring to next refresh."
  exit 0
fi

python3 scripts/build_skeleton.py
python3 scripts/build_norm_verify.py --sync-aggregate
python3 scripts/build_defect_ledger.py
python3 scripts/scan_outdated_references.py
python3 scripts/sync_registry.py --all
python3 scripts/build_site.py --tracked-only
python3 scripts/build_skeleton.py --check
python3 scripts/build_norm_verify.py --sync-aggregate --check
python3 scripts/build_defect_ledger.py --check
python3 scripts/scan_outdated_references.py --check
python3 scripts/sync_registry.py --all --check
python3 scripts/build_site.py --check --check-links

python3 scripts/sync_status_allowlist.py

if git diff --cached --quiet; then
  echo "Status ledger already up to date on latest main."
  exit 0
fi

git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
git commit -m "chore(sync): refresh public progress ledger and generated registries [skip ci]"

generated_base="$(git rev-parse HEAD^)"
git fetch origin main
remote_main="$(git rev-parse FETCH_HEAD)"
if [ "$remote_main" != "$generated_base" ]; then
  echo "pushed_main=false" >> "$GITHUB_OUTPUT"
  printf '\nRemote `main` moved again during retry; deferring to next scheduled refresh.\n' >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi

orig_hdr="$(git config --get http.https://github.com/.extraheader || true)"
extraheader_swapped=false
restore_extraheader() {
  if [ "$extraheader_swapped" = true ]; then
    git config --unset-all http.https://github.com/.extraheader 2>/dev/null || true
    if [ -n "$orig_hdr" ]; then
      git config http.https://github.com/.extraheader "$orig_hdr"
    fi
    extraheader_swapped=false
  fi
}
trap restore_extraheader EXIT

push_hdr="$(printf 'x-access-token:%s' "${SYNC_PUSH_TOKEN:?SYNC_PUSH_TOKEN is required}" | base64 | tr -d '\n')"
echo "::add-mask::$push_hdr"
extraheader_swapped=true
git config --unset-all http.https://github.com/.extraheader 2>/dev/null || true
git config http.https://github.com/.extraheader "AUTHORIZATION: basic $push_hdr"

if git push origin HEAD:main; then
  restore_extraheader
  echo "pushed_main=true" >> "$GITHUB_OUTPUT"
  printf '\nCommitted and pushed refreshed dashboards/registries directly to `main` on retry.\n' >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi

restore_extraheader
echo "pushed_main=false" >> "$GITHUB_OUTPUT"
