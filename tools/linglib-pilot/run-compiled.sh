#!/usr/bin/env bash
# AI: Check the actual compiled Article 1 projection in an isolated Linglib checkout.
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo "Usage: bash tools/linglib-pilot/run-compiled.sh LINGLIB_CHECKOUT" >&2
  exit 2
fi
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "$src/../.." && pwd)
linglib=$(CDPATH='' cd -- "$1" && pwd)
expected=38d5d882a15ffb8c6158692683228daed20533ab
if [[ $(git -C "$linglib" rev-parse HEAD) != "$expected" ]]; then
  echo "Expected Linglib revision $expected" >&2
  exit 2
fi
out=$(mktemp -d)
trap 'rm -f -- "$out/ExportCompiledSyntax.olean" "$out/Dependency.olean" "$out/compiled.json"; rmdir -- "$out"' EXIT
(
  cd "$repo"
  lake build 'CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»'
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  lake env lean --root="$src" -o "$out/ExportCompiledSyntax.olean" "$src/ExportCompiledSyntax.lean"
  lake env lean --root="$src" "$src/ExportArticle1.lean" > "$out/compiled.json"
)
status=0
python3 "$src/check_composition.py" "$out/compiled.json" || status=1
python3 "$src/check_article1_corpus.py" "$out/compiled.json" || status=1
if [[ ${CNLAW_SPACY_ADVISORY:-0} == 1 ]]; then
  python3 "$src/check_composition.py" "$out/compiled.json" --spacy || status=1
fi

(
  cd "$linglib"
  lake build +Linglib.Syntax.DependencyGrammar.Basic
  lake env bash -euc '
    src=$1
    out=$2
    export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
    lean --root="$src" -o "$out/Dependency.olean" "$src/Dependency.lean"
    lean --root="$src" --run "$src/CompiledSyntax.lean" "$out/compiled.json"
  ' bash "$src" "$out"
) || status=1
exit "$status"
