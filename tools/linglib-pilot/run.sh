#!/usr/bin/env bash
# AI: Build and run the optional check without adding dependencies to the law project.
set -euo pipefail
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
corpus="$src/../../corpus/constitution-history"
expected=38d5d882a15ffb8c6158692683228daed20533ab

if [[ $# -lt 1 ]]; then
  echo "Usage: bash $0 LINGLIB_CHECKOUT [EDITION_FILE ...]" >&2
  exit 2
fi
linglib=$(CDPATH='' cd -- "$1" && pwd)
shift
if [[ $(git -C "$linglib" rev-parse HEAD) != "$expected" ]]; then
  echo "Expected Linglib revision $expected" >&2
  exit 2
fi
if [[ $# -eq 0 ]]; then
  set -- "$corpus/edition-1982.txt" "$corpus/edition-2004.txt" "$corpus/edition-2018.txt"
fi
# AI: Resolve source paths before moving into the isolated Lake environment.
sources=()
for file in "$@"; do
  sources+=("$(CDPATH='' cd -- "$(dirname -- "$file")" && pwd)/$(basename -- "$file")")
done
out=$(mktemp -d)
trap 'rm -f -- "$out/Dependency.olean" "$out/Modality.olean"; rmdir -- "$out"' EXIT
cd "$linglib"
lake build +Linglib.Syntax.DependencyGrammar.Basic +Linglib.Syntax.CCG.Derivation \
  +Linglib.Semantics.Quantifier.Basic +Linglib.Semantics.Modality.ForceFlavor
lake env bash -euc '
  src=$1
  out=$2
  shift 2
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  lean --root="$src" -o "$out/Dependency.olean" "$src/Dependency.lean"
  lean --root="$src" -o "$out/Modality.olean" "$src/Modality.lean"
  lean --root="$src" --run "$src/Article1.lean" "$@"
' bash "$src" "$out" "${sources[@]}"
