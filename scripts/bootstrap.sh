#!/usr/bin/env bash
# Fetch the exact Mathlib checkout required by this project's path dependency.
set -euo pipefail

script_dir=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
project_root=$(CDPATH= cd -- "$script_dir/.." && pwd -P)
cd -- "$project_root"

fail() { printf 'bootstrap: %s\n' "$*" >&2; exit 1; }
for command_name in git lean lake; do
  command -v "$command_name" >/dev/null 2>&1 ||
    fail "$command_name is missing. Install Git and elan (Lean's toolchain manager) first."
done
for required_file in lean-toolchain MATHLIB_REV lakefile.toml lake-manifest.json; do
  [[ -f "$required_file" ]] || fail "Missing project file: $required_file"
done

toolchain=$(tr -d '\r\n' < lean-toolchain)
case "$toolchain" in
  leanprover/lean4:v*) expected_version=${toolchain#leanprover/lean4:v} ;;
  *) fail "Unsupported toolchain notation: $toolchain" ;;
esac
lean_banner=$(lean --version)
lake_banner=$(lake --version)
case "$lean_banner" in
  "Lean (version $expected_version,"*) ;;
  *) fail "Lean does not match $toolchain: $lean_banner" ;;
esac
case "$lake_banner" in
  *"(Lean version $expected_version)"*) ;;
  *) fail "Lake does not match $toolchain: $lake_banner" ;;
esac

revision=$(tr -d '\r\n' < MATHLIB_REV)
[[ "$revision" =~ ^[0-9a-f]{40}$ ]] || fail 'MATHLIB_REV must contain one full Git commit hash.'
mathlib_dir="$project_root/mathlib"

if [[ -e "$mathlib_dir" || -L "$mathlib_dir" ]]; then
  [[ -d "$mathlib_dir" && ! -L "$mathlib_dir" ]] ||
    fail 'mathlib exists but is not a regular directory; it was not changed.'
  checkout_root=$(git -C "$mathlib_dir" rev-parse --show-toplevel 2>/dev/null) ||
    fail 'Existing mathlib is not a Git checkout; it was not changed.'
  checkout_root=$(CDPATH= cd -- "$checkout_root" && pwd -P)
  [[ "$checkout_root" == "$mathlib_dir" ]] ||
    fail 'mathlib is inside a different Git repository; it was not changed.'
  [[ -z "$(git -C "$mathlib_dir" status --porcelain --untracked-files=normal)" ]] ||
    fail 'Existing mathlib has local changes or untracked files; preserve them before retrying.'
  [[ "$(git -C "$mathlib_dir" rev-parse HEAD)" == "$revision" ]] ||
    fail 'Existing mathlib is at another commit; move it aside before retrying. It was not changed.'
  cmp -s lean-toolchain "$mathlib_dir/lean-toolchain" ||
    fail 'Mathlib and the project specify different toolchains.'
  printf 'Mathlib already matches %s; nothing changed.\n' "$revision"
  exit 0
fi

temporary_dir=$(mktemp -d "$project_root/.mathlib-bootstrap.XXXXXX")
cleanup() {
  # Only remove the unique temporary directory created by this invocation.
  if [[ -n "${temporary_dir:-}" && -d "$temporary_dir" ]]; then
    rm -rf -- "$temporary_dir"
  fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

git clone --no-checkout https://github.com/leanprover-community/mathlib4.git "$temporary_dir/mathlib"
git -C "$temporary_dir/mathlib" checkout --detach "$revision"
[[ "$(git -C "$temporary_dir/mathlib" rev-parse HEAD)" == "$revision" ]] ||
  fail 'Downloaded checkout does not match MATHLIB_REV.'
cmp -s lean-toolchain "$temporary_dir/mathlib/lean-toolchain" ||
  fail 'Pinned Mathlib and the project specify different toolchains.'
[[ ! -e "$mathlib_dir" && ! -L "$mathlib_dir" ]] ||
  fail 'mathlib appeared while downloading; it was not changed.'
mv -- "$temporary_dir/mathlib" "$mathlib_dir"
printf 'Mathlib installed at %s.\n' "$revision"
printf 'Next: lake exe cache get, then scripts/verify.sh.\n'
