#!/usr/bin/env bash
# Compile the project and audit the declarations explicitly listed for review.
set -euo pipefail

script_dir=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
project_root=$(CDPATH= cd -- "$script_dir/.." && pwd -P)
cd -- "$project_root"

for command_name in lean lake python3; do
  command -v "$command_name" >/dev/null 2>&1 || {
    printf 'verify: missing required command: %s\n' "$command_name" >&2
    exit 1
  }
done
for required_file in lean-toolchain LSV.lean Inspect.lean Verify.lean VendorAudit.lean LSV/OriginalCalibratedWeakExistenceAudit.lean LSV/FormalizedResultsInventoryAudit.lean; do
  [[ -f "$required_file" ]] || {
    printf 'verify: missing project file: %s\n' "$required_file" >&2
    exit 1
  }
done

log_dir="$project_root/verification/local"
mkdir -p -- "$log_dir"
# Remove an old success summary before starting a new run.
rm -f -- "$log_dir/summary.json"
{
  printf 'Toolchain: '
  cat lean-toolchain
  lean --version
  lake --version
} > "$log_dir/versions.txt" 2>&1

run_logged() {
  local log_name=$1
  shift
  printf 'Running %s ...\n' "$log_name"
  if "$@" > "$log_dir/$log_name.txt" 2>&1; then
    printf 'Finished %s.\n' "$log_name"
  else
    printf 'Failed %s; see %s/%s.txt\n' "$log_name" "$log_dir" "$log_name" >&2
    tail -n 60 "$log_dir/$log_name.txt" >&2
    return 1
  fi
}

run_logged build lake build LSV LSV.OriginalCalibratedWeakExistenceAudit LSV.FormalizedResultsInventoryAudit
run_logged signatures lake env lean Inspect.lean
run_logged axioms lake env lean Verify.lean
run_logged vendor-axioms lake env lean VendorAudit.lean
run_logged main-theorem-axioms lake env lean LSV/OriginalCalibratedWeakExistenceAudit.lean
run_logged inventory-axioms lake env lean LSV/FormalizedResultsInventoryAudit.lean

python3 - "$project_root" "$log_dir" <<'PY'
import json
from pathlib import Path
import re
import sys

root, logs = map(Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
issues, axiom_names, counts = [], set(), {}

for name in ("build", "signatures", "axioms", "vendor-axioms", "main-theorem-axioms", "inventory-axioms"):
    text = (logs / (name + ".txt")).read_text(encoding="utf-8")
    if "PANIC" in text:
        issues.append(name + ": compiler PANIC reported despite a zero exit status")

for source_name, log_name in (
    ("Verify.lean", "axioms"),
    ("VendorAudit.lean", "vendor-axioms"),
    ("LSV/OriginalCalibratedWeakExistenceAudit.lean", "main-theorem-axioms"),
    ("LSV/FormalizedResultsInventoryAudit.lean", "inventory-axioms"),
):
    source = (root / source_name).read_text(encoding="utf-8")
    output = (logs / (log_name + ".txt")).read_text(encoding="utf-8")
    expected = len(re.findall(r"^\s*#print\s+axioms\s+", source, re.MULTILINE))
    reports = re.findall(r"depends on axioms:\s*\[(.*?)\]", output, re.DOTALL)
    actual = len(reports) + output.count("does not depend on any axioms")
    counts[source_name] = {"requested": expected, "reported": actual}
    if expected == 0 or expected != actual:
        issues.append(source_name + ": missing or unexpected number of axiom reports")
    for report in reports:
        axiom_names.update(name.strip() for name in report.split(",") if name.strip())

unexpected = sorted(axiom_names - allowed)
if unexpected:
    issues.append("Unexpected axioms: " + ", ".join(unexpected))

summary = {
    "status": "passed" if not issues else "failed",
    "scope": "Compilation, registered signature checks and registered kernel axiom reports.",
    "limitations": "These checks concern registered statements, including the G0 terminal and selected reusable results. They do not certify every branch of the book, matching of all hypotheses, mathematical novelty, or a complete code-security audit.",
    "axiom_report_counts": counts,
    "axioms": sorted(axiom_names),
    "unexpected_axioms": unexpected,
    "issues": issues,
}
(logs / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print("Verification " + summary["status"] + "; summary: verification/local/summary.json")
for issue in issues:
    print("- " + issue, file=sys.stderr)
sys.exit(1 if issues else 0)
PY
